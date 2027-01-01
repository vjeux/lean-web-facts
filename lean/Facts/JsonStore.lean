import EcmaEngine.KeyCorrect
import EcmaEngine.UntilCorrect
import Facts.Json
import Facts.Terms
import Facts.Within

/-!
# An answer in the store

`IsAt` says that a value in a store is a JSON value as `JSON.parse` makes it: new ordinary objects and Arrays, and nothing else. `small` has the cells that stand for a
form of an answer. What a form leaves open is an unknown, or a name of which nothing is said. `small_fits`: whatever JSON value has the form, its cells are these with the
unknowns filled in (spec 027 FR5).
-/

namespace Facts.Json

open Ecma Ecma.Machine EcmaEngine EcmaEngine.Pairs Facts.Exact

abbrev Lang := LanguageValue sorts

/-! ## The cells of JSON values -/

/-- A property that an assignment would make. -/
def plain (v : Lang) : Property sorts := .data v true true true

def lengthText : Text := .ofUnits [0x6C, 0x65, 0x6E, 0x67, 0x74, 0x68]

/-- The name of an element: its number in decimal digits. -/
def indexText (i : Nat) : Text := .ofUnits (Prim.digitUnits 10 i)

/-- The length of an Array of `n` elements. Nobody can take it away or list it. -/
def lengthOf (n : Nat) : Property sorts := .data ⟨.num (Binary64.ofMath (.int n)), rfl⟩ true false false

/-- An Array has no more elements than that (§10.4.2). -/
def mostLength : Nat := 4294967295

/-- The elements with their names, from number `i` on. -/
def indexed (i : Nat) : List Lang → Props
  | [] => []
  | v :: vs => (.str (indexText i), plain v) :: indexed (i + 1) vs

def named (ps : List (Text × Lang)) : Props := ps.map fun p => (.str p.1, plain p.2)

def elements (ws : List Lang) : Props := (.str lengthText, lengthOf ws.length) :: indexed 0 ws

/-- What an object has in its slots: its prototype, and the List that is in [[PrivateElements]]. -/
def objectFields (proto list : Ref) : List (Name × Val sorts) :=
  [(n%"Prototype", .obj proto), (n%"Extensible", .bool true), (n%"PrivateElements", .list list)]
def arrayFields (proto list : Ref) : List (Name × Val sorts) :=
  objectFields proto list ++ [(n%"DefineOwnProperty", .alg n%"Array exotic object.[[DefineOwnProperty]]")]

/-- A cell with this kind, these fields and these properties, and nothing else. -/
structure Only (c : Cell) (kind : Name) (fields : List (Name × Val sorts)) (props : Props) : Prop where
  kind : c.kind = kind
  fields : c.fields = fields
  elems : c.elems.toList = []
  props : c.props.toList = props
  bindings : c.bindings.toList = []
  suspended : c.suspended = []

/-- Where the prototypes of new objects and Arrays are, and how many code units a String has at most. `sym` says which Symbol stands for the unknown with a number: where
a text is read a second time, what is there is the same as the first time, and so are its unknowns. -/
structure Base where
  object : Ref
  array : Ref
  most : Nat
  sym : Nat → Nat := id

/-- An object with these fields and properties at `r`, and an empty List at `l` for its private elements. -/
structure IsObject (τ : Store) (r l : Ref) (fields : List (Name × Val sorts)) (props : Props) : Prop where
  object : ∃ c, τ.cell? r = some c ∧ Only c n%"Object" fields props
  list : ∃ c, τ.cell? l = some c ∧ Only c n%"List" [] []

/-- The value `w` is the JSON value `v`, as it is in the store `τ`. Its cells are at `rs`: where no address is there twice, no two of its objects are the same. -/
inductive IsAt (τ : Store) (B : Base) : Value → Lang → List Ref → Prop where
  | null : IsAt τ B .null ⟨.null, rfl⟩ []
  | bool (b : Bool) : IsAt τ B (.bool b) ⟨.bool b, rfl⟩ []
  | number (x : sorts.Number) : IsAt τ B (.number x) ⟨.num x, rfl⟩ []
  | string (s : Text) (h : s.length ≤ B.most) : IsAt τ B (.string s) ⟨.str s, rfl⟩ []
  | array {vs : List Value} {ws : List Lang} {own : List (List Ref)} {r l : Ref} (is : IsObject τ r l (arrayFields B.array l) (elements ws)) (few : vs.length ≤ mostLength) (size : ws.length = vs.length)
      (owned : own.length = vs.length) (each : ∀ (i : Nat) (v : Value) (w : Lang) (rs : List Ref), vs[i]? = some v → ws[i]? = some w → own[i]? = some rs → IsAt τ B v w rs) :
      IsAt τ B (.array vs) ⟨.obj r, rfl⟩ (r :: l :: own.flatten)
  | object {ps : List (Text × Value)} {ws : List Lang} {own : List (List Ref)} {r l : Ref} (is : IsObject τ r l (objectFields B.object l) (named ((ps.map (·.1)).zip ws)))
      (size : ws.length = ps.length) (owned : own.length = ps.length)
      (each : ∀ (i : Nat) (s : Text) (v : Value) (w : Lang) (rs : List Ref), ps[i]? = some (s, v) → ws[i]? = some w → own[i]? = some rs → IsAt τ B v w rs) :
      IsAt τ B (.object ps) ⟨.obj r, rfl⟩ (r :: l :: own.flatten)

/-! ## The cells that stand for a form -/

/-- A cell, and the names of which it says nothing, if there are any. -/
structure Open where
  cell : Cell
  unsaid : Option (Text → Bool) := none

def Open.isUnsaid (o : Open) (s : Text) : Bool := match o.unsaid with
  | some names => names s
  | none => false

/-- What stands for a form: a value, its cells, which are at one address after the other, and the shapes of its unknowns, which have one number after the other. -/
structure Small where
  val : Lang
  cells : List Open := []
  shapes : List Shape := []

def objectCell (fields : List (Name × Val sorts)) (ps : Props) : Cell := { kind := n%"Object", fields, props := .of (.few ps) }
def listCell : Open := { cell := { kind := n%"List" } }

/-- Whether a name begins with a digit, as that of an element does. -/
def ofElements (s : Text) : Bool := match s.units with
  | u :: _ => Nat.ble 48 u && Nat.ble u 57
  | [] => false

/-- Whether a form says something of a name. -/
def says (fs : List (Text × Option Answer)) (s : Text) : Bool := fs.any fun f => decide (f.1 = s)

/-- What stands for an Array of which only its length is there, which is an unknown whole number that isn't less than `least`. -/
def listOf (B : Base) (n k least : Nat) : Small where
  val := ⟨.obj n, rfl⟩
  cells := [{ cell := objectCell (arrayFields B.array (n + 1)) [(.str lengthText, .data ⟨.sym (B.sym k), rfl⟩ true false false)], unsaid := some ofElements }, listCell]
  shapes := [.whole (some least) (some mostLength)]

mutual
/-- What stands for a form, when its cells are at `n` and after, and its unknowns have the numbers from `k` on. -/
def small (B : Base) (n k : Nat) : Answer → Small
  | .any => { val := ⟨.sym (B.sym k), rfl⟩, shapes := [.any] }
  | .null => { val := ⟨.null, rfl⟩ }
  | .bool b => { val := ⟨.bool b, rfl⟩ }
  | .number => { val := ⟨.sym (B.sym k), rfl⟩, shapes := [.number] }
  | .string => { val := ⟨.sym (B.sym k), rfl⟩, shapes := [.string B.most] }
  | .list => listOf B n k 0
  | .longer => listOf B n k (mostElements + 1)
  | .array es =>
    let ss := smallAll B (n + 2) k es
    { val := ⟨.obj n, rfl⟩
      cells := { cell := objectCell (arrayFields B.array (n + 1)) (elements (ss.map (·.val))) } :: listCell :: ss.flatMap (·.cells)
      shapes := ss.flatMap (·.shapes) }
  | .object fs =>
    let ss := smallFields B (n + 2) k fs
    { val := ⟨.obj n, rfl⟩
      cells := { cell := objectCell (objectFields B.object (n + 1)) (named (ss.map fun s => (s.1, s.2.val))), unsaid := some fun s => !says fs s } :: listCell :: ss.flatMap (·.2.cells)
      shapes := ss.flatMap (·.2.shapes) }
/-- The same for some forms, one after the other. -/
def smallAll (B : Base) (n k : Nat) : List Answer → List Small
  | [] => []
  | e :: es => let s := small B n k e; s :: smallAll B (n + s.cells.length) (k + s.shapes.length) es
/-- The same for what is said of some names. -/
def smallFields (B : Base) (n k : Nat) : List (Text × Option Answer) → List (Text × Small)
  | [] => []
  | (_, none) :: fs => smallFields B n k fs
  | (t, some e) :: fs => let s := small B n k e; (t, s) :: smallFields B (n + s.cells.length) (k + s.shapes.length) fs
end

mutual
/-- Whether a form says something of each name only once. -/
def Answer.isPlain : Answer → Bool
  | .array es => arePlain es
  | .object fs => arePlainFields fs
  | _ => true
def arePlain : List Answer → Bool
  | [] => true
  | e :: es => e.isPlain && arePlain es
def arePlainFields : List (Text × Option Answer) → Bool
  | [] => true
  | (s, none) :: fs => !says fs s && arePlainFields fs
  | (s, some e) :: fs => !says fs s && e.isPlain && arePlainFields fs
end

/-! ## What the elements of an Array are called -/

theorem digits_some : ∀ (fuel n : Nat) (acc : List Nat), acc ≠ [] → Prim.digitsOf 10 fuel n acc ≠ []
  | 0, _, _, h => h
  | fuel + 1, n, acc, h => by
    unfold Prim.digitsOf
    split
    · exact h
    · exact digits_some fuel _ _ nofun

theorem digitUnits_are (i : Nat) : Prim.digitUnits 10 i ≠ [] ∧ ∀ u ∈ Prim.digitUnits 10 i, 48 ≤ u ∧ u ≤ 57 := by
  unfold Prim.digitUnits
  split
  · exact ⟨nofun, fun u hu => by rw [List.mem_singleton.1 hu]; decide⟩
  · refine ⟨fun h => ?_, fun u hu => ?_⟩
    · have := List.map_eq_nil_iff.1 h
      simp only [Prim.digitsOf] at this
      exact digits_some _ _ _ (List.cons_ne_nil _ _) this
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hu
      have := ShortcutCorrect.Keys.digitsOf_lt (radix := 10) (by decide) _ _ [] (fun _ h => absurd h List.not_mem_nil) d hd
      unfold Prim.digitUnit
      split
      · omega
      · next h => rw [show Nat.blt d 10 = true from Nat.blt_eq.mpr this] at h; cases h

theorem ofElements_index (i : Nat) : ofElements (indexText i) = true := by
  have hu : (indexText i).units = Prim.digitUnits 10 i := Text.units_ofUnits _ (ShortcutCorrect.Keys.digitUnits_lt i)
  obtain ⟨some_, are⟩ := digitUnits_are i
  unfold ofElements
  rw [hu]
  cases h : Prim.digitUnits 10 i with
  | nil => exact absurd h some_
  | cons u us =>
    have := are u (by rw [h]; exact List.mem_cons_self)
    exact Bool.and_eq_true_iff.2 ⟨Nat.ble_eq.mpr this.1, Nat.ble_eq.mpr this.2⟩

theorem ofElements_length : ofElements lengthText = false := by decide +kernel

theorem indexed_keys : ∀ (ws : List Lang) (i : Nat), ∀ p ∈ indexed i ws, ∃ s, p.1 = .str s ∧ ofElements s = true
  | [], _, _, h => by cases h
  | _ :: ws, i, p, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, rfl, ofElements_index i⟩
    · exact indexed_keys ws (i + 1) p h

theorem elements_keys {ws : List Lang} : ∀ p ∈ elements ws, ∃ s, p.1 = .str s := fun p h => by
  rcases List.mem_cons.1 h with rfl | h
  · exact ⟨_, rfl⟩
  · obtain ⟨s, e, _⟩ := indexed_keys ws 0 p h; exact ⟨s, e⟩

theorem indexed_map (G : Filling sorts) : ∀ (ws : List Lang) (i : Nat), indexed i (ws.map G.lang) = (indexed i ws).map fun p => (G.key p.1, G.property p.2)
  | [], _ => rfl
  | _ :: ws, i => congrArg (_ :: ·) (indexed_map G ws (i + 1))

theorem elements_map (G : Filling sorts) (ws : List Lang) : elements (ws.map G.lang) = (elements ws).map fun p => (G.key p.1, G.property p.2) := by
  unfold elements
  rw [List.length_map, indexed_map]; rfl

/-! ## What the names of an object give -/

theorem lookup_named (s : Text) : ∀ ps : List (Text × Lang), lookup Hashed.same (Key.str s : Key sorts) (named ps) = (lookup Hashed.same s ps).map plain
  | [] => rfl
  | (t, v) :: ps => by
    have ih := lookup_named s ps
    have same : Hashed.same (Key.str s : Key sorts) (.str t) = Hashed.same s t := rfl
    simp only [named, List.map_cons, lookup, same] at ih ⊢
    cases Hashed.same s t with
    | true => rfl
    | false => exact ih

theorem named_keys {ps : List (Text × Lang)} : ∀ p ∈ named ps, ∃ s, p.1 = .str s := fun p h => by
  obtain ⟨q, _, rfl⟩ := List.mem_map.1 h
  exact ⟨_, rfl⟩

/-- What is under no name that a list has. -/
theorem lookup_other {k : Key sorts} {ps : Props} (h : ∀ p ∈ ps, p.1 ≠ k) : lookup Hashed.same k ps = none := by
  cases hl : lookup Hashed.same k ps with
  | none => rfl
  | some a => exact absurd rfl (h _ (lookup_mem hl))

/-! ## What the unknowns of a form are -/

/-- The length of an Array, as a value. -/
def sizeAs (vs : List Value) : Lang := ⟨.num (Binary64.ofMath (.int vs.length)), rfl⟩

mutual
/-- What the unknowns of a form are, where that follows from the JSON value alone. Of one that can be anything it doesn't: that can be an object, and each time the text
is read it is a new one. -/
def unknownsOf : Answer → Value → List (Option Lang)
  | .any, _ => [none]
  | .number, .number x => [some ⟨.num x, rfl⟩]
  | .string, .string s => [some ⟨.str s, rfl⟩]
  | .list, .array vs | .longer, .array vs => [some (sizeAs vs)]
  | .array es, .array vs => unknownsOfAll es vs
  | .object fs, .object ps => unknownsOfFields fs ps
  | _, _ => []
def unknownsOfAll : List Answer → List Value → List (Option Lang)
  | e :: es, v :: vs => unknownsOf e v ++ unknownsOfAll es vs
  | _, _ => []
def unknownsOfFields : List (Text × Option Answer) → List (Text × Value) → List (Option Lang)
  | [], _ => []
  | (_, none) :: fs, ps => unknownsOfFields fs ps
  | (s, some f) :: fs, ps => (match lookup Hashed.same s ps with | some v => unknownsOf f v | none => []) ++ unknownsOfFields fs ps
end

/-- The unknowns with these shapes have these values, where it is said which. It isn't said only of those that can be anything. -/
inductive Fit : List Shape → List (Option Lang) → List Lang → Prop where
  | nil : Fit [] [] []
  | any {ss : List Shape} {ds : List (Option Lang)} {us : List Lang} (w : Lang) (h : Fit ss ds us) : Fit (.any :: ss) (none :: ds) (w :: us)
  | is {s : Shape} {ss : List Shape} {ds : List (Option Lang)} {us : List Lang} (w : Lang) (h : Fit ss ds us) : Fit (s :: ss) (some w :: ds) (w :: us)

theorem Fit.append {ss ss' : List Shape} {ds ds' : List (Option Lang)} {us us' : List Lang} (h : Fit ss ds us) (h' : Fit ss' ds' us') : Fit (ss ++ ss') (ds ++ ds') (us ++ us') := by
  induction h with
  | nil => exact h'
  | any w _ ih => exact .any w ih
  | is w _ ih => exact .is w ih

theorem Fit.size {ss : List Shape} {ds : List (Option Lang)} {us : List Lang} (h : Fit ss ds us) : us.length = ss.length := by
  induction h with
  | nil => rfl
  | any _ _ ih | is _ _ ih => exact congrArg (· + 1) ih

theorem Fit.said_size {ss : List Shape} {ds : List (Option Lang)} {us : List Lang} (h : Fit ss ds us) : ds.length = ss.length := by
  induction h with
  | nil => rfl
  | any _ _ ih | is _ _ ih => exact congrArg (· + 1) ih

/-- Where it is said what an unknown is, it is that. -/
theorem Fit.at {ss : List Shape} {ds : List (Option Lang)} {us : List Lang} (h : Fit ss ds us) : ∀ (i : Nat) (u : Lang), ds[i]? = some (some u) → us[i]? = some u := by
  induction h with
  | nil => exact fun _ _ h => by cases h
  | any w _ ih =>
    intro i u hd
    cases i with
    | zero => cases hd
    | succ i => exact ih i u hd
  | is w _ ih =>
    intro i u hd
    cases i with
    | zero => cases hd; rfl
    | succ i => exact ih i u hd

/-! ## What stands for a form is filled in by each value that has it -/

/-- A filling says where some cells are, what some unknowns are, and of which names nothing is said. `sym` says which Symbol stands for the unknown with a number
(`Base.sym`). -/
structure Places (sym : Nat → Nat) (G : Filling sorts) (n k : Nat) (cs : List Open) (to : List Ref) (us : List Lang) : Prop where
  addr : ∀ (i : Nat) (r : Ref), to[i]? = some r → G.addr (n + i) = r
  unknown : ∀ (i : Nat) (u : Lang), us[i]? = some u → G.val (.sym (sym (k + i))) = u.val
  unsaid : ∀ (i : Nat) (o : Open), cs[i]? = some o → ∀ s, G.unsaid (n + i) s = o.isUnsaid s
  secret : ∀ i, i < cs.length → G.secret (n + i) = false

/-- Each cell is in the real store where the filling says, with its unknowns filled in. -/
def AllFilled (G : Filling sorts) (τ : Store) (n : Nat) (cs : List Open) : Prop :=
  ∀ (i : Nat) (o : Open), cs[i]? = some o → AtFilled G (n + i) (some o.cell) (τ.cell? (G.addr (n + i)))

/-- The prototypes are where the filling says. -/
structure Base.On (B B' : Base) (G : Filling sorts) : Prop where
  object : G.addr B.object = B'.object
  array : G.addr B.array = B'.array

/-- Some cells are in the real store, each at an address of its own that is `own`, and the unknowns have values of their shapes, those in `ds` where one is there. Each
filling that says so fills the cells in, and `Q` is so of it. -/
def Stands (τ : Store) (B B' : Base) (n k : Nat) (cs : List Open) (ss : List Shape) (ds : List (Option Lang)) (own : Ref → Prop) (Q : Filling sorts → Prop) : Prop :=
  ∃ (to : List Ref) (us : List Lang), to.length = cs.length ∧ to.Nodup ∧ (∀ r ∈ to, own r) ∧ Fit ss ds us ∧
    (∀ (i : Nat) (s : Shape) (u : Lang), ss[i]? = some s → us[i]? = some u → s.Has (M := EcmaEngine.model .v8) u.val) ∧
    ∀ G : Filling sorts, B.On B' G → Places B.sym G n k cs to us → Q G ∧ AllFilled G τ n cs

section
variable {τ : Store} {B B' : Base} {n k : Nat} {cs cs' : List Open} {ss ss' : List Shape} {ds ds' : List (Option Lang)} {own own' : Ref → Prop} {Q Q' : Filling sorts → Prop}

theorem Stands.imp (h : Stands τ B B' n k cs ss ds own Q) (ho : ∀ r, own r → own' r) (hq : ∀ G, Q G → Q' G) : Stands τ B B' n k cs ss ds own' Q' := by
  obtain ⟨to, us, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact ⟨to, us, h₁, h₂, fun r hr => ho r (h₃ r hr), h₄, h₅, fun G hb hp => (h₆ G hb hp).imp_left (hq G)⟩

/-- Nothing is unknown, and there is no cell. -/
theorem Stands.known (hq : ∀ G, Q G) : Stands τ B B' n k [] [] [] own Q :=
  ⟨[], [], rfl, .nil, fun _ h => absurd h List.not_mem_nil, .nil, fun _ _ _ h => absurd h nofun, fun G _ _ => ⟨hq G, fun _ _ h => absurd h nofun⟩⟩

/-- One unknown, which has this value. -/
theorem Stands.unknown {s : Shape} {d : Option Lang} {w : Lang} (h : s.Has (M := EcmaEngine.model .v8) w.val) (fit : Fit [s] [d] [w]) :
    Stands τ B B' n k [] [s] [d] own fun G => G.lang ⟨.sym (B.sym k), rfl⟩ = w := by
  refine ⟨[], [w], rfl, .nil, fun _ h => absurd h List.not_mem_nil, fit, fun i s' u hs hu => ?_, fun G _ hp => ⟨LanguageValue.same (hp.unknown 0 w rfl), fun _ _ h => absurd h nofun⟩⟩
  cases i with
  | zero => cases hs; cases hu; exact h
  | succ i => cases hs

theorem getElem?_left {α : Type} {xs ys : List α} {i : Nat} {a : α} (h : xs[i]? = some a) : (xs ++ ys)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

theorem getElem?_right {α : Type} {xs ys : List α} {i m : Nat} {a : α} (hm : xs.length = m) (h : ys[i]? = some a) : (xs ++ ys)[m + i]? = some a := by
  rw [List.getElem?_append_right (by omega), ← hm, Nat.add_sub_cancel_left, h]

theorem getElem?_either {α : Type} {xs ys : List α} {i : Nat} {a : α} (h : (xs ++ ys)[i]? = some a) : xs[i]? = some a ∨ ∃ j, i = xs.length + j ∧ ys[j]? = some a := by
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at h; exact .inl h
  · rw [List.getElem?_append_right (by omega)] at h
    exact .inr ⟨i - xs.length, by omega, h⟩

/-- Some cells, and some more after them at other addresses. -/
theorem Stands.append (h : Stands τ B B' n k cs ss ds own Q) (h' : Stands τ B B' (n + cs.length) (k + ss.length) cs' ss' ds' own' Q') (apart : ∀ r, own r → ¬ own' r) :
    Stands τ B B' n k (cs ++ cs') (ss ++ ss') (ds ++ ds') (fun r => own r ∨ own' r) fun G => Q G ∧ Q' G := by
  obtain ⟨to, us, h₁, h₂, h₃, fit, h₅, h₆⟩ := h
  obtain ⟨to', us', h₁', h₂', h₃', fit', h₅', h₆'⟩ := h'
  have h₄ := fit.size
  have h₄' := fit'.size
  refine ⟨to ++ to', us ++ us', by rw [List.length_append, List.length_append, h₁, h₁'], List.nodup_append.2 ⟨h₂, h₂', fun a ha b hb e => apart a (h₃ a ha) (h₃' a (e ▸ hb))⟩, fun r hr => ?_,
    fit.append fit', fun i s u hs hu => ?_, fun G hb hp => ?_⟩
  · exact (List.mem_append.1 hr).imp (h₃ r) (h₃' r)
  · rcases getElem?_either hs with hs | ⟨j, rfl, hs'⟩
    · rw [List.getElem?_append_left (by rw [h₄]; exact (List.getElem?_eq_some_iff.1 hs).1)] at hu
      exact h₅ i s u hs hu
    · rw [List.getElem?_append_right (by omega), h₄, Nat.add_sub_cancel_left] at hu
      exact h₅' j s u hs' hu
  · obtain ⟨hq, hf⟩ := h₆ G hb ⟨fun i r hr => hp.addr i r (getElem?_left hr), fun i u hu => hp.unknown i u (getElem?_left hu), fun i o ho => hp.unsaid i o (getElem?_left ho),
      fun i hi => hp.secret i (by rw [List.length_append]; omega)⟩
    obtain ⟨hq', hf'⟩ := h₆' G hb ⟨fun i r hr => by rw [Nat.add_assoc]; exact hp.addr _ r (getElem?_right h₁ hr), fun i u hu => by rw [Nat.add_assoc]; exact hp.unknown _ u (getElem?_right h₄ hu),
      fun i o ho => by rw [Nat.add_assoc]; exact hp.unsaid _ o (getElem?_right rfl ho), fun i hi => by rw [Nat.add_assoc]; exact hp.secret _ (by rw [List.length_append]; omega)⟩
    refine ⟨⟨hq, hq'⟩, fun i o ho => ?_⟩
    rcases getElem?_either ho with ho | ⟨j, rfl, ho'⟩
    · exact hf i o ho
    · rw [← Nat.add_assoc]; exact hf' j o ho'

theorem others_none {κ α : Type} {names : κ → Bool} (h : ∀ k, names k = false) (ps : List (κ × α)) : others names ps = ps := List.filter_eq_self.2 fun p _ => by rw [h]; rfl

/-- An empty List is one in every filling. -/
theorem list_filled {G : Filling sorts} {r : Ref} {c : Cell} (h : Only c n%"List" [] []) : CellFilled G r listCell.cell c where
  kind := h.kind
  fields := by rw [h.fields]; rfl
  elems := h.elems
  props := by rw [h.props]; exact .none
  bindings := by rw [h.bindings]; rfl
  suspended := h.suspended
  keys _ hp := by cases hp

/-- An object is one, if its properties are. -/
theorem object_filled {G : Filling sorts} {r : Ref} {c : Cell} {fields fields' : List (Name × Val sorts)} {ps qs : Props} (h : Only c n%"Object" fields' qs) (hs : G.secret r = false)
    (hf : fields' = G.fields fields) (props : SameProps G r ps qs) (keys : ∀ p ∈ ps, ∃ s, p.1 = .str s) : CellFilled G r (objectCell fields ps) c where
  kind := h.kind
  fields := by rw [others_none (G.hidden_none hs), others_none (G.hidden_none hs), h.fields]; exact hf
  elems := h.elems
  props := by rw [h.props]; exact props
  bindings := by rw [h.bindings]; rfl
  suspended := h.suspended
  keys p hp := by obtain ⟨s, e⟩ := keys p hp; rw [e]; rfl

/-- An object and its List in front of what its properties lead to. -/
theorem Stands.object {r l : Ref} {fields fields' : List (Name × Val sorts)} {ps qs : Props} {unsaid : Option (Text → Bool)} (is : IsObject τ r l fields' qs)
    (h : Stands τ B B' (n + 2) k cs ss ds own Q) (hr : ¬ own r) (hl : ¬ own l) (ne : r ≠ l) (hf : ∀ G, B.On B' G → G.addr (n + 1) = l → fields' = G.fields fields)
    (keys : ∀ p ∈ ps, ∃ s, p.1 = .str s) (props : ∀ G, Q G → (∀ s, G.unsaid n s = (Open.mk (objectCell fields ps) unsaid).isUnsaid s) → SameProps G n ps qs) :
    Stands τ B B' n k ({ cell := objectCell fields ps, unsaid } :: listCell :: cs) ss ds (fun x => x = r ∨ x = l ∨ own x) fun G => G.lang ⟨.obj n, rfl⟩ = ⟨.obj r, rfl⟩ := by
  obtain ⟨to, us, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  obtain ⟨⟨c, hc, is₁⟩, ⟨d, hd, is₂⟩⟩ := is
  refine ⟨r :: l :: to, us, by simp only [List.length_cons, h₁], List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => hl (h₃ l h), h₂⟩⟩, fun x hx => ?_, h₄, h₅, fun G hb hp => ?_⟩
  · rcases List.mem_cons.1 h with h | h
    · exact ne h
    · exact hr (h₃ r h)
  · rcases List.mem_cons.1 hx with h | h
    · exact .inl h
    · exact (List.mem_cons.1 h).elim (fun h => .inr (.inl h)) fun h => .inr (.inr (h₃ x h))
  · have a₀ : G.addr n = r := hp.addr 0 r rfl
    have a₁ : G.addr (n + 1) = l := hp.addr 1 l rfl
    obtain ⟨hq, hf'⟩ := h₆ G hb ⟨fun i x hx => by rw [Nat.add_assoc, Nat.add_comm 2]; exact hp.addr (i + 2) x hx, hp.unknown,
      fun i o ho => by rw [Nat.add_assoc, Nat.add_comm 2]; exact hp.unsaid (i + 2) o ho,
      fun i hi => by rw [Nat.add_assoc, Nat.add_comm 2]; exact hp.secret (i + 2) (by simp only [List.length_cons]; omega)⟩
    refine ⟨LanguageValue.same (congrArg Val.obj a₀), fun i o ho => ?_⟩
    match i, ho with
    | 0, ho =>
      cases ho
      rw [Nat.add_zero, a₀, hc]
      exact .some (object_filled is₁ (hp.secret 0 (by simp)) (hf G hb a₁) (props G hq (hp.unsaid 0 _ rfl)) keys)
    | 1, ho => cases ho; rw [a₁, hd]; exact .some (list_filled is₂)
    | i + 2, ho => rw [← Nat.add_assoc, Nat.add_right_comm]; exact hf' i o ho


theorem nodup_cons₂ {r l : Ref} {rs : List Ref} (h : (r :: l :: rs).Nodup) : r ≠ l ∧ r ∉ rs ∧ l ∉ rs ∧ rs.Nodup := by
  obtain ⟨h₁, h₂⟩ := List.nodup_cons.1 h
  obtain ⟨h₃, h₄⟩ := List.nodup_cons.1 h₂
  exact ⟨fun e => h₁ (e ▸ List.mem_cons_self), fun e => h₁ (List.mem_cons_of_mem _ e), h₃, h₄⟩

/-- The cells of two parts are apart from each other. -/
theorem flatten_apart {own : List (List Ref)} (h : own.flatten.Nodup) {i j : Nat} {rs rs' : List Ref} (hi : own[i]? = some rs) (hj : own[j]? = some rs') (ne : i ≠ j) : ∀ r ∈ rs, r ∉ rs' := by
  have pair := List.pairwise_iff_getElem.1 (List.pairwise_flatten.1 h).2
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
  intro r hr hr'
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact pair i j hi' hj' lt r hr r hr' rfl
  · exact pair j i hj' hi' lt r hr' r hr rfl

theorem flatten_nodup {own : List (List Ref)} (h : own.flatten.Nodup) {i : Nat} {rs : List Ref} (hi : own[i]? = some rs) : rs.Nodup :=
  (List.pairwise_flatten.1 h).1 rs (List.mem_of_getElem? hi)

/-! ### Names -/

theorem says_iff {fs : List (Text × Option Answer)} {s : Text} : says fs s = true ↔ ∃ f, (s, f) ∈ fs := by
  unfold says
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨t, f⟩, hm, h⟩; obtain rfl := of_decide_eq_true h; exact ⟨f, hm⟩
  · rintro ⟨f, hm⟩; exact ⟨(s, f), hm, decide_eq_true rfl⟩

/-- No form says something of every name. -/
theorem some_other (fs : List (Text × Option Answer)) : ∃ s, says fs s = false := by
  have bound : ∃ m, ∀ f ∈ fs, f.1.units.length ≤ m := by
    induction fs with
    | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
    | cons f fs ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨max f.1.units.length m, fun g hg => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (hm g hg) (Nat.le_max_right _ _)
  obtain ⟨m, hm⟩ := bound
  refine ⟨.ofUnits (.replicate (m + 1) 0), ?_⟩
  cases h : says fs (.ofUnits (.replicate (m + 1) 0)) with
  | false => rfl
  | true =>
    obtain ⟨f, hf⟩ := says_iff.1 h
    have := hm _ hf
    rw [Text.units_ofUnits _ fun u hu => by rw [(List.mem_replicate.1 hu).2]; decide, List.length_replicate] at this
    omega

theorem plain_unique {s : Text} : ∀ {fs : List (Text × Option Answer)} {f g : Option Answer}, arePlainFields fs = true → (s, f) ∈ fs → (s, g) ∈ fs → f = g
  | [], _, _, _, h, _ => absurd h List.not_mem_nil
  | (t, e) :: fs, f, g, hp, hf, hg => by
    have new : says fs t = false ∧ arePlainFields fs = true := by
      cases e with
      | none => exact (Bool.and_eq_true_iff.1 hp).imp_left fun h => by simpa using h
      | some e => exact ⟨by simpa using (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hp).1).1, (Bool.and_eq_true_iff.1 hp).2⟩
    have other {f : Option Answer} (h : (t, f) ∈ fs) : False := by rw [says_iff.2 ⟨f, h⟩] at new; cases new.1
    rcases List.mem_cons.1 hf with hf | hf' <;> rcases List.mem_cons.1 hg with hg | hg'
    · cases hf; cases hg; rfl
    · cases hf; exact (other hg').elim
    · cases hg; exact (other hf').elim
    · exact plain_unique new.2 hf' hg'

/-- Where a list of pairs has a name, and which number that is. -/
theorem lookup_at {α : Type} {s : Text} {a : α} : ∀ {ps : List (Text × α)}, lookup Hashed.same s ps = some a → ∃ i : Nat, ps[i]? = some (s, a) ∧
    ∀ (ws : List Lang), ws.length = ps.length → lookup Hashed.same s ((ps.map (·.1)).zip ws) = ws[i]?
  | [], h => by cases h
  | (t, b) :: ps, h => by
    unfold lookup at h
    cases e : Hashed.same s t with
    | true =>
      rw [e] at h; cases h
      refine ⟨0, congrArg (fun t => some (t, a)) (is_same.1 e).symm, fun ws size => ?_⟩
      cases ws with
      | nil => cases size
      | cons w ws => simp only [List.map_cons, List.zip_cons_cons, lookup, e]; rfl
    | false =>
      rw [e] at h
      obtain ⟨i, hi, each⟩ := lookup_at h
      refine ⟨i + 1, hi, fun ws size => ?_⟩
      cases ws with
      | nil => cases size
      | cons w ws => simp only [List.map_cons, List.zip_cons_cons, lookup, e]; exact each ws (Nat.succ.inj size)

theorem lookup_zip_none {α : Type} {s : Text} : ∀ {ps : List (Text × α)} {ws : List Lang}, lookup Hashed.same s ps = none → lookup Hashed.same s ((ps.map (·.1)).zip ws) = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | (t, b) :: ps, w :: ws, h => by
    unfold lookup at h
    cases e : Hashed.same s t with
    | true => rw [e] at h; cases h
    | false => rw [e] at h; simp only [List.map_cons, List.zip_cons_cons, lookup, e]; exact lookup_zip_none h

/-- The names of an object that stands for a form, with what they give. -/
def valuesOf (ss : List (Text × Small)) : List (Text × Lang) := ss.map fun s => (s.1, s.2.val)

theorem smallFields_named {s : Text} : ∀ (fs : List (Text × Option Answer)) {n k : Nat} {t : Small}, (s, t) ∈ smallFields B n k fs → ∃ f, (s, some f) ∈ fs
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (_, none) :: fs, _, _, _, h => let ⟨f, hf⟩ := smallFields_named fs h; ⟨f, List.mem_cons_of_mem _ hf⟩
  | (_, some e) :: fs, _, _, _, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨e, List.mem_cons_self⟩
    · obtain ⟨f, hf⟩ := smallFields_named fs h; exact ⟨f, List.mem_cons_of_mem _ hf⟩

theorem smallFields_none {s : Text} {fs : List (Text × Option Answer)} {n k : Nat} (hp : arePlainFields fs = true) (h : (s, none) ∈ fs) :
    lookup Hashed.same s (valuesOf (smallFields B n k fs)) = none := by
  cases hl : lookup Hashed.same s (valuesOf (smallFields B n k fs)) with
  | none => rfl
  | some a =>
    obtain ⟨⟨t, x⟩, hm, e⟩ := List.mem_map.1 (lookup_mem hl)
    cases e
    obtain ⟨f, hf⟩ := smallFields_named fs hm
    cases plain_unique hp h hf

theorem smallFields_some {s : Text} {f : Answer} : ∀ {fs : List (Text × Option Answer)} {n k : Nat}, arePlainFields fs = true → (s, some f) ∈ fs →
    ∃ t, (s, t) ∈ smallFields B n k fs ∧ lookup Hashed.same s (valuesOf (smallFields B n k fs)) = some t.val
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (t, none) :: fs, n, k, hp, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h
    · exact smallFields_some (fs := fs) (Bool.and_eq_true_iff.1 hp).2 h
  | (t, some e) :: fs, n, k, hp, h => by
    obtain ⟨hp, hp'⟩ := Bool.and_eq_true_iff.1 hp
    have new : says fs t = false := by simpa using (Bool.and_eq_true_iff.1 hp).1
    rcases List.mem_cons.1 h with h | h
    · cases h
      refine ⟨_, List.mem_cons_self, ?_⟩
      simp only [valuesOf, smallFields, List.map_cons, lookup, show Hashed.same s s = true from is_same.2 rfl]
    · obtain ⟨x, hx, e'⟩ := smallFields_some (n := n + (small B n k e).cells.length) (k := k + (small B n k e).shapes.length) hp' h
      refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
      have : Hashed.same s t = false := Bool.eq_false_iff.2 fun h' => by rw [← is_same.1 h', says_iff.2 ⟨_, h⟩] at new; cases new
      simp only [valuesOf, smallFields, List.map_cons, lookup, this]
      exact e'

/-! ### Each form -/

/-- An Array of which nobody asked for an element. -/
theorem list_stands {vs : List Value} {w : Lang} {rs : List Ref} {least : Nat} (at_ : IsAt τ B' (.array vs) w rs) (nd : rs.Nodup) (hl : least ≤ vs.length) :
    Stands τ B B' n k (listOf B n k least).cells (listOf B n k least).shapes [some (sizeAs vs)] (· ∈ rs) fun G => G.lang (listOf B n k least).val = w := by
  cases at_ with
  | @array _ ws own r l is few size owned at_ =>
  obtain ⟨ne, hr, hl', nd⟩ := nodup_cons₂ nd
  have whole : Shape.Has (M := EcmaEngine.model .v8) (.whole (some least) (some mostLength)) (⟨.num (Binary64.ofMath (.int ws.length)), rfl⟩ : Lang).val := by
    refine .whole _ (ws.length : Int) ?_ (ShortcutCorrect.Dates.view_int (M := EcmaEngine.model .v8) (n := (ws.length : Int)) ?_)
    · unfold liesIn
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by rw [size]; exact Int.ofNat_le.2 hl, by rw [size]; exact Int.ofNat_le.2 few⟩
    · rw [size]; exact Nat.le_trans few (by decide)
  have fit : Fit [.whole (some least) (some mostLength)] [some (sizeAs vs)] [⟨.num (Binary64.ofMath (.int ws.length)), rfl⟩] := by
    have e : sizeAs vs = ⟨.num (Binary64.ofMath (.int ws.length)), rfl⟩ := by unfold sizeAs; rw [size]
    rw [e]; exact .is _ .nil
  refine (Stands.object (unsaid := some ofElements) (cs := []) (own := fun _ => False) is (.unknown whole fit) id id ne ?_ (fun p hp => ⟨_, congrArg Prod.fst (List.mem_singleton.1 hp)⟩) ?_).imp ?_ fun _ h => h
  · intro G hb a
    simp only [arrayFields, objectFields, Filling.fields, List.cons_append, List.nil_append, List.map_cons, List.map_nil, Filling.val, hb.array, a]
  · intro G hq no
    refine { found := fun key hk => ?_, symbols := fun s q h => ?_, all := fun all => ?_ }
    · cases key with
      | sym s => rw [lookup_other fun p hp => by obtain ⟨t, e⟩ := elements_keys p hp; rw [e]; exact nofun, lookup_other fun p hp => by rw [List.mem_singleton.1 hp]; exact nofun]; rfl
      | str s =>
        have hk : ofElements s = false := by rw [← hk]; exact (no s).symm
        show lookup Hashed.same (Key.str s : Key sorts) _ = _
        by_cases e : s = lengthText
        · subst e
          have same : Hashed.same (Key.str lengthText : Key sorts) (.str lengthText) = true := is_same.2 rfl
          simp only [elements, lookup, same, Option.map_some]
          exact congrArg (fun v : Lang => some (Property.data v true false false)) hq.symm
        · have other : ∀ p ∈ elements ws, p.1 ≠ .str s := fun p hp => by
            rcases List.mem_cons.1 hp with rfl | hp
            · intro c; injection c with c; exact e c.symm
            · obtain ⟨t, e', ht⟩ := indexed_keys ws 0 p hp
              rw [e']; intro c; injection c with c; subst c; rw [ht] at hk; cases hk
          rw [lookup_other other, lookup_other fun p hp => by rw [List.mem_singleton.1 hp]; intro c; injection c with c; exact e c.symm]; rfl
    · obtain ⟨t, e⟩ := elements_keys _ h; cases e
    · have := all (indexText 0)
      rw [no, show (Open.mk (objectCell (arrayFields B.array (n + 1)) [(.str lengthText, .data ⟨.sym (B.sym k), rfl⟩ true false false)]) (some ofElements)).isUnsaid (indexText 0) = ofElements (indexText 0) from rfl,
        ofElements_index] at this
      cases this
  · rintro x (rfl | rfl | h)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact h.elim

mutual
/-- Whatever JSON value has a form: what stands for the form stands for it in the real store. -/
theorem small_stands : ∀ (f : Answer) {n k : Nat} {v : Value} {w : Lang} {rs : List Ref}, f.isPlain = true → Has f v → IsAt τ B' v w rs → rs.Nodup → B.most = B'.most →
    Stands τ B B' n k (small B n k f).cells (small B n k f).shapes (unknownsOf f v) (· ∈ rs) fun G => G.lang (small B n k f).val = w
  | .any, _, _, _, w, _, _, _, _, _, _ => .unknown (.any _ w.isLanguageValue) (.any _ .nil)
  | .null, _, _, _, _, _, _, h, at_, _, _ => by cases h; cases at_; exact .known fun _ => rfl
  | .bool b, _, _, _, _, _, _, h, at_, _, _ => by cases h; cases at_; exact .known fun _ => rfl
  | .number, _, _, _, _, _, _, h, at_, _, _ => by cases h; cases at_; exact .unknown (.number _) (.is _ .nil)
  | .string, _, _, _, _, _, _, h, at_, _, hm => by cases h; cases at_ with | string s hs => exact .unknown (.string _ (hm ▸ hs)) (.is _ .nil)
  | .list, _, _, _, _, _, _, h, at_, nd, _ => by cases h; exact list_stands at_ nd (Nat.zero_le _)
  | .longer, _, _, _, _, _, _, h, at_, nd, _ => by cases h with | longer hl => exact list_stands at_ nd hl
  | .array es, n, k, _, _, _, hp, h, at_, nd, hm => by
    cases h with
    | array size each =>
    cases at_ with
    | array is few size' owned at_ =>
    obtain ⟨ne, hr, hl, nd⟩ := nodup_cons₂ nd
    have all := smallAll_stands es (n := n + 2) (k := k) hp size size' owned each at_ nd hm
    refine (Stands.object (unsaid := none) is all hr hl ne ?_ elements_keys ?_).imp ?_ fun _ h => h
    · intro G hb a
      simp only [arrayFields, objectFields, Filling.fields, List.cons_append, List.nil_append, List.map_cons, List.map_nil, Filling.val, hb.array, a]
    · intro G hq no
      refine .of_others (fun p hp => by obtain ⟨s, e⟩ := elements_keys p hp; rw [e]; rfl) ?_
      have none_ : ∀ k, isNamed (S := sorts) (G.unsaid n) k = false := isNamed_none no
      rw [others_none none_, others_none none_, ← elements_map, ← hq, List.map_map]; rfl
    · rintro x (rfl | rfl | h)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  | .object fs, n, k, _, _, _, hp, h, at_, nd, hm => by
    cases h with
    | @object _ ps without there each =>
    cases at_ with
    | @object _ ws own r l is size owned at_ =>
    obtain ⟨ne, hr, hl, nd⟩ := nodup_cons₂ nd
    have all := smallFields_stands fs (n := n + 2) (k := k) hp there each size owned at_ nd hm
    have inside {x : Ref} (h : ∃ (i : Nat) (rs : List Ref) (s : Text) (v : Value), ps[i]? = some (s, v) ∧ own[i]? = some rs ∧ says fs s = true ∧ x ∈ rs) : x ∈ own.flatten :=
      let ⟨_, rs, _, _, _, hi, _, h⟩ := h; List.mem_flatten.2 ⟨rs, List.mem_of_getElem? hi, h⟩
    refine (Stands.object is all (fun h => hr (inside h)) (fun h => hl (inside h)) ne ?_ named_keys ?_).imp ?_ fun _ h => h
    · intro G hb a
      simp only [objectFields, Filling.fields, List.map_cons, List.map_nil, Filling.val, hb.object, a]
    · intro G hq no
      have known (s : Text) (h : G.unsaid n s = false) : says fs s = true := by
        rw [no] at h
        have h : (!says fs s) = false := h
        simpa using h
      refine { found := fun key hk => ?_, symbols := fun s q h => ?_, all := fun all => ?_ }
      · cases key with
        | sym s =>
          rw [lookup_other fun p hp => by obtain ⟨t, e⟩ := named_keys p hp; rw [e]; exact nofun, lookup_other fun p hp => by obtain ⟨t, e⟩ := named_keys p hp; rw [e]; exact nofun]; rfl
        | str s =>
          obtain ⟨f, hf⟩ := says_iff.1 (known s hk)
          show lookup Hashed.same (Key.str s : Key sorts) _ = _
          rw [lookup_named, lookup_named]
          cases f with
          | none => rw [lookup_zip_none (without s hf)]; exact (congrArg (fun o => Option.map G.property (Option.map plain o)) (smallFields_none hp hf)).symm
          | some f =>
            obtain ⟨t, ht, e⟩ := smallFields_some (B := B) (n := n + 2) (k := k) hp hf
            rw [hq s t ht]; exact (congrArg (fun o => Option.map G.property (Option.map plain o)) e).symm
      · obtain ⟨t, e⟩ := named_keys _ h; cases e
      · obtain ⟨s, hs⟩ := some_other fs
        rw [known s (all s)] at hs; cases hs
    · rintro x (rfl | rfl | h)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (inside h))
/-- The same for the elements of an Array. -/
theorem smallAll_stands : ∀ (es : List Answer) {n k : Nat} {vs : List Value} {ws : List Lang} {own : List (List Ref)}, arePlain es = true → vs.length = es.length → ws.length = vs.length →
    own.length = vs.length → (∀ (i : Nat) (e : Answer) (v : Value), es[i]? = some e → vs[i]? = some v → Has e v) →
    (∀ (i : Nat) (v : Value) (w : Lang) (rs : List Ref), vs[i]? = some v → ws[i]? = some w → own[i]? = some rs → IsAt τ B' v w rs) → own.flatten.Nodup → B.most = B'.most →
    Stands τ B B' n k ((smallAll B n k es).flatMap (·.cells)) ((smallAll B n k es).flatMap (·.shapes)) (unknownsOfAll es vs) (· ∈ own.flatten) fun G => (smallAll B n k es).map (fun s => G.lang s.val) = ws
  | [], _, _, vs, ws, _, _, h₁, h₂, _, _, _, _, _ => by
    cases vs with
    | cons => cases h₁
    | nil => cases ws with
      | cons => cases h₂
      | nil => exact .known fun _ => rfl
  | e :: es, n, k, [], _, _, _, h₁, _, _, _, _, _, _ => by cases h₁
  | e :: es, n, k, _ :: _, [], _, _, _, h₂, _, _, _, _, _ => by cases h₂
  | e :: es, n, k, _ :: _, _ :: _, [], _, _, _, h₃, _, _, _, _ => by cases h₃
  | e :: es, n, k, v :: vs, w :: ws, rs :: own, hp, h₁, h₂, h₃, each, at_, nd, hm => by
    obtain ⟨hp₁, hp₂⟩ := Bool.and_eq_true_iff.1 hp
    obtain ⟨nd₁, nd₂, apart⟩ := List.nodup_append.1 (show (rs ++ own.flatten).Nodup from nd)
    have one := small_stands e (n := n) (k := k) hp₁ (each 0 e v rfl rfl) (at_ 0 v w rs rfl rfl rfl) nd₁ hm
    have rest := smallAll_stands es (n := n + (small B n k e).cells.length) (k := k + (small B n k e).shapes.length) hp₂ (Nat.succ.inj h₁) (Nat.succ.inj h₂) (Nat.succ.inj h₃)
      (fun i => each (i + 1)) (fun i => at_ (i + 1)) nd₂ hm
    exact (one.append rest fun r hr hr' => apart r hr r hr' rfl).imp (fun r h => List.mem_append.2 h) fun G ⟨h, h'⟩ => by
      show G.lang (small B n k e).val :: _ = _
      rw [h]; exact congrArg (w :: ·) h'
/-- The same for the names of an object. Each has the value that the real object has there, wherever that is among the others. -/
theorem smallFields_stands : ∀ (fs : List (Text × Option Answer)) {n k : Nat} {ps : List (Text × Value)} {ws : List Lang} {own : List (List Ref)}, arePlainFields fs = true →
    (∀ s f, (s, some f) ∈ fs → (lookup Hashed.same s ps).isSome = true) → (∀ s f v, (s, some f) ∈ fs → lookup Hashed.same s ps = some v → Has f v) → ws.length = ps.length →
    own.length = ps.length → (∀ (i : Nat) (s : Text) (v : Value) (w : Lang) (rs : List Ref), ps[i]? = some (s, v) → ws[i]? = some w → own[i]? = some rs → IsAt τ B' v w rs) →
    own.flatten.Nodup → B.most = B'.most →
    Stands τ B B' n k ((smallFields B n k fs).flatMap (·.2.cells)) ((smallFields B n k fs).flatMap (·.2.shapes)) (unknownsOfFields fs ps)
      (fun r => ∃ (i : Nat) (rs : List Ref) (s : Text) (v : Value), ps[i]? = some (s, v) ∧ own[i]? = some rs ∧ says fs s = true ∧ r ∈ rs)
      fun G => ∀ s t, (s, t) ∈ smallFields B n k fs → lookup Hashed.same s ((ps.map (·.1)).zip ws) = some (G.lang t.val)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => .known fun _ _ _ h => absurd h List.not_mem_nil
  | (s, none) :: fs, n, k, _, _, _, hp, there, each, size, owned, at_, nd, hm =>
    (smallFields_stands fs (n := n) (k := k) (Bool.and_eq_true_iff.1 hp).2 (fun s f h => there s f (List.mem_cons_of_mem _ h)) (fun s f v h => each s f v (List.mem_cons_of_mem _ h))
      size owned at_ nd hm).imp (fun _ ⟨i, rs, t, v, h₁, h₂, h₃, h₄⟩ => ⟨i, rs, t, v, h₁, h₂, says_iff.2 ((says_iff.1 h₃).imp fun _ h => List.mem_cons_of_mem _ h), h₄⟩) fun _ h => h
  | (s, some f) :: fs, n, k, ps, ws, own, hp, there, each, size, owned, at_, nd, hm => by
    obtain ⟨hp, hp₂⟩ := Bool.and_eq_true_iff.1 hp
    obtain ⟨new, hp₁⟩ := Bool.and_eq_true_iff.1 hp
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (there s f List.mem_cons_self)
    obtain ⟨i, hi, hz⟩ := lookup_at hv
    have lt := (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨w, hw⟩ : ∃ w, ws[i]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨rs, hr⟩ : ∃ rs, own[i]? = some rs := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have one := small_stands f (n := n) (k := k) hp₁ (each s f v List.mem_cons_self hv) (at_ i s v w rs hi hw hr) (flatten_nodup nd hr) hm
    have rest := smallFields_stands fs (n := n + (small B n k f).cells.length) (k := k + (small B n k f).shapes.length) hp₂ (fun s f h => there s f (List.mem_cons_of_mem _ h))
      (fun s f v h => each s f v (List.mem_cons_of_mem _ h)) size owned at_ nd hm
    have same : unknownsOfFields ((s, some f) :: fs) ps = unknownsOf f v ++ unknownsOfFields fs ps := by rw [unknownsOfFields, hv]
    rw [same]
    refine (one.append rest fun r h ⟨j, rs', t, v', h₁, h₂, h₃, h₄⟩ => flatten_apart nd hr h₂ (fun e => ?_) r h h₄).imp (fun r h => ?_) fun G ⟨h, h'⟩ s' t ht => ?_
    · subst e
      rw [hi] at h₁; cases h₁
      rw [h₃] at new; cases new
    · rcases h with h | ⟨j, rs', t, v', h₁, h₂, h₃, h₄⟩
      · exact ⟨i, rs, s, v, hi, hr, says_iff.2 ⟨_, List.mem_cons_self⟩, h⟩
      · exact ⟨j, rs', t, v', h₁, h₂, says_iff.2 ((says_iff.1 h₃).imp fun _ h => List.mem_cons_of_mem _ h), h₄⟩
    · rcases List.mem_cons.1 ht with e | ht
      · cases e; rw [hz ws size, hw]; exact congrArg some h.symm
      · exact h' s' t ht
end

end

end Facts.Json
