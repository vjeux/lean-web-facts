import Facts.Anywhere
import Facts.JsonFill

/-!
# Data

What a theorem for every piece of data speaks of (spec 031 DEC-5): a value without parts, or an object with names. A real value stands for it when its object has exactly these properties, each
with a value that stands for the part. The cells of the data are kept apart, in a `Heap`, and nobody changes them. So they stand for the same all the time.

A `Form` takes such a thing apart as far as a run needs it: what is at each place, or that it is an unknown there. `Form.build` has the cells that stand for a form in a run with unknowns, and
`build_stands` says that they stand for it in every real store that has the data.
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

/-- A value without parts, where that can be one that refers to a cell of the loaded program, such as a function, or an object with these names in this order. -/
inductive Data where
  | val (v : Val sorts)
  | object (ps : List (Text × Data))
deriving Inhabited

/-- The cells of the data. -/
abbrev Heap := Nat → Option Cell

/-- Where the prototype of all objects is, in the store of the loaded program. -/
structure Protos where
  object : Ref

/-- A real value stands for data: the cells of the loaded program are where `B` says, and those of the data are in `Φ`. -/
inductive Stands (B : Filling sorts) (O : Protos) (Φ : Heap) : Val sorts → Data → Prop where
  | val (v : Val sorts) : Stands B O Φ (B.val v) (.val v)
  | object {ps : List (Text × Data)} {ws : List Lang} {r l : Ref} {c e : Cell} (here : Φ r = some c) (is : Only c n%"Object" (objectFields (B.addr O.object) l) (named ((ps.map (·.1)).zip ws)))
      (list : Φ l = some e) (empty : Only e n%"List" [] []) (size : ws.length = ps.length)
      (each : ∀ (i : Nat) (s : Text) (d : Data) (w : Lang), ps[i]? = some (s, d) → ws[i]? = some w → Stands B O Φ w.val d) : Stands B O Φ (.obj r) (.object ps)

/-! ## Forms -/

/-- How far something is taken apart. -/
inductive Form where
  /-- this very value -/
  | exactly (v : Lang)
  /-- some String, with at most `most` code units -/
  | text (most : Nat)
  /-- some Number -/
  | number
  /-- anything, and no step looks at it -/
  | any
  /-- an object with exactly these names, and a form for each part -/
  | object (fs : List (Text × Form))
deriving Inhabited

mutual
/-- What is at the unknown places of a form, one after the other, when something has that form. -/
def Form.parts : Form → Data → Option (List Data)
  | .exactly v, .val w => if w = v.val then some [] else none
  | .text most, .val (.str s) => if s.length ≤ most then some [.val (.str s)] else none
  | .number, .val (.num x) => some [.val (.num x)]
  | .any, d => some [d]
  | .object fs, .object ps => partsOf fs ps
  | _, _ => none
def partsOf : List (Text × Form) → List (Text × Data) → Option (List Data)
  | [], [] => some []
  | (s, f) :: fs, (t, d) :: ps => if s = t then
      match f.parts d, partsOf fs ps with
      | some a, some b => some (a ++ b)
      | _, _ => none
    else none
  | _, _ => none
end

/-- What stands for a form in a run with unknowns: a value, its cells, which are at one address after the other, and the shapes of its unknowns, which have one number after the other. -/
structure Built where
  val : Lang
  cells : List Cell := []
  shapes : List Shape := []

mutual
/-- What stands for a form, when its cells are at `n` and after, and its unknowns have the numbers from `k` on. -/
def Form.build (O : Protos) (n k : Nat) : Form → Built
  | .exactly v => { val := v }
  | .text most => { val := ⟨.sym k, rfl⟩, shapes := [.string most] }
  | .number => { val := ⟨.sym k, rfl⟩, shapes := [.number] }
  | .any => { val := ⟨.sym k, rfl⟩, shapes := [.any] }
  | .object fs =>
    let ss := buildAll O (n + 2) k fs
    { val := ⟨.obj n, rfl⟩
      cells := objectCell (objectFields O.object (n + 1)) (named (ss.map fun s => (s.1, s.2.val))) :: listCell.cell :: ss.flatMap (·.2.cells)
      shapes := ss.flatMap (·.2.shapes) }
def buildAll (O : Protos) (n k : Nat) : List (Text × Form) → List (Text × Built)
  | [] => []
  | (s, f) :: fs => let b := f.build O n k; (s, b) :: buildAll O (n + b.cells.length) (k + b.shapes.length) fs
end

mutual
/-- Whether the values in a form refer only to cells below `n`, those of the loaded program. -/
def Form.isClosed (n : Nat) : Form → Bool
  | .exactly v => (Knowledge.nothing (S := sorts)).within n v.val
  | .object fs => areClosed n fs
  | _ => true
def areClosed (n : Nat) : List (Text × Form) → Bool
  | [] => true
  | (_, f) :: fs => f.isClosed n && areClosed n fs
end

/-! ## They stand for it -/

/-- A filling that says where some cells are and what some unknowns are, and hides nothing. -/
structure Puts (B G : Filling sorts) (m n k : Nat) (to : List Ref) (us : List Lang) : Prop where
  ground : Agree (Knowledge.nothing (S := sorts)) m B G
  addr : ∀ (i : Nat) (r : Ref), to[i]? = some r → G.addr (n + i) = r
  unknown : ∀ (i : Nat) (u : Lang), us[i]? = some u → G.unknown (k + i) = some u
  unsaid : ∀ r s, G.unsaid r s = false
  secret : ∀ r, G.secret r = false

/-- Cells and unknowns that stand for `ds` in the heap, whatever the filling is that puts them there. `Q` is so of it. -/
def Fits (B : Filling sorts) (O : Protos) (Φ : Heap) (m n k : Nat) (cells : List Cell) (shapes : List Shape) (ds : List Data) (Q : Filling sorts → Prop) : Prop :=
  ∃ (to : List Ref) (us : List Lang), to.length = cells.length ∧ us.length = shapes.length ∧ ds.length = shapes.length ∧ (∀ t ∈ to, (Φ t).isSome = true) ∧
    (∀ (i : Nat) (u : Lang) (d : Data), us[i]? = some u → ds[i]? = some d → Stands B O Φ u.val d) ∧
    (∀ (i : Nat) (s : Shape) (u : Lang), shapes[i]? = some s → us[i]? = some u → s.Has (M := EcmaEngine.model .v8) u.val) ∧
    ∀ G : Filling sorts, Puts B G m n k to us → Q G ∧ ∀ (i : Nat) (c : Cell), cells[i]? = some c → ∃ r d, to[i]? = some r ∧ Φ r = some d ∧ CellFilled G (n + i) c d

section
variable {B : Filling sorts} {O : Protos} {Φ : Heap} {m n k : Nat} {cs cs' : List Cell} {ss ss' : List Shape} {ds ds' : List Data} {Q Q' : Filling sorts → Prop}

theorem Fits.imp (h : Fits B O Φ m n k cs ss ds Q) (hq : ∀ G, Q G → Q' G) : Fits B O Φ m n k cs ss ds Q' := by
  obtain ⟨to, us, h₁, h₂, h₃, h₀, h₄, h₅, h₆⟩ := h
  exact ⟨to, us, h₁, h₂, h₃, h₀, h₄, h₅, fun G hp => (h₆ G hp).imp_left (hq G)⟩

/-- No cell, and no unknown. -/
theorem Fits.known (hq : ∀ G, Agree (Knowledge.nothing (S := sorts)) m B G → Q G) : Fits B O Φ m n k [] [] [] Q :=
  ⟨[], [], rfl, rfl, rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ _ h => absurd h nofun, fun _ _ _ h => absurd h nofun, fun G hp => ⟨hq G hp.ground, fun _ _ h => absurd h nofun⟩⟩

/-- One unknown. -/
theorem Fits.unknown {s : Shape} {w : Lang} {d : Data} (hs : s.Has (M := EcmaEngine.model .v8) w.val) (h : Stands B O Φ w.val d) :
    Fits B O Φ m n k [] [s] [d] fun G => G.lang ⟨.sym k, rfl⟩ = w := by
  refine ⟨[], [w], rfl, rfl, rfl, fun _ h => absurd h List.not_mem_nil, fun i u d' hu hd => ?_, fun i s' u hs' hu => ?_, fun G hp => ⟨LanguageValue.same (G.val_sym_unknown (hp.unknown 0 w rfl)), fun _ _ h => absurd h nofun⟩⟩
  · cases i with
    | zero => cases hu; cases hd; exact h
    | succ i => cases hu
  · cases i with
    | zero => cases hs'; cases hu; exact hs
    | succ i => cases hu

theorem Fits.append (h : Fits B O Φ m n k cs ss ds Q) (h' : Fits B O Φ m (n + cs.length) (k + ss.length) cs' ss' ds' Q') :
    Fits B O Φ m n k (cs ++ cs') (ss ++ ss') (ds ++ ds') fun G => Q G ∧ Q' G := by
  obtain ⟨to, us, h₁, h₂, h₃, h₀, h₄, h₅, h₆⟩ := h
  obtain ⟨to', us', h₁', h₂', h₃', h₀', h₄', h₅', h₆'⟩ := h'
  refine ⟨to ++ to', us ++ us', by simp only [List.length_append, h₁, h₁'], by simp only [List.length_append, h₂, h₂'], by simp only [List.length_append, h₃, h₃'],
    fun t ht => (List.mem_append.1 ht).elim (h₀ t) (h₀' t), ?_, ?_, fun G hp => ?_⟩
  · intro i u d hu hd
    rcases Nat.lt_or_ge i us.length with lt | ge
    · rw [List.getElem?_append_left lt] at hu
      rw [List.getElem?_append_left (by omega)] at hd
      exact h₄ i u d hu hd
    · rw [List.getElem?_append_right ge] at hu
      rw [List.getElem?_append_right (by omega), show ds.length = us.length by omega] at hd
      exact h₄' _ u d hu hd
  · intro i s u hs hu
    rcases Nat.lt_or_ge i us.length with lt | ge
    · rw [List.getElem?_append_left lt] at hu
      rw [List.getElem?_append_left (by omega)] at hs
      exact h₅ i s u hs hu
    · rw [List.getElem?_append_right ge] at hu
      rw [List.getElem?_append_right (by omega), show ss.length = us.length by omega] at hs
      exact h₅' _ s u hs hu
  · have left := h₆ G ⟨hp.ground, fun i r hr => hp.addr i r (getElem?_left hr), fun i u hu => hp.unknown i u (getElem?_left hu), hp.unsaid, hp.secret⟩
    have right := h₆' G ⟨hp.ground, fun i r hr => by rw [Nat.add_assoc]; exact hp.addr _ r (getElem?_right h₁ hr), fun i u hu => by rw [Nat.add_assoc]; exact hp.unknown _ u (getElem?_right h₂ hu),
      hp.unsaid, hp.secret⟩
    refine ⟨⟨left.1, right.1⟩, fun i c hc => ?_⟩
    rcases getElem?_either hc with hl | ⟨j, rfl, hr⟩
    · obtain ⟨r, d, hr, hd, hf⟩ := left.2 i c hl; exact ⟨r, d, getElem?_left hr, hd, hf⟩
    · obtain ⟨r, d, hr, hd, hf⟩ := right.2 j c hr
      exact ⟨r, d, getElem?_right h₁ hr, hd, by rw [← Nat.add_assoc]; exact hf⟩

/-- An object and the List of its private elements, in front of what its properties lead to. -/
theorem Fits.object {r l : Ref} {c e : Cell} {vs : List (Text × Lang)} {qs : Props} (hO : O.object < m) (here : Φ r = some c) (is : Only c n%"Object" (objectFields (B.addr O.object) l) qs)
    (list : Φ l = some e) (empty : Only e n%"List" [] []) (h : Fits B O Φ m (n + 2) k cs ss ds Q) (props : ∀ G, Q G → qs = (named vs).map fun p => (G.key p.1, G.property p.2)) :
    Fits B O Φ m n k (objectCell (objectFields O.object (n + 1)) (named vs) :: listCell.cell :: cs) ss ds fun G => G.lang ⟨.obj n, rfl⟩ = ⟨.obj r, rfl⟩ := by
  obtain ⟨to, us, h₁, h₂, h₃, h₀, h₄, h₅, h₆⟩ := h
  refine ⟨r :: l :: to, us, by simp only [List.length_cons, h₁], h₂, h₃, fun t ht => ?_, h₄, h₅, fun G hp => ?_⟩
  · rcases List.mem_cons.1 ht with rfl | ht
    · rw [here]; rfl
    · rcases List.mem_cons.1 ht with rfl | ht
      · rw [list]; rfl
      · exact h₀ t ht
  have a₀ : G.addr n = r := hp.addr 0 r rfl
  have a₁ : G.addr (n + 1) = l := hp.addr 1 l rfl
  have a₂ : G.addr O.object = B.addr O.object := (hp.ground.addr _ hO).symm
  obtain ⟨hq, hf⟩ := h₆ G ⟨hp.ground, fun i x hx => by rw [Nat.add_assoc, Nat.add_comm 2]; exact hp.addr (i + 2) x hx, hp.unknown, hp.unsaid, hp.secret⟩
  refine ⟨LanguageValue.same (congrArg Val.obj a₀), fun i o ho => ?_⟩
  match i, ho with
  | 0, ho =>
    cases ho
    refine ⟨r, c, rfl, here, object_filled is (hp.secret _) ?_ (.of_others (fun p hp => by obtain ⟨s, e⟩ := named_keys p hp; rw [e]; rfl) ?_) named_keys⟩
    · simp only [objectFields, Filling.fields, List.map_cons, List.map_nil, Filling.val, a₁, a₂]
    · rw [others_none (isNamed_none (hp.unsaid _)), others_none (isNamed_none (hp.unsaid _))]; exact props G hq
  | 1, ho => cases ho; exact ⟨l, e, rfl, list, list_filled empty⟩
  | i + 2, ho =>
    obtain ⟨r', d, hr, hd, hf⟩ := hf i o ho
    exact ⟨r', d, hr, hd, by rw [show n + (i + 2) = n + 2 + i by omega]; exact hf⟩

/-- What is at the unknown places of some forms is as much as their unknowns, and the values of an object have the names of its parts. -/
theorem named_zip {G : Filling sorts} {vs : List (Text × Lang)} {s : Text} {v w : Lang} (hv : G.lang v = w) {ts : List (Text × Lang)} (h : ts = vs.map fun p => (p.1, G.lang p.2)) :
    (s, w) :: ts = ((s, v) :: vs).map fun p => (p.1, G.lang p.2) := by rw [List.map_cons, hv, h]

theorem named_map (G : Filling sorts) (vs : List (Text × Lang)) : named (vs.map fun p => (p.1, G.lang p.2)) = (named vs).map fun p => (G.key p.1, G.property p.2) := by
  unfold named
  rw [List.map_map, List.map_map]; rfl

theorem Stands.val_eq {u v : Val sorts} (h : Stands B O Φ u (.val v)) : u = B.val v := by cases h; rfl

mutual
/-- spec 031 DEC-5: what stands for a form in a run with unknowns stands in the real store for everything that has the form, wherever its cells are and whether some of them are the same. -/
theorem build_stands (hO : O.object < m) : ∀ (f : Form) {n k : Nat} {w : Lang} {d : Data} {ds : List Data}, f.isClosed m = true → Stands B O Φ w.val d → f.parts d = some ds →
    Fits B O Φ m n k (f.build O n k).cells (f.build O n k).shapes ds fun G => G.lang (f.build O n k).val = w
  | .exactly v, n, k, w, d, ds, hc, h, hp => by
    cases d with
    | object => cases hp
    | val u =>
      simp only [Form.parts] at hp
      split at hp
      case isFalse => cases hp
      next e =>
      cases hp
      refine .known fun G hG => LanguageValue.same ?_
      rw [h.val_eq, e]
      exact (hG.val (show (Knowledge.nothing (S := sorts)).within m v.val = true from hc)).symm
  | .text most, n, k, w, d, ds, _, h, hp => by
    cases d with
    | object => cases hp
    | val u => cases u with
      | str s =>
        simp only [Form.parts] at hp
        split at hp
        case isFalse => cases hp
        next le =>
        cases hp
        refine .unknown ?_ h
        rw [h.val_eq]; exact .string _ le
      | _ => cases hp
  | .number, n, k, w, d, ds, _, h, hp => by
    cases d with
    | object => cases hp
    | val u => cases u with
      | num x =>
        cases hp
        refine .unknown ?_ h
        rw [h.val_eq]; exact .number _
      | _ => cases hp
  | .any, n, k, w, d, ds, _, h, hp => by
    have hp : some [d] = some ds := by cases d <;> exact hp
    cases hp
    exact .unknown (.any _ w.isLanguageValue) h
  | .object fs, n, k, w, d, ds, hc, h, hp => by
    cases d with
    | val => cases hp
    | object ps =>
      obtain ⟨u, hu⟩ := w
      cases h with
      | @object _ ws r l c e here is list empty size each =>
        exact (Fits.object hO here is list empty (buildAll_stands hO fs hc size each hp) fun G hq => by rw [hq]; exact named_map G _).imp fun _ h => h
theorem buildAll_stands (hO : O.object < m) : ∀ (fs : List (Text × Form)) {n k : Nat} {ps : List (Text × Data)} {ws : List Lang} {ds : List Data}, areClosed m fs = true → ws.length = ps.length →
    (∀ (i : Nat) (s : Text) (d : Data) (w : Lang), ps[i]? = some (s, d) → ws[i]? = some w → Stands B O Φ w.val d) → partsOf fs ps = some ds →
    Fits B O Φ m n k ((buildAll O n k fs).flatMap (·.2.cells)) ((buildAll O n k fs).flatMap (·.2.shapes)) ds
      fun G => (ps.map (·.1)).zip ws = ((buildAll O n k fs).map fun s => (s.1, s.2.val)).map fun p => (p.1, G.lang p.2)
  | [], n, k, ps, ws, ds, _, size, _, hp => by
    cases ps with
    | cons => cases hp
    | nil => cases hp; exact .known fun _ _ => rfl
  | (s, f) :: fs, n, k, ps, ws, ds, hc, size, each, hp => by
    obtain ⟨hf, hs⟩ := Bool.and_eq_true_iff.1 hc
    cases ps with
    | nil => cases hp
    | cons p ps =>
      obtain ⟨t, d⟩ := p
      cases ws with
      | nil => cases size
      | cons w ws =>
        simp only [partsOf] at hp
        split at hp
        case isFalse => cases hp
        next e =>
        subst e
        split at hp
        case h_2 => cases hp
        next a b ha hb =>
        cases hp
        have first := build_stands hO f (n := n) (k := k) hf (each 0 s d w rfl rfl) ha
        have rest := buildAll_stands hO fs (n := n + (f.build O n k).cells.length) (k := k + (f.build O n k).shapes.length) hs (Nat.succ.inj size) (fun i t d w hp hw => each (i + 1) t d w hp hw) hb
        exact (first.append rest).imp fun G h => named_zip h.1 h.2
end

end

end Facts.Pieces
