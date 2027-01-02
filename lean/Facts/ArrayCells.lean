import Facts.ArrayReading
import Facts.ArrayWriting
import Facts.JsonStore

/-!
# An Array of any length, by its cell

What `Facts.ArrayReading` says of an Array in any model is said here of the exact store, for an Array that is given by its cell: `elements ws` are its properties, and `ws` can be any list, as
long as an Array can be (§10.4.2). So whoever has the cell has `xs.length`, `xs[i]` and what the Array inherits (spec 031 FR10).
-/

namespace Facts.Elements

open Ecma Ecma.Machine EcmaEngine EcmaEngine.Pairs EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties Facts.Exact Facts.Json Facts.Setting Facts.Looking Facts.Referring
open EcmaEngine.ShortcutCorrect.Keys (HasKeys)

variable {p : Profile} {answers : Answers}

/-- The model of an engine. -/
local notation "Js" => withAnswers p answers

/-! ## What the cell says -/

/-- The text of an index is that index (§6.1.7). -/
theorem index_of_name {i : Nat} (h : i < mostLength) : Prim.arrayIndex? (M := Js) (Json.indexText i) = some i := index_of_text (M := Js) (by unfold mostLength at h; omega)

/-- The value that the property with this index has among the elements, when they are counted from `i` on. -/
theorem lookup_indexed {s : Text} {k : Nat} (hs : Prim.arrayIndex? (M := Js) s = some k) : ∀ (ws : List Lang) (i : Nat), i + ws.length ≤ mostLength → i ≤ k →
    lookup Hashed.same (Key.str s : Key sorts) (indexed i ws) = ws[k - i]?.map plain
  | [], i, _, _ => rfl
  | w :: ws, i, size, le => by
    rw [List.length_cons] at size
    have at_ := index_of_name (p := p) (answers := answers) (i := i) (by omega)
    unfold indexed lookup
    by_cases e : i = k
    · subst e
      rw [show s = Json.indexText i from index_inj hs at_, show Hashed.same (Key.str (Json.indexText i) : Key sorts) (.str (Json.indexText i)) = true from (Hashed.same_iff _ _).2 rfl, Nat.sub_self]; rfl
    · have ne : Hashed.same (Key.str s : Key sorts) (.str (Json.indexText i)) = false := Bool.eq_false_iff.2 fun h => by
        have same : s = Json.indexText i := Key.str.inj ((Hashed.same_iff _ _).1 h)
        rw [same, at_] at hs; exact e (Option.some.inj hs)
      rw [ne]
      simp only
      rw [lookup_indexed hs ws (i + 1) (by omega) (by omega), show k - i = (k - (i + 1)) + 1 by omega]; rfl

/-- No element has a name that is no index. -/
theorem lookup_other {k : Key sorts} (hk : ∀ s, k = .str s → Prim.arrayIndex? (M := Js) s = none) : ∀ (ws : List Lang) (i : Nat), i + ws.length ≤ mostLength →
    lookup Hashed.same k (indexed i ws) = none
  | [], _, _ => rfl
  | w :: ws, i, size => by
    rw [List.length_cons] at size
    have at_ := index_of_name (p := p) (answers := answers) (i := i) (by omega)
    have ne : Hashed.same k (.str (Json.indexText i)) = false := Bool.eq_false_iff.2 fun h => by
      have e := hk _ ((Hashed.same_iff _ _).1 h)
      rw [at_] at e; cases e
    unfold indexed lookup
    rw [ne]
    exact lookup_other hk ws (i + 1) (by omega)

/-- The Array at `o` has the elements `ws`, and its prototype is at `proto`. It is as an Array literal makes it: it has no other properties, and it can get more. -/
structure IsArrayAt (σ : Store) (o proto : Ref) (ws : List Lang) : Prop where
  cell : ∃ c l, σ.cell? o = some c ∧ Only c n%"Object" (arrayFields proto l) (elements ws)
  few : ws.length ≤ mostLength

section
variable {σ : (withAnswers p answers).Store} {o proto : Ref} {ws : List Lang}

theorem IsArrayAt.field (h : IsArrayAt σ o proto ws) : ∃ l, ∀ f, (Js).field σ o f = (find? f (arrayFields proto l)).getD .absent := by
  obtain ⟨c, l, hc, only⟩ := h.cell
  refine ⟨l, fun f => ?_⟩
  rw [(Js).laws.fields_eq]
  show (find? f (Store.fields σ o)).getD .absent = _
  unfold Store.fields
  rw [show Store.cell? σ o = some c from hc]
  exact congrArg (fun fs => (find? f fs).getD .absent) only.fields

theorem IsArrayAt.prop (h : IsArrayAt σ o proto ws) (k : Key sorts) : (Js).prop σ o k = lookup Hashed.same k (elements ws) := by
  obtain ⟨c, l, hc, only⟩ := h.cell
  show (Store.props σ o).get? k = _
  unfold Store.props
  rw [show Store.cell? σ o = some c from hc]
  rw [Pairs.get?_eq, show c.props.toList = _ from only.props]

theorem IsArrayAt.kind (h : IsArrayAt σ o proto ws) : (Js).kind σ o = some n%"Object" := by
  obtain ⟨c, l, hc, only⟩ := h.cell
  show Store.kind σ o = _
  unfold Store.kind
  rw [show Store.cell? σ o = some c from hc]
  exact congrArg some only.kind

/-- *"length"*, as the cell writes it. -/
theorem length_name : (lengthKey (M := Js) : Key sorts) = .str lengthText := rfl

theorem lookup_length (ws : List Lang) : lookup Hashed.same (Key.str lengthText : Key sorts) (elements ws) = some (lengthOf ws.length) := by
  unfold elements lookup
  rw [show Hashed.same (Key.str lengthText : Key sorts) (.str lengthText) = true from (Hashed.same_iff _ _).2 rfl]

/-- A name that isn't *"length"* is looked for among the elements. -/
theorem lookup_elements {k : Key sorts} (ne : k ≠ .str lengthText) (ws : List Lang) : lookup Hashed.same k (elements ws) = lookup Hashed.same k (indexed 0 ws) := by
  unfold elements
  conv => lhs; unfold lookup
  rw [show Hashed.same k (.str lengthText) = false from Bool.eq_false_iff.2 fun h => ne ((Hashed.same_iff _ _).1 h)]

/-- An index isn't *"length"*. -/
theorem index_ne {s : Text} {i : Nat} (hs : Prim.arrayIndex? (M := Js) s = some i) : (Key.str s : Key sorts) ≠ .str lengthText := fun e => by
  have same : (Js).keyIs (.str s) (lengthKey (M := Js)) = true := (congrArg (fun k => (Js).keyIs k (lengthKey (M := Js))) (show (.str s : Key (Js).toSorts) = lengthKey (M := Js) from e)).trans (keyIs_self (M := Js) _)
  rw [length_apart (M := Js) hs] at same; cases same

theorem IsArrayAt.length (h : IsArrayAt σ o proto ws) : (Js).prop σ o (lengthKey (M := Js)) = some (lengthOf ws.length) := (h.prop _).trans (lookup_length ws)

theorem IsArrayAt.element (h : IsArrayAt σ o proto ws) {s : Text} {i : Nat} (hs : Prim.arrayIndex? (M := Js) s = some i) : (Js).prop σ o (.str s) = ws[i]?.map plain :=
  (h.prop _).trans ((lookup_elements (index_ne hs) ws).trans ((lookup_indexed hs ws 0 (by rw [Nat.zero_add]; exact h.few) (Nat.zero_le _)).trans (by rw [Nat.sub_zero])))

/-- Any other name is none that the Array has itself. -/
theorem IsArrayAt.other (h : IsArrayAt σ o proto ws) {k : Key sorts} (ne : k ≠ .str lengthText) (hk : ∀ s, k = .str s → Prim.arrayIndex? (M := Js) s = none) : (Js).prop σ o k = none :=
  (h.prop _).trans ((lookup_elements ne ws).trans (lookup_other hk ws 0 (by rw [Nat.zero_add]; exact h.few)))

theorem IsArrayAt.small (h : IsArrayAt σ o proto ws) : ws.length ≤ 2 ^ 53 := by have := h.few; unfold mostLength at this; omega

/-- The cell says just what an Array with these elements has. -/
theorem IsArrayAt.has (h : IsArrayAt σ o proto ws) : Has (M := Js) σ o ws where
  array := by obtain ⟨l, field⟩ := h.field; exact field _
  length := ⟨(Js).numOf (.int ws.length), EcmaEngine.ShortcutCorrect.Dates.view_int (M := Js) (n := ws.length) (by have := h.small; omega), rfl, h.length⟩
  element _ _ hs := h.element hs

/-- Its other internal methods are the ordinary ones. -/
theorem IsArrayAt.ordinary (h : IsArrayAt σ o proto ws) {m : Name} (hm : ∀ l, find? m (arrayFields proto l) = none) : hasOrdinary (M := Js) σ o m = true := by
  obtain ⟨l, field⟩ := h.field
  unfold hasOrdinary
  rw [field m, hm l]; rfl

theorem IsArrayAt.above (h : IsArrayAt σ o proto ws) : (Js).field σ o n%"Prototype" = .obj proto := by
  obtain ⟨l, field⟩ := h.field
  exact field _

theorem IsArrayAt.plain (h : IsArrayAt σ o proto ws) : Properties.IsPlain (M := Js) σ o true := by
  obtain ⟨l, field⟩ := h.field
  exact ⟨by rw [h.kind]; exact nofun, h.ordinary fun _ => rfl, h.ordinary fun _ => rfl, field _⟩

/-- It has what an algorithm that writes to it asks for. -/
theorem IsArrayAt.array (h : IsArrayAt σ o proto ws) : IsArray (M := Js) σ o ws.length true where
  toIsPlain := h.plain
  array := h.has.array
  length := h.length.trans (congrArg (fun x : (Js).Number => some (Property.data (S := (Js).toSorts) (.num x) true false false)) (EscapeRound.num_eq Js ws.length).symm)
  few := by have := h.few; unfold mostLength at this; exact this

end

/-! ## What is read -/

section
variable {σ : (withAnswers p answers).Store} {o proto : Ref} {ws : List Lang}

theorem IsArrayAt.finds_element (h : IsArrayAt σ o proto ws) {i : Nat} {v : Lang} (hv : ws[i]? = some v) (fuel : Nat) : found (M := Js) σ (.str (Json.indexText i)) (fuel + 1) (.obj o) = some v := by
  have lt : i < ws.length := (List.getElem?_eq_some_iff.1 hv).1
  exact found_own (M := Js) (w := true) (e := true) (c := true) (h.ordinary fun _ => rfl) (h.ordinary fun _ => rfl)
    ((h.element (index_of_name (Nat.lt_of_lt_of_le lt h.few))).trans (congrArg (Option.map Json.plain) hv)) fuel

theorem IsArrayAt.finds_length (h : IsArrayAt σ o proto ws) (fuel : Nat) : found (M := Js) σ (lengthKey (M := Js)) (fuel + 1) (.obj o) = some ⟨.num ((Js).numOf (.int ws.length)), rfl⟩ :=
  found_own (M := Js) (h.ordinary fun _ => rfl) (h.ordinary fun _ => rfl) h.length fuel

/-- Whether a text is the name of no property that an Array has itself: it's not *"length"*, and doesn't begin with a digit. -/
def isInherited (s : Text) : Bool := !decide (s = lengthText) && !ofElements s

theorem isInherited_ne {s : Text} (h : isInherited s = true) : (Key.str s : Key sorts) ≠ .str lengthText := fun e => by
  have ne := (Bool.and_eq_true_iff.1 h).1
  rw [Key.str.inj e, decide_eq_true rfl] at ne; cases ne

theorem isInherited_none {s : Text} (h : isInherited s = true) (t : Text) (e : (Key.str s : Key sorts) = .str t) : Prim.arrayIndex? (M := Js) t = none := by
  cases Key.str.inj e
  have no := (Bool.and_eq_true_iff.1 h).2
  cases hi : Prim.arrayIndex? (M := Js) s with
  | none => rfl
  | some i =>
    obtain ⟨u, us, hu, lo, hi'⟩ := index_begins (M := Js) hi
    unfold ofElements at no
    rw [show s.units = u :: us from hu, Bool.not_eq_true', Bool.and_eq_false_iff] at no
    rcases no with no | no <;> rw [← Bool.not_eq_true, Nat.ble_eq] at no <;> omega

/-- Any other name is looked for in the prototype. -/
theorem IsArrayAt.finds_above (h : IsArrayAt σ o proto ws) {k : Key sorts} (ne : k ≠ .str lengthText) (hk : ∀ s, k = .str s → Prim.arrayIndex? (M := Js) s = none) (fuel : Nat) :
    found (M := Js) σ k (fuel + 1) (.obj o) = found (M := Js) σ k fuel (.obj proto) :=
  found_above (M := Js) (h.ordinary fun _ => rfl) (h.ordinary fun _ => rfl) (h.ordinary fun _ => rfl) (h.other ne hk) h.above fuel

/-- The text of 𝔽(*i*) is the name that the element with the number *i* has. -/
theorem name_of_index {i : Nat} (h : i < mostLength) : textOf (M := Js) ((Js).numOf (.int i)) = Json.indexText i := by
  unfold textOf; rw [numberUnits_nat (by unfold mostLength at h; omega)]; rfl

end

/-! ## GetValue -/

section
variable {P : Machine.Program} {H : HostOps (withAnswers p answers)} {cx : List Ref} {ag : Ref} {σ : (withAnswers p answers).Store} {ref o proto : Ref} {ws : List Lang}
variable (has : HasReferring P)
include has

/-- spec 031 FR10 (§6.2.5.5): **`xs[i]` is the element with the number `i`, for every list of elements and every `i` below its length.** The name in the Reference Record is its text
afterwards, and else only new Lists and Records are left behind. -/
theorem element_value {i : Nat} (keys : HasKeys P) (room : 100 ≤ p.limits.stringLength) (refers : RefersTo (M := Js) σ ref o ((Js).numOf (.int i))) (h : IsArrayAt σ o proto ws) {v : Lang} (hv : ws[i]? = some v) :
    EndsIn P H cx ag σ n%"GetValue" [.record ref] fun w τ => w = .normal v.val ∧ Wrote (M := Js) [.field ref n%"ReferencedName" (.str (Json.indexText i))] σ τ := by
  have lt : i < mostLength := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hv).1 h.few
  have name := name_of_index (p := p) (answers := answers) lt
  have given := get_value_at (M := Js) (H := H) (cx := cx) (ag := ag) has keys room refers (v := v) (fuel := 1)
    (by rw [name]; exact h.finds_element hv 0)
  rw [name] at given; exact given

/-- spec 031 FR10: **`xs.length` is the number of elements, for every list.** Only new Records are left behind. -/
theorem length_value (refers : Refers (M := Js) σ ref o (lengthKey (M := Js))) (h : IsArrayAt σ o proto ws) :
    EndsIn P H cx ag σ n%"GetValue" [.record ref] fun w τ => w = .normal (.num ((Js).numOf (.int ws.length))) ∧ Adds (M := Js) σ τ :=
  get_value (M := Js) has refers (h.finds_length 0)

/-- spec 031 FR10: **any other name, such as `xs.push`, is what the prototype has**, for every list of elements. Only new Records are left behind. -/
theorem above_value {s : Text} (refers : Refers (M := Js) σ ref o (.str s)) (h : IsArrayAt σ o proto ws) (hs : isInherited s = true) {fuel : Nat} {v : Lang}
    (found_ : found (M := Js) σ (.str s) fuel (.obj proto) = some v) :
    EndsIn P H cx ag σ n%"GetValue" [.record ref] fun w τ => w = .normal v.val ∧ Adds (M := Js) σ τ :=
  get_value (M := Js) has refers ((h.finds_above (isInherited_ne hs) (isInherited_none hs) fuel).trans found_)

end

end Facts.Elements
