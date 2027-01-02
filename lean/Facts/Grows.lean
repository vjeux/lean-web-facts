import EcmaEngine.DateSteps
import Facts.Store

/-!
# A store that only got more

What an algorithm makes for itself and leaves behind is garbage. `Adds σ τ` says that `τ` is `σ` after some new Lists and Records were made, in any model. `Grows σ τ`
says of the exact store that `τ` has all that `σ` has, unchanged and where it was, and maybe more after it (spec 020 FR1, spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.ShortcutCorrect

variable {M : Model}

/-- The store after new Lists and Records were made, any number of them, and some of these got other fields or elements. Nothing else happened, so whatever was there is as it was. -/
inductive Adds (σ : M.Store) : M.Store → Prop where
  /-- Nothing was made. -/
  | none : Adds σ σ
  /-- One more List. -/
  | more {τ τ' : M.Store} {vs : List (Value M)} {v : Value M} (h : Adds σ τ) (made : Prim.newList vs τ = .ok v τ') : Adds σ τ'
  /-- One more Record. -/
  | record {τ : M.Store} (h : Adds σ τ) (kind : Name) (fields : List (Name × Value M)) : Adds σ (M.alloc τ kind fields).2
  /-- A field of something that was made since. -/
  | field {τ : M.Store} (h : Adds σ τ) {r : Ref} (new : M.contents σ r = .none M.toSorts) (there : M.kind τ r ≠ none) (f : Name) (v : Value M) : Adds σ (M.setField τ r f v)
  /-- One more element of a List that was made since. -/
  | element {τ : M.Store} (h : Adds σ τ) {r : Ref} (new : M.contents σ r = .none M.toSorts) (there : M.kind τ r ≠ none) (v : Value M) : Adds σ (M.push τ r v)

theorem Adds.one {σ τ : M.Store} {vs : List (Value M)} {v : Value M} (made : Prim.newList vs σ = .ok v τ) : Adds σ τ := .more .none made

/-- Everything that was there is as it was. -/
theorem Adds.keeps {σ τ : M.Store} (h : Adds σ τ) : Keeps σ τ := by
  induction h with
  | none => exact .refl σ
  | @more τ _ vs _ _ made ih =>
    obtain ⟨_, _, made', makes⟩ := newList_makes τ vs
    cases made.symm.trans made'
    exact ih.trans (.list makes)
  | record _ kind fields ih => exact ih.trans (.alloc _ kind fields)
  | @field τ _ r new there f v ih => exact fun s hs => by rw [M.laws.setField_eq τ r f v there s, ite_eq_right (by rintro rfl; exact hs new)]; exact ih s hs
  | @element τ _ r new there v ih => exact fun s hs => by rw [M.laws.push_eq τ r v there s, ite_eq_right (by rintro rfl; exact hs new)]; exact ih s hs

/-- What nothing is at later was empty before. -/
theorem Adds.empty {σ τ : M.Store} (h : Adds σ τ) {r : Ref} (hr : M.contents τ r = .none M.toSorts) : M.contents σ r = .none M.toSorts :=
  Classical.byContradiction fun hn => hn ((h.keeps r hn).symm.trans hr)

theorem Adds.trans {σ τ υ : M.Store} (h : Adds σ τ) (h' : Adds τ υ) : Adds σ υ := by
  induction h' with
  | none => exact h
  | more _ made ih => exact .more ih made
  | record _ kind fields ih => exact .record ih kind fields
  | field _ new there f v ih => exact .field ih (h.empty new) there f v
  | element _ new there v ih => exact .element ih (h.empty new) there v

/-- An address where something was made since. -/
def New (σ : M.Store) (r : Ref) : Prop := ∃ (τ : M.Store) (kind : Name) (fields : List (Name × Value M)), Adds σ τ ∧ r = (M.alloc τ kind fields).1

theorem New.before {σ τ : M.Store} {r : Ref} (h : New τ r) (adds : Adds σ τ) : New σ r :=
  let ⟨υ, kind, fields, h, e⟩ := h
  ⟨υ, kind, fields, adds.trans h, e⟩

end Facts

namespace Facts.Exact

open Ecma Ecma.Machine EcmaEngine

structure Grows (σ τ : Store) : Prop where
  size : σ.size ≤ τ.size
  same : ∀ r : Nat, r < σ.size → τ.cell? r = σ.cell? r

theorem Grows.refl (σ : Store) : Grows σ σ := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Grows.trans {σ τ υ : Store} (h : Grows σ τ) (h' : Grows τ υ) : Grows σ υ :=
  ⟨Nat.le_trans h.size h'.size, fun r hr => (h'.same r (Nat.lt_of_lt_of_le hr h.size)).trans (h.same r hr)⟩

theorem Grows.add (σ : Store) (c : Cell) : Grows σ (σ.add c).2 := by
  refine ⟨Nat.le_succ _, fun r hr => ?_⟩
  rw [Store.cell?_add, ite_eq_right (Nat.ne_of_lt hr)]

/-- A change of what is new changes nothing of what was there. -/
theorem Grows.change {σ τ : Store} (h : Grows σ τ) (f : Cell → Cell) {r : Nat} (hr : σ.size ≤ r) : Grows σ (τ.change f r) := by
  refine ⟨h.size, fun s hs => ?_⟩
  rw [Store.cell?_change, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hs hr))]
  exact h.same s hs

/-- `τ` has all that `σ` has, and maybe more, but the List at `r` has the elements `vs` there. Nobody can tell how a store keeps them, so nothing is said of that. -/
structure GrowsWith (r : Ref) (vs : List (Val sorts)) (σ τ : Store) : Prop where
  size : σ.size ≤ τ.size
  same : ∀ s : Nat, s < σ.size → s ≠ r → τ.cell? s = σ.cell? s
  here : ∀ c, σ.cell? r = some c → ∃ row : Row (Val sorts), row.toList = vs ∧ τ.cell? r = some (c.withElems row)

/-- It grows from the store in which only that is changed. -/
theorem GrowsWith.grows {r : Ref} {vs : List (Val sorts)} {σ τ : Store} (h : GrowsWith r vs σ τ) {c : Cell} (hc : σ.cell? r = some c) :
    ∃ row : Row (Val sorts), row.toList = vs ∧ Grows (σ.change (fun c => c.withElems row) r) τ := by
  obtain ⟨row, hv, ht⟩ := h.here c hc
  refine ⟨row, hv, h.size, fun s hs => ?_⟩
  rw [Store.cell?_change]
  split
  · next e => subst e; rw [ht, hc]; rfl
  · next ne => exact h.same s hs ne

variable (p : Profile) (answers : Answers)

/-- A new List changes nothing that was there. -/
theorem newList_grows (σ : (withAnswers p answers).Store) (vs : List (Value (withAnswers p answers))) :
    ∃ r τ, Prim.newList vs σ = .ok (.list r) τ ∧ Grows σ τ :=
  ⟨_, _, rfl, (Grows.add σ _).change _ (Nat.le_refl _)⟩

/-- A change of what is at an address where there was nothing changes nothing that was there. -/
theorem Grows.elsewhere {σ τ : Store} (h : Grows σ τ) (f : Cell → Cell) {r : Ref} (empty : σ.cell? r = none) : Grows σ (τ.change f r) := by
  refine ⟨h.size, fun s hs => ?_⟩
  rw [Store.cell?_change]
  split
  · next e => subst e; rw [h.same _ hs, empty]; rfl
  · exact h.same s hs

variable {p answers} in
theorem empty_cell {σ : Store} {r : Ref} (new : (withAnswers p answers).contents σ r = .none _) : σ.cell? r = none := by
  have hk : (withAnswers p answers).kind σ r = none := congrArg Contents.kind new
  change (match σ.cell? r with | some c => some c.kind | none => none) = none at hk
  cases hc : σ.cell? r with
  | none => rfl
  | some c => rw [hc] at hk; cases hk

variable {p answers} in
/-- New Lists change nothing that was there. -/
theorem _root_.Facts.Adds.grows {σ τ : (withAnswers p answers).Store} (h : Adds σ τ) : Grows σ τ := by
  induction h with
  | none => exact .refl σ
  | @more τ _ vs _ _ made ih =>
    obtain ⟨_, _, made', grows⟩ := newList_grows p answers τ vs
    cases made.symm.trans made'
    exact ih.trans grows
  | record _ kind fields ih => exact ih.trans (.add _ _)
  | field _ new _ f v ih => exact ih.elsewhere _ (empty_cell new)
  | element _ new _ v ih => exact ih.elsewhere _ (empty_cell new)

variable {p answers} in
/-- What is new is behind all that was there. -/
theorem _root_.Facts.New.behind {σ : (withAnswers p answers).Store} {r : Ref} (h : New (M := withAnswers p answers) σ r) : Store.size σ ≤ r := by
  obtain ⟨τ, kind, fields, adds, rfl⟩ := h
  exact adds.grows.size

end Facts.Exact
