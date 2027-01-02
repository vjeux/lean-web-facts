import EcmaEngine.PropertyCorrect
import Facts.Store

/-!
# A store that only got more

What an algorithm makes for itself and leaves behind is garbage. `Adds σ τ` says that `τ` is `σ` after some new Lists and Records were made, in any model. `Grows σ τ`
says of the exact store that `τ` has all that `σ` has, unchanged and where it was, and maybe more after it (spec 020 FR1, spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.ShortcutCorrect

variable {M : Model}

/-- A change of something in the store. -/
inductive Write (M : Model) where
  /-- An object has this property, in the place of the one with this key or as its last one. -/
  | prop (o : Ref) (k : Key M.toSorts) (p : Property M.toSorts)
  /-- A List has one more element. -/
  | push (r : Ref) (v : Value M)
  /-- A List has these elements. -/
  | elems (r : Ref) (vs : List (Value M))
  /-- A List has the elements of another one and these behind them. -/
  | extend (r other : Ref) (vs : List (Value M))
  /-- One element of a List is another one. -/
  | elem (r : Ref) (i : Nat) (v : Value M)
  /-- The first element of a List goes. -/
  | shift (r : Ref)
  /-- A field or a slot has another value. -/
  | field (r : Ref) (f : Name) (v : Value M)
  /-- An object has no property with this key any more. -/
  | remove (o : Ref) (k : Key M.toSorts)

namespace Write

/-- What is changed. -/
def at_ : Write M → Ref
  | .prop o .. | .remove o _ => o
  | .push r _ | .elems r _ | .extend r .. | .elem r .. | .shift r | .field r .. => r

/-- The store after the change. -/
def to (σ : M.Store) : Write M → M.Store
  | .prop o k p => M.setProp σ o k p
  | .push r v => M.push σ r v
  | .elems r vs => M.setElems σ r vs
  | .extend r other vs => M.extend σ r other vs
  | .elem r i v => M.setElem σ r i v
  | .shift r => M.removeFirst σ r
  | .field r f v => M.setField σ r f v
  | .remove o k => M.removeProp σ o k

/-- What a cell has after a change of it in the store `σ`. -/
def after (σ : M.Store) (c : Contents M.toSorts) : Write M → Contents M.toSorts
  | .prop _ k p => { c with prop := fun k' => if M.keyIs k' k then some p else c.prop k', propKeys := if c.propKeys.any (M.keyIs k) then c.propKeys else c.propKeys ++ [k] }
  | .push _ v => { c with elems := c.elems ++ [v] }
  | .elems _ vs => { c with elems := vs }
  | .extend _ other vs => { c with elems := M.elems σ other ++ vs }
  | .elem _ i v => { c with elems := c.elems.set i v }
  | .shift _ => { c with elems := c.elems.tail }
  | .field _ f v => { c with fields := setIn f v c.fields }
  | .remove _ k => { c with prop := fun k' => if M.keyIs k' k then none else c.prop k', propKeys := c.propKeys.filter fun k' => !M.keyIs k' k }

/-- Nothing but that cell has changed. -/
theorem contents (w : Write M) {σ : M.Store} (there : M.kind σ w.at_ ≠ none) (r : Ref) : M.contents (w.to σ) r = if r = w.at_ then w.after σ (M.contents σ r) else M.contents σ r := by
  have same {r' : Ref} {c : Contents M.toSorts} {w : Write M} (hw : w.at_ = r') (hc : c = w.after σ (M.contents σ r')) :
      (if r = r' then c else M.contents σ r) = if r = w.at_ then w.after σ (M.contents σ r) else M.contents σ r := by
    rw [hw]
    by_cases e : r = r'
    · rw [ite_eq_left e, ite_eq_left e, hc, e]
    · rw [ite_eq_right e, ite_eq_right e]
  cases w with
  | prop o k p => exact (M.laws.setProp_eq σ o k p there r).trans (same rfl rfl)
  | push r' v => exact (M.laws.push_eq σ r' v there r).trans (same rfl rfl)
  | elems r' vs => exact (M.laws.setElems_eq σ r' vs there r).trans (same rfl rfl)
  | extend r' other vs => exact (M.laws.extend_eq σ r' other vs there r).trans (same rfl rfl)
  | elem r' i v => exact (M.laws.setElem_eq σ r' i v there r).trans (same rfl rfl)
  | shift r' => exact (M.laws.removeFirst_eq σ r' there r).trans (same rfl rfl)
  | field r' f v => exact (M.laws.setField_eq σ r' f v there r).trans (same rfl rfl)
  | remove o k => exact (M.laws.removeProp_eq σ o k there r).trans (same rfl rfl)

theorem kind (w : Write M) {σ : M.Store} (there : M.kind σ w.at_ ≠ none) (r : Ref) : M.kind (w.to σ) r = M.kind σ r := by
  show (M.contents _ r).kind = _
  rw [w.contents there]
  split
  · cases w <;> rfl
  · rfl

/-- Whether a change reads nothing but the cell that it changes. Only one that copies the elements of another List reads more. -/
def isOfOne : Write M → Bool
  | .extend .. => false
  | _ => true

/-- The same change of a store that has more. -/
theorem keeps (w : Write M) {σ τ : M.Store} (h : Keeps σ τ) (there : M.kind σ w.at_ ≠ none) (one : w.isOfOne = true) : Keeps (w.to σ) (w.to τ) := fun r hr => by
  have there' : M.kind τ w.at_ ≠ none := by rw [Properties.kept_kind h (there_of_kind there)]; exact there
  rw [w.contents there] at hr ⊢
  rw [w.contents there']
  split
  · next e =>
    subst e
    rw [h _ (there_of_kind there)]
    cases w with
    | extend r other vs => cases one
    | _ => rfl
  · next ne => rw [ite_eq_right ne] at hr; exact h r hr

end Write

/-- The store after new Lists, Records and objects were made, any number of them, and some of these were changed afterwards. Nothing else happened, so whatever was there is as it was. -/
inductive Adds (σ : M.Store) : M.Store → Prop where
  /-- Nothing was made. -/
  | none : Adds σ σ
  /-- One more List. -/
  | more {τ τ' : M.Store} {vs : List (Value M)} {v : Value M} (h : Adds σ τ) (made : Prim.newList vs τ = .ok v τ') : Adds σ τ'
  /-- One more Record. -/
  | record {τ : M.Store} (h : Adds σ τ) (kind : Name) (fields : List (Name × Value M)) : Adds σ (M.alloc τ kind fields).2
  /-- A change of something that was made since. -/
  | change {τ : M.Store} (h : Adds σ τ) (w : Write M) (new : M.contents σ w.at_ = .none M.toSorts) (there : M.kind τ w.at_ ≠ none) : Adds σ (w.to τ)

theorem Adds.field {σ τ : M.Store} (h : Adds σ τ) {r : Ref} (new : M.contents σ r = .none M.toSorts) (there : M.kind τ r ≠ Option.none) (f : Name) (v : Value M) : Adds σ (M.setField τ r f v) := .change h (.field r f v) new there

theorem Adds.element {σ τ : M.Store} (h : Adds σ τ) {r : Ref} (new : M.contents σ r = .none M.toSorts) (there : M.kind τ r ≠ Option.none) (v : Value M) : Adds σ (M.push τ r v) := .change h (.push r v) new there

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
  | change _ w new there ih => exact fun s hs => by rw [w.contents there s, ite_eq_right (by rintro rfl; exact hs new)]; exact ih s hs

/-- What nothing is at later was empty before. -/
theorem Adds.empty {σ τ : M.Store} (h : Adds σ τ) {r : Ref} (hr : M.contents τ r = .none M.toSorts) : M.contents σ r = .none M.toSorts :=
  Classical.byContradiction fun hn => hn ((h.keeps r hn).symm.trans hr)

theorem Adds.trans {σ τ υ : M.Store} (h : Adds σ τ) (h' : Adds τ υ) : Adds σ υ := by
  induction h' with
  | none => exact h
  | more _ made ih => exact .more ih made
  | record _ kind fields ih => exact .record ih kind fields
  | change _ w new there ih => exact .change ih w (h.empty new) there

/-- A List that begins with the elements of another one is new. -/
theorem extended_makes (σ : M.Store) (r : Ref) (vs : List (Value M)) : ∃ r' σ', Prim.extended r vs σ = .ok (.list r') σ' ∧ EcmaEngine.ListCorrect.MakesList σ σ' r' (M.elems σ r ++ vs) := by
  refine ⟨_, _, rfl, EcmaEngine.ListCorrect.makesList_of fun hk => ?_⟩
  have := M.laws.extend_eq _ _ r vs hk
  rw [EcmaEngine.ListCorrect.elems_alloc] at this
  exact this

/-- So nothing but that List has come. -/
theorem Adds.copied {σ τ τ' : M.Store} {r : Ref} {vs : List (Value M)} {v : Value M} (h : Adds σ τ) (made : Prim.extended r vs τ = .ok v τ') : Adds σ τ' := by
  cases made
  have new : M.contents τ (M.alloc τ n%"List" []).1 = .none M.toSorts := M.laws.alloc_new ..
  have at_ := M.laws.alloc_contents τ n%"List" [] (M.alloc τ n%"List" []).1
  rw [ite_eq_left rfl] at at_
  have there : M.kind (M.alloc τ n%"List" []).2 (M.alloc τ n%"List" []).1 ≠ Option.none := by rw [show M.kind _ _ = some n%"List" from congrArg Contents.kind at_]; exact nofun
  exact .change (.record h _ _) (.extend _ r vs) (h.empty new) there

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
  | change _ w new _ ih =>
    have new := empty_cell new
    cases w <;> exact ih.elsewhere _ new

variable {p answers} in
/-- What is new is behind all that was there. -/
theorem _root_.Facts.New.behind {σ : (withAnswers p answers).Store} {r : Ref} (h : New (M := withAnswers p answers) σ r) : Store.size σ ≤ r := by
  obtain ⟨τ, kind, fields, adds, rfl⟩ := h
  exact adds.grows.size

end Facts.Exact
