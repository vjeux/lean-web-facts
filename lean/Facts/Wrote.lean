import EcmaEngine.PropertyCorrect
import Facts.Grows

/-!
# What a built-in has changed

`Adds σ τ` is for an algorithm that changes nothing that was there. `Wrote ws σ τ` is for one that does: `ws` are its changes, each of something that was there, in the order in which they were made, and in between
it may make new Lists and Records. So a theorem about `Map.prototype.set` names one change, and everything else is as it was (spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.ShortcutCorrect

/-- A change of something in the store. -/
inductive Write (M : Model) where
  /-- An object has this property, in the place of the one with this key or as its last one. -/
  | prop (o : Ref) (k : Key M.toSorts) (p : Property M.toSorts)
  /-- A List has one more element. -/
  | push (r : Ref) (v : Value M)
  /-- A List has these elements. -/
  | elems (r : Ref) (vs : List (Value M))
  /-- A field or a slot has another value. -/
  | field (r : Ref) (f : Name) (v : Value M)

variable {M : Model}

namespace Write

/-- What is changed. -/
def at_ : Write M → Ref
  | .prop o .. => o
  | .push r _ | .elems r _ | .field r .. => r

/-- The store after the change. -/
def to (σ : M.Store) : Write M → M.Store
  | .prop o k p => M.setProp σ o k p
  | .push r v => M.push σ r v
  | .elems r vs => M.setElems σ r vs
  | .field r f v => M.setField σ r f v

/-- What a cell has after a change of it. -/
def after (c : Contents M.toSorts) : Write M → Contents M.toSorts
  | .prop _ k p => { c with prop := fun k' => if M.keyIs k' k then some p else c.prop k', propKeys := if c.propKeys.any (M.keyIs k) then c.propKeys else c.propKeys ++ [k] }
  | .push _ v => { c with elems := c.elems ++ [v] }
  | .elems _ vs => { c with elems := vs }
  | .field _ f v => { c with fields := setIn f v c.fields }

/-- Nothing but that cell has changed. -/
theorem contents (w : Write M) {σ : M.Store} (there : M.kind σ w.at_ ≠ none) (r : Ref) : M.contents (w.to σ) r = if r = w.at_ then w.after (M.contents σ r) else M.contents σ r := by
  have same {r' : Ref} {c : Contents M.toSorts} {w : Write M} (hw : w.at_ = r') (hc : c = w.after (M.contents σ r')) :
      (if r = r' then c else M.contents σ r) = if r = w.at_ then w.after (M.contents σ r) else M.contents σ r := by
    rw [hw]
    by_cases e : r = r'
    · rw [ite_eq_left e, ite_eq_left e, hc, e]
    · rw [ite_eq_right e, ite_eq_right e]
  cases w with
  | prop o k p => exact (M.laws.setProp_eq σ o k p there r).trans (same rfl rfl)
  | push r' v => exact (M.laws.push_eq σ r' v there r).trans (same rfl rfl)
  | elems r' vs => exact (M.laws.setElems_eq σ r' vs there r).trans (same rfl rfl)
  | field r' f v => exact (M.laws.setField_eq σ r' f v there r).trans (same rfl rfl)

theorem kind (w : Write M) {σ : M.Store} (there : M.kind σ w.at_ ≠ none) (r : Ref) : M.kind (w.to σ) r = M.kind σ r := by
  show (M.contents _ r).kind = _
  rw [w.contents there]
  split
  · cases w <;> rfl
  · rfl

/-- The same change of a store that has more. -/
theorem keeps (w : Write M) {σ τ : M.Store} (h : Keeps σ τ) (there : M.kind σ w.at_ ≠ none) : Keeps (w.to σ) (w.to τ) := fun r hr => by
  have there' : M.kind τ w.at_ ≠ none := by rw [Properties.kept_kind h (there_of_kind there)]; exact there
  rw [w.contents there] at hr ⊢
  rw [w.contents there']
  split
  · next e => subst e; rw [h _ (there_of_kind there)]
  · next ne => rw [ite_eq_right ne] at hr; exact h r hr

end Write

/-- From `σ` to `τ` these changes were made, in this order, and new Lists and Records. -/
inductive Wrote : List (Write M) → M.Store → M.Store → Prop where
  | nothing {σ τ : M.Store} (h : Adds σ τ) : Wrote [] σ τ
  | more {σ σ' τ : M.Store} {ws : List (Write M)} {w : Write M} (h : Adds σ σ') (rest : Wrote ws (w.to σ') τ) : Wrote (w :: ws) σ τ

theorem Wrote.after_adds {σ σ' τ : M.Store} {ws : List (Write M)} (h : Adds σ σ') (h' : Wrote ws σ' τ) : Wrote ws σ τ := by
  cases h' with
  | nothing h' => exact .nothing (h.trans h')
  | more h' rest => exact .more (h.trans h') rest

theorem Wrote.trans {σ σ' τ : M.Store} {ws ws' : List (Write M)} (h : Wrote ws σ σ') (h' : Wrote ws' σ' τ) : Wrote (ws ++ ws') σ τ := by
  induction h with
  | nothing h => exact h'.after_adds h
  | more h _ ih => exact .more h (ih h')

theorem Wrote.adds {σ σ' τ : M.Store} {ws : List (Write M)} (h : Wrote ws σ σ') (h' : Adds σ' τ) : Wrote ws σ τ := by
  have := h.trans (.nothing h'); rwa [List.append_nil] at this

/-- One change. -/
theorem Wrote.one {σ τ : M.Store} (h : Adds σ τ) (w : Write M) : Wrote [w] σ (w.to τ) := .more h (.nothing .none)

/-- What was there is as the changes say. -/
theorem Wrote.keeps {σ τ : M.Store} {ws : List (Write M)} (h : Wrote ws σ τ) (there : ∀ w ∈ ws, M.kind σ w.at_ ≠ none) : Keeps (ws.foldl Write.to σ) τ := by
  induction h with
  | nothing h => exact h.keeps
  | @more σ σ' τ ws w h rest ih =>
    have hw := there w (.head _)
    have step : Keeps (w.to σ) (w.to σ') := w.keeps h.keeps hw
    have rest_ (v) (hv : v ∈ ws) : M.kind σ v.at_ ≠ none := there v (.tail _ hv)
    have next := ih fun v hv => by rw [w.kind (by rw [Properties.kept_kind h.keeps (there_of_kind hw)]; exact hw), Properties.kept_kind h.keeps (there_of_kind (rest_ v hv))]; exact rest_ v hv
    refine .trans ?_ next
    -- the other changes are the same in both
    have all : ∀ (ws : List (Write M)) {a b : M.Store}, Keeps a b → (∀ v ∈ ws, M.kind a v.at_ ≠ none) → Keeps (ws.foldl Write.to a) (ws.foldl Write.to b) := by
      intro ws
      induction ws with
      | nil => exact fun h _ => h
      | cons v ws ih => exact fun h t => ih (v.keeps h (t v (.head _))) fun u hu => by rw [v.kind (t v (.head _))]; exact t u (.tail _ hu)
    exact all ws step fun v hv => by rw [w.kind hw]; exact rest_ v hv

/-- After one change, what was there is as that change says: the cell that it is about, and every other one as it was. -/
theorem Wrote.contents {σ τ : M.Store} {w : Write M} (h : Wrote [w] σ τ) (there : M.kind σ w.at_ ≠ none) {r : Ref} (hr : There σ r) :
    M.contents τ r = if r = w.at_ then w.after (M.contents σ r) else M.contents σ r := by
  have at_ := w.contents there r
  refine (h.keeps (by intro v hv; cases List.mem_singleton.1 hv; exact there) r ?_).trans at_
  show M.contents (w.to σ) r ≠ _
  intro e
  have kind := (w.kind there r).symm.trans (congrArg Contents.kind e)
  refine hr (M.laws.contents_none σ r kind)

/-- The fields after one change of a field. -/
theorem Wrote.field_put {σ τ : M.Store} {s : Ref} {f : Name} {v : Value M} (h : Wrote [.field s f v] σ τ) (there : M.kind σ s ≠ none) {r : Ref} (hr : There σ r) (g : Name) :
    M.field τ r g = if r = s ∧ g = f then v else M.field σ r g := by
  have at_ := h.contents there hr
  by_cases e : r = s
  · subst e
    rw [M.laws.fields_eq, show M.fields τ r = setIn f v (M.fields σ r) from (congrArg Contents.fields at_).trans (congrArg Contents.fields (ite_eq_left rfl)), find?_setIn, M.laws.fields_eq]
    by_cases e : g = f
    · rw [ite_eq_left e, ite_eq_left ⟨rfl, e⟩]
    · rw [ite_eq_right e, ite_eq_right fun h => e h.2]
  · rw [ite_eq_right fun h => e h.1, M.laws.fields_eq, M.laws.fields_eq]
    exact congrArg (fun c => (find? g (Contents.fields c)).getD .absent) (at_.trans (ite_eq_right e))

end Facts
