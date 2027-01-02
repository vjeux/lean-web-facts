import EcmaEngine.PropertyCorrect
import Facts.Grows

/-!
# What a built-in has changed

`Adds σ τ` is for an algorithm that changes nothing that was there. `Wrote ws σ τ` is for one that does: `ws` are its changes, each of something that was there, in the order in which they were made, and in between
it may make new Lists and Records. So a theorem about `Map.prototype.set` names one change, and everything else is as it was (spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.ShortcutCorrect

variable {M : Model}

/-- From `σ` to `τ` these changes were made, in this order, and in between new Lists and Records. What is new, that is, what wasn't there in `σ`, can be changed at any time, and that is none of the changes. -/
inductive Wrote : List (Write M) → M.Store → M.Store → Prop where
  | none {σ : M.Store} : Wrote [] σ σ
  /-- One more List. -/
  | list {ws : List (Write M)} {σ τ τ' : M.Store} {vs : List (Value M)} {v : Value M} (h : Wrote ws σ τ) (made : Prim.newList vs τ = .ok v τ') : Wrote ws σ τ'
  /-- One more Record. -/
  | record {ws : List (Write M)} {σ τ : M.Store} (h : Wrote ws σ τ) (kind : Name) (fields : List (Name × Value M)) : Wrote ws σ (M.alloc τ kind fields).2
  /-- A change of something that was made since. -/
  | fresh {ws : List (Write M)} {σ τ : M.Store} (h : Wrote ws σ τ) (w : Write M) (new : M.contents σ w.at_ = .none M.toSorts) (there : M.kind τ w.at_ ≠ Option.none) : Wrote ws σ (w.to τ)
  /-- One of the changes. -/
  | change {ws : List (Write M)} {σ τ : M.Store} (h : Wrote ws σ τ) (w : Write M) (there : M.kind τ w.at_ ≠ Option.none) : Wrote (ws ++ [w]) σ (w.to τ)

variable {σ σ' τ : M.Store} {ws ws' : List (Write M)} {w : Write M}

/-- Nothing goes away by a change. -/
theorem Write.there (w : Write M) (there : M.kind σ w.at_ ≠ none) {r : Ref} (hr : There σ r) : There (w.to σ) r := by
  by_cases e : r = w.at_
  · subst e; exact there_of_kind (by rw [w.kind there]; exact there)
  · intro h; rw [w.contents there, ite_eq_right e] at h; exact hr h

/-- Nothing goes away. -/
theorem Wrote.there (h : Wrote ws σ τ) {r : Ref} (hr : There σ r) : There τ r := by
  induction h with
  | none => exact hr
  | @list _ _ τ _ vs _ _ made ih =>
    obtain ⟨_, _, made', makes⟩ := newList_makes τ vs
    cases made.symm.trans made'
    exact (Keeps.list makes).there (ih hr)
  | record _ kind fields ih => exact (Keeps.alloc _ kind fields).there (ih hr)
  | fresh _ w _ there ih => exact w.there there (ih hr)
  | change _ w there ih => exact w.there there (ih hr)

theorem Wrote.empty (h : Wrote ws σ τ) {r : Ref} (hr : M.contents τ r = .none M.toSorts) : M.contents σ r = .none M.toSorts := Classical.byContradiction fun hn => h.there hn hr

theorem Wrote.trans (h : Wrote ws σ σ') (h' : Wrote ws' σ' τ) : Wrote (ws ++ ws') σ τ := by
  induction h' with
  | none => rw [List.append_nil]; exact h
  | list _ made ih => exact .list (ih h) made
  | record _ kind fields ih => exact .record (ih h) kind fields
  | fresh _ w new there ih => exact .fresh (ih h) w (h.empty new) there
  | change _ w there ih => rw [← List.append_assoc]; exact .change (ih h) w there

/-- No change of what was there. -/
theorem Wrote.nothing (h : Adds σ τ) : Wrote [] σ τ := by
  induction h with
  | none => exact .none
  | more _ made ih => exact .list ih made
  | record _ kind fields ih => exact .record ih kind fields
  | change _ w new there ih => exact .fresh ih w new there

theorem Wrote.toAdds (h : Wrote [] σ τ) : Adds σ τ := by
  generalize e : ([] : List (Write M)) = ws at h
  induction h with
  | none => exact .none
  | list _ made ih => exact .more (ih e) made
  | record _ kind fields ih => exact .record (ih e) kind fields
  | fresh _ w new there ih => exact .change (ih e) w new there
  | @change ws _ _ _ _ _ _ => cases ws <;> cases e

theorem Wrote.after_adds (h : Adds σ σ') (h' : Wrote ws σ' τ) : Wrote ws σ τ := (Wrote.nothing h).trans h'

theorem Wrote.adds (h : Wrote ws σ σ') (h' : Adds σ' τ) : Wrote ws σ τ := by
  have := h.trans (.nothing h'); rwa [List.append_nil] at this

/-- Changes of what was made since are none of what was there before. -/
theorem Adds.wrote (h : Adds σ σ') (h' : Wrote ws σ' τ) (new : ∀ w ∈ ws, M.contents σ w.at_ = .none M.toSorts) : Adds σ τ := by
  induction h' with
  | none => exact h
  | list _ made ih => exact .more (ih h new) made
  | record _ kind fields ih => exact .record (ih h new) kind fields
  | fresh _ w new' there ih => exact .change (ih h new) w (h.empty new') there
  | change _ w there ih => exact .change (ih h fun v hv => new v (List.mem_append_left _ hv)) w (new w (List.mem_append_right _ (.head _))) there

/-- One change of something that was there. -/
theorem Wrote.one (h : Adds σ τ) (w : Write M) (there : M.kind σ w.at_ ≠ Option.none) : Wrote [w] σ (w.to τ) :=
  .change (.nothing h) w (by rw [Properties.kept_kind h.keeps (there_of_kind there)]; exact there)

/-- One change, and others after it. -/
theorem Wrote.more (h : Adds σ σ') (rest : Wrote ws (w.to σ') τ) (there : M.kind σ w.at_ ≠ Option.none) : Wrote (w :: ws) σ τ := (Wrote.one h w there).trans rest

/-- The changes alone leave the kinds of things, and what none of them is about. -/
theorem foldl_kind : ∀ (ws : List (Write M)) {σ : M.Store}, (∀ w ∈ ws, M.kind σ w.at_ ≠ none) → ∀ r, M.kind (ws.foldl Write.to σ) r = M.kind σ r
  | [], _, _, _ => rfl
  | w :: ws, σ, h, r => (foldl_kind ws (fun v hv => by rw [w.kind (h w (.head _))]; exact h v (.tail _ hv)) r).trans (w.kind (h w (.head _)) r)

theorem foldl_apart : ∀ (ws : List (Write M)) {σ : M.Store}, (∀ w ∈ ws, M.kind σ w.at_ ≠ none) → ∀ r, (∀ w ∈ ws, r ≠ w.at_) → M.contents (ws.foldl Write.to σ) r = M.contents σ r
  | [], _, _, _, _ => rfl
  | w :: ws, σ, h, r, ne => (foldl_apart ws (fun v hv => by rw [w.kind (h w (.head _))]; exact h v (.tail _ hv)) r fun v hv => ne v (.tail _ hv)).trans
      ((w.contents (h w (.head _)) r).trans (ite_eq_right (ne w (.head _))))

/-- What was there is as the changes say. -/
theorem Wrote.keeps (h : Wrote ws σ τ) (there : ∀ w ∈ ws, M.kind σ w.at_ ≠ Option.none) (one : ∀ w ∈ ws, w.isOfOne = true) : Keeps (ws.foldl Write.to σ) τ := by
  induction h with
  | none => exact .refl _
  | @list _ _ τ _ vs _ _ made ih =>
    obtain ⟨_, _, made', makes⟩ := newList_makes τ vs
    cases made.symm.trans made'
    exact (ih there one).trans (.list makes)
  | record _ kind fields ih => exact (ih there one).trans (.alloc _ kind fields)
  | @fresh ws σ τ _ w new there' ih =>
    intro s hs
    have ne : s ≠ w.at_ := by
      rintro rfl
      exact hs ((foldl_apart ws there _ fun v hv e => there v hv (by rw [← e]; exact congrArg Contents.kind new)).trans new)
    exact ((w.contents there' s).trans (ite_eq_right ne)).trans (ih there one s hs)
  | @change ws σ τ _ w there' ih =>
    have all (v) (hv : v ∈ ws) := there v (List.mem_append_left _ hv)
    have last : w ∈ ws ++ [w] := List.mem_append_right _ (.head _)
    rw [List.foldl_append]
    exact w.keeps (ih all fun v hv => one v (List.mem_append_left _ hv)) (by rw [foldl_kind ws all]; exact there w last) (one w last)

/-- After one change, what was there is as that change says: the cell that it is about, and every other one as it was. -/
theorem Wrote.contents (h : Wrote [w] σ τ) (there : M.kind σ w.at_ ≠ Option.none) {r : Ref} (hr : There σ r) (one : w.isOfOne = true := by rfl) :
    M.contents τ r = if r = w.at_ then w.after σ (M.contents σ r) else M.contents σ r := by
  have at_ := w.contents there r
  refine (h.keeps (by intro v hv; cases List.mem_singleton.1 hv; exact there) (by intro v hv; cases List.mem_singleton.1 hv; exact one) r ?_).trans at_
  show M.contents (w.to σ) r ≠ _
  intro e
  have kind := (w.kind there r).symm.trans (congrArg Contents.kind e)
  refine hr (M.laws.contents_none σ r kind)

/-- The fields after one change of a field. -/
theorem Wrote.field_put {s : Ref} {f : Name} {v : Value M} (h : Wrote [.field s f v] σ τ) (there : M.kind σ s ≠ Option.none) {r : Ref} (hr : There σ r) (g : Name) :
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

namespace Facts.Exact

open Ecma Ecma.Machine EcmaEngine

variable {p : Profile} {answers : Answers}

/-- A change of a cell, in the store of an engine, when it reads nothing but this cell. -/
theorem write_change (w : Write (withAnswers p answers)) (one : w.isOfOne = true) : ∃ f : Cell → Cell, ∀ σ : (withAnswers p answers).Store, w.to σ = Store.change f σ w.at_ := by
  cases w with
  | extend r other vs => cases one
  | _ => exact ⟨_, fun _ => rfl⟩

/-- The same change of a store that has more. -/
theorem Grows.both {σ τ : Store} (h : Grows σ τ) (f : Cell → Cell) (r : Ref) : Grows (σ.change f r) (τ.change f r) := by
  refine ⟨h.size, fun s hs => ?_⟩
  rw [Store.cell?_change, Store.cell?_change, h.same s hs]

/-- Where nothing was, and is, after some changes of what was there. -/
theorem empty_after {r : Ref} : ∀ (ws : List (Write (withAnswers p answers))) {σ : (withAnswers p answers).Store}, (∀ w ∈ ws, w.isOfOne = true) → Store.cell? σ r = none → Store.cell? (ws.foldl (Write.to (M := withAnswers p answers)) σ) r = none
  | [], _, _, h => h
  | w :: ws, σ, one, h => by
    obtain ⟨f, hf⟩ := write_change w (one w (.head _))
    refine empty_after ws (σ := w.to σ) (fun v hv => one v (.tail _ hv)) ?_
    rw [hf]
    refine (Store.cell?_change f σ w.at_ r).trans ?_
    split
    · rw [h]; rfl
    · exact h

/-- In the store of an engine the cells after these changes, and after everything else that came, are those after the changes alone, and new ones behind them. -/
theorem _root_.Facts.Wrote.grows {ws : List (Write (withAnswers p answers))} {σ τ : (withAnswers p answers).Store} (h : Wrote ws σ τ) (one : ∀ w ∈ ws, w.isOfOne = true) : Grows (ws.foldl (Write.to (M := withAnswers p answers)) σ) τ := by
  induction h with
  | none => exact .refl _
  | @list _ _ τ _ vs _ _ made ih =>
    obtain ⟨_, _, made', grows⟩ := newList_grows p answers τ vs
    cases made.symm.trans made'
    exact (ih one).trans grows
  | record _ kind fields ih => exact (ih one).trans (.add _ _)
  | @fresh ws σ τ _ w new _ ih =>
    have empty := empty_after ws one (empty_cell new)
    cases w <;> exact (ih one).elsewhere _ empty
  | @change ws σ τ _ w _ ih =>
    obtain ⟨f, hf⟩ := write_change w (one w (List.mem_append_right _ (.head _)))
    have last : (ws ++ [w]).foldl (Write.to (M := withAnswers p answers)) σ = Store.change f (ws.foldl (Write.to (M := withAnswers p answers)) σ) w.at_ := List.foldl_append.trans (hf _)
    have both := (ih fun v hv => one v (List.mem_append_left _ hv)).both f w.at_
    exact last ▸ hf τ ▸ both

end Facts.Exact
