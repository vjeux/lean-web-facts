import Facts.Wrote

/-!
# What only some cells of its own changes

An iterator keeps what it knows in cells of its own, and a call of its `next` changes these and no others. `Touches rs σ τ` says that: from `σ` to `τ` only what is at the addresses `rs` was changed, and new cells came.
Unlike `Wrote`, it doesn't say which changes there were, for how many there are depends on what the iterator comes by (spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties

variable {M : Model} {σ τ υ : M.Store} {rs : List Ref}

/-- What was there in `σ` is in `τ` as it was, but for what is at the addresses `rs`. -/
def Since (rs : List Ref) (σ τ : M.Store) : Prop := ∀ r, There σ r → r ∉ rs → M.contents τ r = M.contents σ r

theorem Since.of_keeps (h : Keeps σ τ) : Since rs σ τ := fun r hr _ => h r hr

theorem Since.there (h : Since rs σ τ) {r : Ref} (hr : There σ r) (ne : r ∉ rs) : There τ r := fun e => hr ((h r hr ne).symm.trans e)

theorem Since.trans (h : Since rs σ τ) (h' : Since rs τ υ) : Since rs σ υ := fun r hr ne => (h' r (h.there hr ne) ne).trans (h r hr ne)

theorem Since.field (h : Since rs σ τ) {r : Ref} (hr : There σ r) (ne : r ∉ rs) (f : Name) : M.field τ r f = M.field σ r f := by
  rw [M.laws.fields_eq, M.laws.fields_eq]; exact congrArg (fun c => (find? f (Contents.fields c)).getD .absent) (h r hr ne)

theorem Since.kind (h : Since rs σ τ) {r : Ref} (hr : There σ r) (ne : r ∉ rs) : M.kind τ r = M.kind σ r := congrArg Contents.kind (h r hr ne)

theorem Since.elems (h : Since rs σ τ) {r : Ref} (hr : There σ r) (ne : r ∉ rs) : M.elems τ r = M.elems σ r := congrArg Contents.elems (h r hr ne)

theorem Since.prop (h : Since rs σ τ) {r : Ref} (hr : There σ r) (ne : r ∉ rs) : M.prop τ r = M.prop σ r := congrArg Contents.prop (h r hr ne)

theorem Since.propKeys (h : Since rs σ τ) {r : Ref} (hr : There σ r) (ne : r ∉ rs) : M.propKeys τ r = M.propKeys σ r := congrArg Contents.propKeys (h r hr ne)

/-- A change of one of these cells. -/
theorem Since.write (w : Write M) (mem : w.at_ ∈ rs) (there : M.kind τ w.at_ ≠ none) : Since rs τ (w.to τ) := fun r _ ne => (w.contents there r).trans (ite_eq_right (by rintro rfl; exact ne mem))

theorem Since.more {rs' : List Ref} (h : Since rs σ τ) (sub : ∀ r ∈ rs, r ∈ rs') : Since rs' σ τ := fun r hr ne => h r hr fun m => ne (sub r m)

/-- From `σ` to `τ` only what is at the addresses `rs` was changed, and new cells came. -/
inductive Touches (rs : List Ref) (σ : M.Store) : M.Store → Prop where
  | none : Touches rs σ σ
  | adds {τ υ : M.Store} (h : Touches rs σ τ) (more : Adds τ υ) : Touches rs σ υ
  | write {τ : M.Store} (h : Touches rs σ τ) (w : Write M) (mem : w.at_ ∈ rs) (there : M.kind τ w.at_ ≠ none) : Touches rs σ (w.to τ)

theorem Touches.since (h : Touches rs σ τ) : Since rs σ τ := by
  induction h with
  | none => exact .of_keeps (.refl σ)
  | adds _ more ih => exact ih.trans (.of_keeps more.keeps)
  | write _ w mem there ih => exact ih.trans (.write w mem there)

theorem Touches.trans (h : Touches rs σ τ) (h' : Touches rs τ υ) : Touches rs σ υ := by
  induction h' with
  | none => exact h
  | adds _ more ih => exact .adds ih more
  | write _ w mem there ih => exact .write ih w mem there

theorem Touches.of_adds (h : Adds σ τ) : Touches rs σ τ := .adds .none h

/-- The changes, one after the other. -/
theorem Touches.wrote (h : Touches rs σ τ) : ∃ ws, Wrote ws σ τ ∧ ∀ w ∈ ws, w.at_ ∈ rs := by
  induction h with
  | none => exact ⟨[], .nothing .none, nofun⟩
  | adds _ more ih => obtain ⟨ws, h, mem⟩ := ih; exact ⟨ws, h.adds more, mem⟩
  | write _ w mem there ih =>
    obtain ⟨ws, h, mem'⟩ := ih
    refine ⟨ws ++ [w], h.change w there, fun v hv => ?_⟩
    rcases List.mem_append.1 hv with hv | hv
    · exact mem' v hv
    · cases List.mem_singleton.1 hv; exact mem

/-- What nothing is at later was empty before. -/
theorem Touches.empty (h : Touches rs σ τ) {r : Ref} (hr : M.contents τ r = .none M.toSorts) : M.contents σ r = .none M.toSorts :=
  let ⟨_, wrote, _⟩ := h.wrote
  wrote.empty hr

end Facts

namespace Facts.Exact

open Ecma Ecma.Machine EcmaEngine

variable {p : Profile} {answers : Answers}

/-- In the store of an engine every other cell is the same one, and new ones are behind. -/
theorem _root_.Facts.Touches.cells {rs : List Ref} {σ τ : (withAnswers p answers).Store} (h : Touches rs σ τ) : Store.size σ ≤ Store.size τ ∧ ∀ r : Nat, r < Store.size σ → r ∉ rs → Store.cell? τ r = Store.cell? σ r := by
  have change (f : Cell → Cell) {τ : Store} {s : Ref} (mem : s ∈ rs) : ∀ r : Nat, r ∉ rs → (τ.change f s).cell? r = τ.cell? r := fun r ne => by
    rw [Store.cell?_change, ite_eq_right (by rintro rfl; exact ne mem)]
  induction h with
  | none => exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
  | adds _ more ih =>
    have g := more.grows
    exact ⟨Nat.le_trans ih.1 g.size, fun r hr ne => (g.same r (Nat.lt_of_lt_of_le hr ih.1)).trans (ih.2 r hr ne)⟩
  | write _ w mem _ ih => cases w <;> exact ⟨ih.1, fun r hr ne => (change _ mem r ne).trans (ih.2 r hr ne)⟩

end Facts.Exact
