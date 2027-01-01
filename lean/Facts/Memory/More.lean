import Facts.Answers
import Facts.Memory.Exact

/-!
# More garbage

`more`: when nothing leads out of a store, another one that has its cells where they were, and maybe other ones behind them, is the same store for everybody who begins with these. So no step can
tell whether there is more garbage (spec 026 FR5).
-/

namespace Facts.Memory

open Ecma EcmaEngine Facts.Exact

variable {σ τ : Store}

/-- The first `n` addresses stay, and all behind them come `d` further on. -/
def furtherOn (n d : Nat) : Filling sorts where
  addr r := if Nat.blt r n then r else Nat.add r d
  addr_inj {a b} hab := by
    have apart : ∀ a b : Nat, (if Nat.blt a n then a else Nat.add a d) = (if Nat.blt b n then b else Nat.add b d) → a = b := fun a b hab => by
      simp only [Nat.blt_eq, Nat.add_eq] at hab
      split at hab <;> split at hab <;> omega
    exact .inl (apart a b hab)
  unknown _ := none

theorem furtherOn_pure (n d : Nat) : (furtherOn n d).Pure := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem furtherOn_addr {n d : Nat} {r : Ref} (hr : r < n) : (furtherOn n d).addr r = r := ite_eq_left (Nat.blt_eq.mpr hr)

/-- A cell whose objects all stay where they are is the cell with its unknowns filled in. -/
theorem filled_same {p : Profile} {answers : Answers} {F : Filling sorts} (hF : F.Pure) {r : Ref} {c d : EcmaEngine.Cell}
    (hc : ∀ t ∈ Holds.refs (shown (p := p) (answers := answers) c), F.addr t = t) (h : shown (p := p) (answers := answers) d = shown c) : CellFilled F r c d := by
  have e : shown (p := p) (answers := answers) d = Cell.on F.addr (shown (p := p) (answers := answers) c) := h.trans (Holds.on_same hc).symm
  have none_ (s : sorts.Str) : F.unsaid r s = false := hF.unsaid r s
  have all {α : Type} (ps : List (Key sorts × α)) : others (isNamed (F.unsaid r)) ps = ps := List.filter_eq_self.2 fun q _ => by rw [isNamed_none none_]; rfl
  have all' {α : Type} (ps : List (sorts.Str × α)) : others (F.unsaid r) ps = ps := List.filter_eq_self.2 fun q _ => by rw [none_]; rfl
  have pairs {A X : Type} [Holds X] {f : X → X} (hf : ∀ x, Holds.on F.addr x = f x) (ps : List (A × X)) : ps.map (fun p => (p.1, Holds.on F.addr p.2)) = ps.map fun p => (p.1, f p.2) :=
    List.map_congr_left fun p _ => by rw [hf]
  refine ⟨congrArg Memory.Cell.kind e, ?_, ?_, ?_, ?_, ?_, fun q _ => ?_⟩
  · rw [others_all (F.hidden_none (hF.secret r)), others_all (F.hidden_none (hF.secret r))]; exact (congrArg Memory.Cell.fields e).trans (pairs (onVal_eq hF) _)
  · exact (congrArg Memory.Cell.elems e).trans (congrArg (List.map · _) (onVal_fun hF))
  · refine .of_others (fun q _ => by cases q.1 <;> first | rfl | exact hF.shared _) ?_
    rw [all, all]
    exact (congrArg Memory.Cell.props e).trans (List.map_congr_left fun q _ => congr (congrArg Prod.mk (onKey_eq (S := sorts) q.1)) (onProperty_eq (S := sorts) hF q.2))
  · rw [all', all']; exact (congrArg Memory.Cell.bindings e).trans (pairs (onBinding_eq hF) _)
  · exact (congrArg Memory.Cell.suspended e).trans (congrArg (List.map · _) (funext (onFrame_eq hF)))
  · cases q.1 with
    | str => rfl
    | sym s => exact hF.shared s

/-- spec 026 FR5: a store with more in it has the same cells where they were, when nothing leads out of the first one. -/
theorem more (p : Profile) (answers : Answers) (hσ : ∀ r x, cellAt (M := withAnswers p answers) σ r = some x → ∀ t ∈ Holds.refs x, Has (M := withAnswers p answers) σ t)
    (hm : ∀ r, Has (M := withAnswers p answers) σ r → Has (M := withAnswers p answers) τ r)
    (h : ∀ r, Has (M := withAnswers p answers) σ r → cellAt (M := withAnswers p answers) τ r = cellAt (M := withAnswers p answers) σ r) :
    ∃ F : Filling sorts, F.Pure ∧ Filled F σ τ ∧ ∀ r, Has (M := withAnswers p answers) σ r → F.addr r = r := by
  have hle : σ.size ≤ τ.size := by
    rcases Nat.eq_zero_or_pos σ.size with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · have : σ.size - 1 < τ.size := hm (σ.size - 1) (show σ.size - 1 < σ.size by omega)
      omega
  have hF := furtherOn_pure σ.size (τ.size - σ.size)
  refine ⟨furtherOn σ.size (τ.size - σ.size), hF, ⟨fun k => ?_, fun _ => rfl, fun r => ?_⟩, fun r hr => furtherOn_addr hr⟩
  · refine (ite_eq_right fun hk => ?_).trans ?_
    · have := Nat.blt_eq.mp hk; omega
    · show σ.size + k + (τ.size - σ.size) = τ.size + k
      omega
  · by_cases hr : Nat.lt r σ.size
    · rw [furtherOn_addr hr]
      have e := h r hr
      rw [cellAt_exact, cellAt_exact] at e
      have refs := hσ r
      rw [cellAt_exact] at refs
      cases hc : σ.cell? r with
      | none => rw [hc] at e; rw [Option.map_eq_none_iff.1 e]; exact .none
      | some c =>
        rw [hc] at e refs
        obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 e
        rw [hd]
        exact .some (filled_same hF (fun t ht => furtherOn_addr (refs _ rfl t ht)) e)
    · have hr : σ.size ≤ r := Nat.le_of_not_lt hr
      have h₁ : σ.cell? r = none := EcmaEngine.Memory.get?_none _ hr
      have ha : (furtherOn σ.size (τ.size - σ.size)).addr r = Nat.add r (τ.size - σ.size) := ite_eq_right fun hk => absurd (Nat.blt_eq.mp hk) (Nat.not_lt.mpr hr)
      have h₂ : τ.cell? (Nat.add r (τ.size - σ.size)) = none := EcmaEngine.Memory.get?_none _ (by rw [Nat.add_eq]; omega)
      rw [ha, h₁, h₂]; exact .none

end Facts.Memory
