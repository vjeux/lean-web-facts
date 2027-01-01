import Facts.Growing
import Facts.Within

/-!
# What more is known of a cell that no step changes

A cell in `Filling.stays` is read by steps, and none of them changes it. So whatever is known of such a cell and of the real one goes on to be so (`fills_kept`), and the relation of the two
stores doesn't have to know what it is. An Array of unknown length is such a cell: what its elements are is said beside the rest, and only what stands in the place of steps, such as a
whole `push`, makes another one of it (spec 028 DEC-1).
-/

namespace Facts.Exact

open Ecma Ecma.Machine EcmaEngine

/-- `τ` is `σ` with its unknowns filled in, some cells stay as they are, and `Is` is so of each of these and the real one. -/
structure FilledKept (cells : Ref → Prop) (Is : Ref → Cell → Cell → Prop) (F : Filling sorts) (σ τ : Store) : Prop where
  filled : Filled F σ τ
  fixed : ∀ r, cells r → F.fixed r = true
  kept : ∀ r c d, cells r → σ.cell? r = some c → τ.cell? (F.addr r) = some d → Is r c d

variable {cells : Ref → Prop} {Is : Ref → Cell → Cell → Prop} {F : Filling sorts} {σ τ : Store}

/-- Where nothing is said of any cell, there is nothing more to know. -/
theorem Filled.keeps (h : Filled F σ τ) (none_ : ∀ r, ¬ cells r) : FilledKept cells Is F σ τ := ⟨h, fun r hr => absurd hr (none_ r), fun r _ _ hr => absurd hr (none_ r)⟩

/-- A change of another cell changes nothing of what is known. -/
theorem FilledKept.change (h : FilledKept cells Is F σ τ) {r : Ref} (alone : F.fixed r = false) {f g : Cell → Cell} (hf : Filled F (σ.change f r) (τ.change g (F.addr r))) :
    FilledKept cells Is F (σ.change f r) (τ.change g (F.addr r)) := by
  refine ⟨hf, h.fixed, fun s c d hs hc hd => ?_⟩
  have ne : s ≠ r := fun e => by subst e; rw [h.fixed s hs] at alone; cases alone
  have ne' : F.addr s ≠ F.addr r := fun e => ne (F.addr_alone (S := sorts) (F.shared_of_fixed alone) e)
  rw [Store.cell?_change, ite_eq_right ne] at hc
  rw [Store.cell?_change, ite_eq_right ne'] at hd
  exact h.kept s c d hs hc hd

/-- New cells change nothing of it, either: no cell that is new stays. -/
theorem FilledKept.grow (h : FilledKept cells Is F σ τ) {σ' τ' : Store} (hf : Filled F σ' τ') (hσ : Grows σ σ') (hτ : Grows τ τ') : FilledKept cells Is F σ' τ' := by
  refine ⟨hf, h.fixed, fun s c d hs hc hd => ?_⟩
  have lt : (s : Nat) < σ.size := Nat.lt_of_not_le fun le => by
    obtain ⟨k, e⟩ : ∃ k : Nat, (s : Nat) = σ.size + k := ⟨(s : Nat) - σ.size, (Nat.add_sub_cancel' le).symm⟩
    have : F.fixed s = false := by rw [show s = σ.size + k from e]; exact h.filled.alone k
    rw [h.fixed s hs] at this; cases this
  rw [hσ.same s lt] at hc
  rw [hτ.same _ (h.filled.addr_lt lt)] at hd
  exact h.kept s c d hs hc hd

theorem answer_kept {σ τ : Store} {x y : Option (Except Name (Val sorts × Store))} (h : AnswerFilled F (Filled F) x y) (hR : FilledKept cells Is F σ τ)
    (hx : ∀ v σ', x = some (.ok (v, σ')) → Grows σ σ') (hy : ∀ v τ', y = some (.ok (v, τ')) → Grows τ τ') : AnswerFilled F (FilledKept cells Is F) x y := by
  cases h with
  | none => exact .none
  | error => exact .error
  | ok hf => exact .ok (hR.grow hf (hx _ _ rfl) (hy _ _ rfl))

/-- spec 028 FR1: every operation of the store keeps what is known of the cells that stay. So a run with unknowns keeps it, whatever it is. -/
theorem fills_kept (p : Profile) (answers : Answers) [AnswersFilled answers] [AnswersGrow answers] (cells : Ref → Prop) (Is : Ref → Cell → Cell → Prop) (F : Filling sorts) :
    Fills (withAnswers p answers) F (FilledKept cells Is F) := by
  have h := fills p answers F
  exact {
    kind := fun r hR => h.kind r hR.filled
    field := fun r f hR => h.field r f hR.filled
    fields := fun r hR => h.fields r hR.filled
    elems := fun r hR => h.elems r hR.filled
    prop := fun r k hR => h.prop r k hR.filled
    propKeys := fun r hR => h.propKeys r hR.filled
    props := fun r hR => h.props r hR.filled
    binding := fun r n hR => h.binding r n hR.filled
    bindings := fun r hR => h.bindings r hR.filled
    suspended := fun r hR => h.suspended r hR.filled
    alloc_ref := fun k fs hR => h.alloc_ref k fs hR.filled
    alloc := fun k fs hR => hR.grow (h.alloc k fs hR.filled) (.add _ _) (.add _ _)
    alloc_alone := fun k fs hR => h.alloc_alone k fs hR.filled
    setField := fun r f v hR alone => hR.change alone (h.setField r f v hR.filled alone)
    setElems := fun r vs hR alone => hR.change alone (h.setElems r vs hR.filled alone)
    extend := fun r other vs hR alone => hR.change alone (h.extend r other vs hR.filled alone)
    setElem := fun r i v hR alone => hR.change alone (h.setElem r i v hR.filled alone)
    push := fun r v hR alone => hR.change alone (h.push r v hR.filled alone)
    removeFirst := fun r hR alone => hR.change alone (h.removeFirst r hR.filled alone)
    setProp := fun r k p hR alone hk => hR.change alone (h.setProp r k p hR.filled alone hk)
    removeProp := fun r k hR alone => hR.change alone (h.removeProp r k hR.filled alone)
    setBinding := fun r n b hR alone => hR.change alone (h.setBinding r n b hR.filled alone)
    removeBinding := fun r n hR alone => hR.change alone (h.removeBinding r n hR.filled alone)
    setSuspended := fun r fs hR alone => hR.change alone (h.setSuspended r fs hR.filled alone)
    implementation := fun what args hR hk hr => answer_kept (h.implementation what args hR.filled hk hr) hR ((withAnswers_grow p answers).grows what _ _) ((withAnswers_grow p answers).grows what _ _) }

/-! ## Beside the stores -/

/-- Some cells that stay, and what is known of them for what the unknowns are: of each, the cell of the run with unknowns and the real one. It doesn't depend on where the cells are. -/
structure Beside where
  cells : Ref → Prop
  so : (Ref → Option (LanguageValue sorts)) → (Nat → Option (Thing sorts)) → Ref → Cell → Cell → Prop

/-- The real store is the other one with its unknowns filled in, and what is known beside that is so. -/
abbrev Both (Is : Beside) (F : Filling sorts) : Store → Store → Prop := FilledKept Is.cells (Is.so F.unknown F.marks) F

/-- Nothing is known beside. -/
def nothingBeside : Beside := ⟨fun _ => False, fun _ _ _ _ _ => True⟩

theorem nothing_beside {F : Filling sorts} {σ τ : Store} : Both nothingBeside F σ τ ↔ Filled F σ τ := ⟨fun h => h.filled, fun h => h.keeps fun _ => id⟩

theorem both_nothing : (fun F : Filling sorts => Both nothingBeside F) = fun F => Filled F := funext fun _ => funext fun _ => funext fun _ => propext nothing_beside

/-- When the real store got more, the cells that come next are elsewhere, and what is known of those that stay is still so. -/
theorem FilledKept.later {K : Knowledge sorts} {Is : Beside} {F : Filling sorts} {σ τ τ' : Store} (h : Both Is F σ τ) (hg : Grows τ τ') (hw : withinStore K σ.size σ = true)
    (hs : ∀ r : Nat, (K.shape r).isSome = true → F.unknown r ≠ none) :
    ∃ G : Filling sorts, F.Moved G ∧ Agree K σ.size F G ∧ Both Is G σ τ' := by
  obtain ⟨G, moved, hA, hR⟩ := h.filled.later hg hw hs
  refine ⟨G, moved, hA, ⟨hR, fun r hr => by rw [moved.fixed]; exact h.fixed r hr, fun r c d hr hc hd => ?_⟩⟩
  have lt : (r : Nat) < σ.size := Nat.lt_of_not_le fun le => by rw [show σ.cell? r = none from Memory.get?_none _ le] at hc; cases hc
  rw [← hA.addr r lt, hg.same _ (h.filled.addr_lt lt)] at hd
  rw [moved.unknown, moved.marks]
  exact h.kept r c d hr hc hd

end Facts.Exact
