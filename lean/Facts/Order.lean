import Ecma.Terms

/-!
# Every way to sort ends with the same List

The standard leaves it to an engine which elements a sort compares. It says what comes of it when the comparison is consistent: the elements that were there, in the order of the
comparison, and equal ones as they stood (§23.1.3.30.1, `Ecma.Terms.IsSortOf`). Only one List is that (`sort_unique`). So engines that compare other pairs, or the same ones in another
order, end with the same List.

The elements are spoken of by their places. A comparison is consistent when it is that of some numbers, one for each place, as with `a - b` (`ranks`).
-/

namespace Facts.Order

open Ecma Ecma.Terms

/-- What the Number that a comparison returns says of two elements: the first one comes before the second one, they are equal, or it comes after it. Of *NaN* it says nothing. -/
inductive Says : NumberView → Ordering → Prop where
  | less {x : NumberView} (h : x.Lt (.real 0)) : Says x .lt
  | equal {x : NumberView} (h : x.isZero = true) : Says x .eq
  | more {x : NumberView} (h : NumberView.Lt (.real 0) x) : Says x .gt

/-- Whether the place `i` comes before the place `j` in the end: it has a lower rank, or the same one and was before it. -/
def before (r : Nat → Nat) (i j : Nat) : Bool := Nat.blt (r i) (r j) || (Nat.beq (r i) (r j) && Nat.ble i j)

theorem before_iff {r : Nat → Nat} {i j : Nat} : before r i j = true ↔ r i < r j ∨ (r i = r j ∧ i ≤ j) := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq]

/-- The places in the order in which their elements stand after a sort. -/
def sorted (r : Nat → Nat) (n : Nat) : List Nat := (List.range n).mergeSort (before r)

theorem sorted_perm (r : Nat → Nat) (n : Nat) : (sorted r n).Perm (List.range n) := List.mergeSort_perm _ _

theorem sorted_pairwise (r : Nat → Nat) (n : Nat) : (sorted r n).Pairwise fun i j => before r i j = true :=
  List.pairwise_mergeSort (fun a b c hab hbc => by rw [before_iff] at hab hbc ⊢; omega) (fun a b => by
    rw [Bool.or_eq_true, before_iff, before_iff]; omega) _

/-- A list that has each of the numbers below `n` and is no longer than that is an arrangement of these. -/
theorem perm_of_range {new : List Nat} {n : Nat} (length : new.length = n) (has : ∀ j, j < n → j ∈ new) : new.Perm (List.range n) := by
  have sub : List.range n ⊆ new := fun j hj => has j (List.mem_range.1 hj)
  -- each of them is there once, and then there is room for nothing else
  induction n generalizing new with
  | zero => rw [List.length_eq_zero_iff.1 length]; exact .refl _
  | succ n ih =>
    have hn : n ∈ new := has n (Nat.lt_succ_self n)
    obtain ⟨as, bs, rfl⟩ := List.append_of_mem hn
    have rest : (as ++ bs).Perm (List.range n) := by
      refine ih (by rw [List.length_append] at length ⊢; rw [List.length_cons] at length; omega) (fun j hj => ?_) fun j hj => ?_
      · rcases List.mem_append.1 (has j (Nat.lt_succ_of_lt hj)) with h | h
        · exact List.mem_append_left _ h
        · rcases List.mem_cons.1 h with rfl | h
          · exact absurd hj (Nat.lt_irrefl _)
          · exact List.mem_append_right _ h
      · have hj := List.mem_range.1 hj
        rcases List.mem_append.1 (has j (Nat.lt_succ_of_lt hj)) with h | h
        · exact List.mem_append_left _ h
        · rcases List.mem_cons.1 h with rfl | h
          · exact absurd hj (Nat.lt_irrefl _)
          · exact List.mem_append_right _ h
    rw [List.range_succ]
    exact List.perm_middle.trans ((rest.cons n).trans (List.perm_append_singleton n (List.range n)).symm)

/-- spec 025 FR5: whatever a sort compares, and in whatever order, it ends with this List, when the comparison is that of the ranks. -/
theorem sort_unique {n : Nat} {r : Nat → Nat} {compare : Nat → Nat → NumberView} (says : ∀ i j, i < n → j < n → Says (compare i j) (Ord.compare (r i) (r j))) {new : List Nat} {π : Nat → Nat}
    (h : IsSortOf new (List.range n) compare π) : new = sorted r n := by
  have place {j : Nat} (hj : j < n) : (List.range n)[j]? = some j := by rw [List.getElem?_range hj]
  have len : (List.range n).length = n := List.length_range
  have at_ {j : Nat} (hj : j < n) : new[π j]? = some j := (h.same j (by rw [len]; exact hj)).symm.trans (place hj)
  have perm : new.Perm (List.range n) := perm_of_range (h.length.trans len) fun j hj => List.mem_of_getElem? (at_ hj)
  -- what comes before another one by the ranks does so in the new List
  have goes {i j : Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j) (hb : before r i j = true) : π i < π j := by
    have hs := says i j hi hj
    rcases before_iff.1 hb with lt | ⟨eq, le⟩
    · rw [Nat.compare_eq_lt.2 lt] at hs
      cases hs with
      | less hs => exact h.ordered i j i j (place hi) (place hj) hs
    · rw [Nat.compare_eq_eq.2 eq] at hs
      cases hs with
      | equal hs => exact h.stable i j i j (by omega) (place hi) (place hj) hs
  have order : new.Pairwise fun i j => before r i j = true := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    have mem (p : Nat) (hp : p < new.length) : new[p] < n := List.mem_range.1 (perm.subset (List.getElem_mem hp))
    have nodup : new.Nodup := perm.nodup_iff.2 List.nodup_range
    have back (p : Nat) (hp : p < new.length) : π new[p] = p := by
      have := at_ (mem p hp)
      obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.1 this
      exact (List.Nodup.getElem_inj nodup).1 e
    by_cases hb : before r new[p] new[q] = true
    · exact hb
    · have ne : new[p] ≠ new[q] := fun e => by have := (List.Nodup.getElem_inj nodup).1 e; omega
      have other : before r new[q] new[p] = true := by
        rw [before_iff] at hb ⊢; omega
      have := goes (mem q hq) (mem p hp) (Ne.symm ne) other
      rw [back p hp, back q hq] at this
      omega
  refine List.Perm.eq_of_pairwise (le := fun i j => before r i j = true) (fun a b _ _ hab hba => ?_) order (sorted_pairwise r n) (perm.trans (sorted_perm r n).symm)
  rw [before_iff] at hab hba
  omega

end Facts.Order
