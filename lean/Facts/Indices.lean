import Facts.Digits
import Facts.Elements

/-!
# The text of an index

Where the standard goes over the elements of an Array, it asks for the property whose name is the text of 𝔽(*k*). That text is an array index, and the index is *k* (§6.1.7), for every *k* that
an Array can have. So a run with unknowns can ask for an element whose number it doesn't know (spec 028 DEC-5).
-/

namespace Facts.Elements

open Ecma Ecma.Machine

variable {M : Model}

/-- Digits are read one after the other. -/
theorem decimal_digits : ∀ (us : List Nat) (n : Nat), (∀ u ∈ us, 0x30 ≤ u ∧ u ≤ 0x39) → Prim.decimal n us = some (us.foldl (fun m u => 10 * m + (u - 0x30)) n)
  | [], _, _ => rfl
  | u :: us, n, h => by
    have hu := h u List.mem_cons_self
    unfold Prim.decimal
    rw [show (Nat.ble 0x30 u && Nat.ble u 0x39) = true by rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact hu]
    exact decimal_digits us _ fun v hv => h v (List.mem_cons_of_mem _ hv)

/-- The text of a number has digits only, and the first one is 0 only in the text of 0. -/
theorem digitUnits_digits (n : Nat) : ∀ u ∈ Prim.digitUnits 10 n, 0x30 ≤ u ∧ u ≤ 0x39 := by
  intro u hu
  cases n with
  | zero => rw [show Prim.digitUnits 10 0 = [0x30] from rfl, List.mem_singleton] at hu; subst hu; decide
  | succ n =>
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (show u ∈ (Prim.digitsOf 10 (log2 (n + 1) + 1) (n + 1) []).map Prim.digitUnit from hu)
    have lt := digitUnits_digits_lt d hd
    rw [digitUnit_small lt]; omega

theorem digitUnits_first {n : Nat} (h : 0 < n) {u : Nat} {us : List Nat} (e : Prim.digitUnits 10 n = u :: us) : u ≠ 0x30 := by
  induction n using Nat.strongRecOn generalizing u us with
  | ind n ih =>
    by_cases small : n < 10
    · rw [digitUnits_small small] at e; cases e; omega
    · rw [digitUnits_div (by omega)] at e
      cases hd : Prim.digitUnits 10 (n / 10) with
      | nil => have := digitUnits_pos (n / 10); rw [hd] at this; cases this
      | cons v vs =>
        rw [hd] at e
        cases e
        exact ih (n / 10) (by omega) (by omega) hd

/-- §6.1.7: the text of a number below 2³² − 1 is the array index with this number. -/
theorem index_of_text {n : Nat} (h : n < 4294967295) : Prim.arrayIndex? (M.strOfUnits (Prim.digitUnits 10 n)) = some n := by
  have digits := digitUnits_digits n
  have units : M.strUnits (M.strOfUnits (Prim.digitUnits 10 n)) = Prim.digitUnits 10 n := M.laws.strUnits_of _ fun u hu => by have := digits u hu; omega
  have short : Nat.ble (M.strLength (M.strOfUnits (Prim.digitUnits 10 n))) 10 = true := by
    rw [M.laws.strLength_eq, units, Nat.ble_eq]
    exact digitUnits_length (by decide) (by omega)
  unfold Prim.arrayIndex? Prim.indexBelow?
  rw [short, units]
  by_cases zero : n = 0
  · subst zero; rfl
  cases hd : Prim.digitUnits 10 n with
  | nil => have := digitUnits_pos n; rw [hd] at this; cases this
  | cons u us =>
    have first := digitUnits_first (by omega) hd
    have read := decimal_digits (u :: us) 0 (hd ▸ digits)
    rw [← hd, digitUnits_fold, hd] at read
    simp only [show Nat.beq u 0x30 = false by rw [Bool.eq_false_iff]; exact fun e => first (Nat.eq_of_beq_eq_true e), read, show Nat.blt n 4294967295 = true by rw [Nat.blt_eq]; exact h]

/-- An array index has a first character, and that's a digit. -/
theorem index_begins {s : M.Str} {i : Nat} (h : Prim.arrayIndex? s = some i) : ∃ u us, M.strUnits s = u :: us ∧ 0x30 ≤ u ∧ u ≤ 0x39 := by
  have digits := EcmaEngine.ShortcutCorrect.Keys.digits_of_index h
  cases hu : M.strUnits s with
  | cons u us => exact ⟨u, us, rfl, digits u (by rw [hu]; exact List.mem_cons_self)⟩
  | nil =>
    unfold Prim.arrayIndex? Prim.indexBelow? at h
    rw [hu] at h
    split at h <;> cases h

/-- So the element with a number below the length is under the text of 𝔽 of that number. -/
theorem Has.at {σ : M.Store} {o : Ref} {vs : List (LanguageValue M.toSorts)} (h : Has σ o vs) {k : Nat} (hk : k < vs.length) (most : vs.length ≤ 4294967295) :
    M.prop σ o (.str (M.strOfUnits (numberUnits (M.numOf (.int k) : M.Number)))) = some (.data vs[k] true true true) := by
  rw [numberUnits_nat (by omega), h.element _ k (index_of_text (by omega)), List.getElem?_eq_getElem hk]; rfl

end Facts.Elements
