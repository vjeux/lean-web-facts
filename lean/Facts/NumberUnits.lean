import Facts.Digits

/-!
# The characters in the text of a Number

The text of a Number has digits, a point, a sign, and the letters of `e`, `Infinity` and `NaN`, and nothing else (`numberUnits_among`). So a regular expression that looks
for a character that HTML would read finds none in it (`firstOf_number`, spec 028 FR3).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model}

/-- The code units that the text of a Number can have: `+`, `-`, `.`, the digits, and the letters of `Infinity`, `NaN` and `e`. -/
def numberChars : List Nat := [0x2B, 0x2D, 0x2E, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x49, 0x4E, 0x61, 0x65, 0x66, 0x69, 0x6E, 0x74, 0x79]

theorem digitUnit_among {d : Nat} (h : d < 10) : Prim.digitUnit d ∈ numberChars := by
  have all : ∀ d : Fin 10, Prim.digitUnit d.val ∈ numberChars := by decide
  exact all ⟨d, h⟩

theorem digitUnits_among (n : Nat) : ∀ u ∈ Prim.digitUnits 10 n, u ∈ numberChars := by
  cases n with
  | zero => decide
  | succ n =>
    rw [digitUnits_succ]
    intro u h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    exact digitUnit_among (digitUnits_digits_lt d hd)

theorem digitsText_among (n : Int) (k s : Nat) : ∀ u ∈ digitsText (n, k, s), u ∈ numberChars := by
  have hu := digitUnits_among s
  have hv := digitUnits_among (n - 1).natAbs
  have zeros {m u : Nat} (h : u ∈ List.replicate m 0x30) : u ∈ numberChars := by rw [List.eq_of_mem_replicate h]; decide
  have sign : (if n < 0 then 0x2D else 0x2B) ∈ numberChars := by split <;> decide
  unfold digitsText
  simp only
  intro u h
  split at h
  · split at h
    · exact (List.mem_append.1 h).elim (hu u) zeros
    · split at h
      · rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · exact hu u (List.mem_of_mem_take h)
          · rw [List.mem_singleton.1 h]; decide
        · exact hu u (List.mem_of_mem_drop h)
      · rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl <;> decide
          · exact zeros h
        · exact hu u h
  · split at h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact hu u h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · decide
          · exact sign
      · exact hv u h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · rcases List.mem_append.1 h with h | h
            · exact hu u (List.mem_of_mem_take h)
            · rw [List.mem_singleton.1 h]; decide
          · exact hu u (List.mem_of_mem_drop h)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · decide
          · exact sign
      · exact hv u h

/-- The text of a Number has no other code units. -/
theorem numberUnits_among (x : M.Number) : ∀ u ∈ numberUnits x, u ∈ numberChars := by
  have infinity : ∀ u ∈ (u%"Infinity").units, u ∈ numberChars := by decide
  have positive (y : M.Number) : ∀ u ∈ (match M.numIs y (M.numOf .posInf) with | true => (u%"Infinity").units | false => digitsText (M.numDigits y 10)), u ∈ numberChars := by
    split
    · exact infinity
    · exact digitsText_among _ _ _
  unfold numberUnits
  simp only
  split
  · decide
  · decide
  · intro u h
    rcases List.mem_cons.1 h with rfl | h
    · decide
    · exact positive _ u h
  · exact positive _

theorem firstOf_none {A : Chars} : ∀ {us : List Nat}, (∀ u ∈ us, A.contains u = false) → firstOf A us = us.length
  | [], _ => rfl
  | u :: us, h => by
    unfold firstOf
    rw [h u List.mem_cons_self, firstOf_none fun v hv => h v (List.mem_cons_of_mem _ hv)]; rfl

/-- A set that has none of these characters has none of the text of any Number. -/
theorem firstOf_number {A : Chars} (h : (numberChars.all fun u => !A.contains u) = true) (x : M.Number) : firstOf A (numberUnits x) = (numberUnits x).length :=
  firstOf_none fun u hu => by simpa using List.all_eq_true.1 h u (numberUnits_among x u hu)

end Facts
