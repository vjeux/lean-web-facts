import Ecma.Notation.Utf16

/-!
# A text as HTML has it

React DOM puts `&quot;`, `&amp;`, `&#x27;`, `&lt;` and `&gt;` in the place of five characters wherever it writes a text, in `escapeTextForBrowser`. Here that is a plain function: on code units, as a
program sees them (`escapeUnits`), and on a String of Lean (`escapeText`). Both are the same one (`escapeText_units`). Nothing here knows of a machine or of JavaScript, so whoever says what such a
program writes can say it with this function (spec 031 FR7).
-/

namespace Facts

open Ecma

/-- What stands in the place of a code unit. -/
def escapeUnit : Nat → List Nat
  | 0x22 => Utf16.unitsOfString "&quot;"
  | 0x26 => Utf16.unitsOfString "&amp;"
  | 0x27 => Utf16.unitsOfString "&#x27;"
  | 0x3C => Utf16.unitsOfString "&lt;"
  | 0x3E => Utf16.unitsOfString "&gt;"
  | u => [u]

/-- The code units of a text with those in their places. -/
def escapeUnits (us : List Nat) : List Nat := us.flatMap escapeUnit

/-- What stands in the place of a character. -/
def escapeChar : Char → List Char
  | '"' => "&quot;".toList
  | '&' => "&amp;".toList
  | '\'' => "&#x27;".toList
  | '<' => "&lt;".toList
  | '>' => "&gt;".toList
  | c => [c]

/-- A text with those in their places. -/
def escapeText (s : String) : String := .ofList (s.toList.flatMap escapeChar)

/-- Whether something else stands in its place. -/
def isEscaped (u : Nat) : Bool := u == 0x22 || u == 0x26 || u == 0x27 || u == 0x3C || u == 0x3E

theorem escapeUnit_plain {u : Nat} (h : isEscaped u = false) : escapeUnit u = [u] := by
  simp only [isEscaped, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  unfold escapeUnit
  split <;> first | (exact absurd rfl (by assumption)) | rfl

/-- A text without these characters stays as it is. -/
theorem escapeUnits_plain : ∀ {us : List Nat}, (∀ u ∈ us, isEscaped u = false) → escapeUnits us = us
  | [], _ => rfl
  | u :: us, h => by
    have ih := escapeUnits_plain fun v hv => h v (List.mem_cons_of_mem _ hv)
    unfold escapeUnits at ih ⊢
    rw [List.flatMap_cons, ih, escapeUnit_plain (h u List.mem_cons_self)]; rfl

theorem escapeUnits_append (us vs : List Nat) : escapeUnits (us ++ vs) = escapeUnits us ++ escapeUnits vs := List.flatMap_append

/-- One character is escaped as its code units are. -/
theorem escapeChar_units (c : Char) : (escapeChar c).flatMap (fun c => Utf16.unitsOfCodePoint c.toNat) = escapeUnits (Utf16.unitsOfCodePoint c.toNat) := by
  by_cases special : c ∈ ['"', '&', '\'', '<', '>']
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at special
    rcases special with rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at special
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := special
  have plain : escapeChar c = [c] := by
    unfold escapeChar
    split <;> first | (exact absurd rfl (by assumption)) | rfl
  have other {d : Char} (h : ¬ c = d) : ¬ c.toNat = d.toNat := fun e => h (Char.toNat_inj.1 e)
  have all : ∀ u ∈ Utf16.unitsOfCodePoint c.toNat, isEscaped u = false := by
    intro u hu
    have low : c.toNat = u ∨ 0xD800 ≤ u := by
      unfold Utf16.unitsOfCodePoint at hu
      split at hu
      · exact .inl (List.mem_singleton.1 hu).symm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> (right; omega)
    simp only [isEscaped, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    have a := other h₁; have b := other h₂; have d := other h₃; have e := other h₄; have f := other h₅
    have q : '"'.toNat = 0x22 := rfl
    have r : '&'.toNat = 0x26 := rfl
    have s : '\''.toNat = 0x27 := rfl
    have t : '<'.toNat = 0x3C := rfl
    have v : '>'.toNat = 0x3E := rfl
    rcases low with rfl | h
    · exact ⟨⟨⟨⟨q ▸ a, r ▸ b⟩, s ▸ d⟩, t ▸ e⟩, v ▸ f⟩
    · omega
  rw [plain, escapeUnits_plain all, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Both functions are the same one. -/
theorem escapeText_units (s : String) : Utf16.unitsOfString (escapeText s) = escapeUnits (Utf16.unitsOfString s) := by
  unfold Utf16.unitsOfString escapeText
  rw [String.toList_ofList]
  induction s.toList with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons, List.flatMap_append, ih, escapeChar_units, List.flatMap_cons, escapeUnits_append]

/-- A text without these characters stays as it is. -/
theorem escapeText_plain {s : String} (h : ∀ u ∈ Utf16.unitsOfString s, isEscaped u = false) : escapeText s = s := by
  have plain : ∀ c ∈ s.toList, escapeChar c = [c] := by
    intro c hc
    have inside : ∀ u ∈ Utf16.unitsOfCodePoint c.toNat, isEscaped u = false := fun u hu => h u (List.mem_flatMap.2 ⟨c, hc, hu⟩)
    unfold escapeChar
    split
    · exact absurd (inside 0x22 (by decide)) (by decide)
    · exact absurd (inside 0x26 (by decide)) (by decide)
    · exact absurd (inside 0x27 (by decide)) (by decide)
    · exact absurd (inside 0x3C (by decide)) (by decide)
    · exact absurd (inside 0x3E (by decide)) (by decide)
    · rfl
  unfold escapeText
  rw [show s.toList.flatMap escapeChar = s.toList from ?_, String.ofList_toList]
  generalize s.toList = cs at plain
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons, plain c List.mem_cons_self, ih fun d hd => plain d (List.mem_cons_of_mem _ hd)]; rfl

/-! ## As far as the last one of these characters, and behind it

React goes through a text once. It keeps what it has written up to the last character that it put something in the place of, and how far that was; what comes behind it is added as it is, at the end. -/

/-- How many code units there are up to the last one that is escaped, and with it. None, when none is. -/
def behindLast : List Nat → Nat
  | [] => 0
  | u :: us => match behindLast us with
    | 0 => if isEscaped u then 1 else 0
    | n + 1 => n + 2

theorem behindLast_le : ∀ us : List Nat, behindLast us ≤ us.length
  | [] => Nat.le_refl 0
  | u :: us => by
    have ih := behindLast_le us
    unfold behindLast
    split
    · split <;> simp
    · next n h => rw [h] at ih; rw [List.length_cons]; omega

/-- One code unit more at the end. -/
theorem behindLast_snoc (u : Nat) : ∀ us : List Nat, behindLast (us ++ [u]) = if isEscaped u then us.length + 1 else behindLast us
  | [] => by cases h : isEscaped u <;> simp [behindLast, h]
  | v :: us => by
    have ih := behindLast_snoc u us
    rw [List.cons_append, behindLast, ih]
    cases h : isEscaped u with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      conv => rhs; unfold behindLast

/-- None of them is behind it. -/
theorem behindLast_rest : ∀ us : List Nat, ∀ u ∈ us.drop (behindLast us), isEscaped u = false
  | [], _, h => by cases h
  | v :: us, u, h => by
    have ih := behindLast_rest us
    unfold behindLast at h
    split at h
    · next none =>
      rw [none, List.drop_zero] at ih
      split at h
      · exact ih u (by simpa using h)
      · next plain =>
        rw [List.drop_zero] at h
        rcases List.mem_cons.1 h with rfl | h
        · simpa using plain
        · exact ih u h
    · next n some_ => rw [some_] at ih; exact ih u (by simpa using h)

/-- What is written up to there. -/
def escapedFront (us : List Nat) : List Nat := escapeUnits (us.take (behindLast us))

/-- Both parts together are the escaped text. -/
theorem escapedFront_rest (us : List Nat) : escapedFront us ++ us.drop (behindLast us) = escapeUnits us := by
  have rest := escapeUnits_plain (behindLast_rest us)
  unfold escapedFront
  rw [← rest, ← escapeUnits_append, List.take_append_drop]

/-- One code unit more at the end: something is put in its place, behind what stands before it. Or it stays. -/
theorem escapedFront_snoc (u : Nat) (us : List Nat) : escapedFront (us ++ [u]) = if isEscaped u then escapedFront us ++ us.drop (behindLast us) ++ escapeUnit u else escapedFront us := by
  have le := behindLast_le us
  cases h : isEscaped u with
  | true =>
    rw [ite_eq_left rfl, escapedFront_rest]
    unfold escapedFront
    rw [behindLast_snoc, h, ite_eq_left rfl, show us.length + 1 = (us ++ [u]).length by simp, List.take_length, escapeUnits_append]
    simp [escapeUnits]
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    unfold escapedFront
    rw [behindLast_snoc, h, ite_eq_right Bool.false_ne_true, List.take_append_of_le_length le]

/-- React writes it so. -/
example : escapeText "Ada & <Bob>" = "Ada &amp; &lt;Bob&gt;" := by decide +kernel

end Facts
