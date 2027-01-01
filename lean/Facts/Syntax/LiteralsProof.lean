import Facts.Syntax.Literals

/-!
# A String literal is read back as it was printed

What stands between the quotes of a String literal means the String that was printed, and the same for a template without expressions (spec 050 FR5).
-/

namespace Facts.Syntax

/-! ## Reading one step -/

theorem go_nil (t : Bool) (fuel : Nat) (out : Array Nat) : unescaped.go t fuel [] out = some out.toList := by
  cases fuel <;> rfl

theorem go_plain {t : Bool} {c : Nat} {rest : List Nat} {fuel : Nat} {out : Array Nat} (hne : c ≠ 0x5C) :
    unescaped.go t (fuel + 1) (c :: rest) out = unescaped.go t fuel rest (out.push c) := by
  simp [unescaped.go, hne]

theorem go_quote {t : Bool} {q : Nat} {rest : List Nat} {fuel : Nat} {out : Array Nat}
    (hq : q = 0x22 ∨ q = 0x27 ∨ q = 0x60) :
    unescaped.go t (fuel + 1) (0x5C :: q :: rest) out = unescaped.go t fuel rest (out.push q) := by
  rcases hq with rfl | rfl | rfl <;> simp [unescaped.go, isLineEnd, isOctal]

theorem go_backslash {t : Bool} {rest : List Nat} {fuel : Nat} {out : Array Nat} :
    unescaped.go t (fuel + 1) (0x5C :: 0x5C :: rest) out = unescaped.go t fuel rest (out.push 0x5C) := by
  simp [unescaped.go, isLineEnd, isOctal]

theorem go_n {t : Bool} {rest : List Nat} {fuel : Nat} {out : Array Nat} :
    unescaped.go t (fuel + 1) (0x5C :: 0x6E :: rest) out = unescaped.go t fuel rest (out.push 0x0A) := by
  simp [unescaped.go, isLineEnd, isOctal]

theorem go_r {t : Bool} {rest : List Nat} {fuel : Nat} {out : Array Nat} :
    unescaped.go t (fuel + 1) (0x5C :: 0x72 :: rest) out = unescaped.go t fuel rest (out.push 0x0D) := by
  simp [unescaped.go, isLineEnd, isOctal]

theorem go_slash {t : Bool} {rest : List Nat} {fuel : Nat} {out : Array Nat} :
    unescaped.go t (fuel + 1) (0x5C :: 0x2F :: rest) out = unescaped.go t fuel rest (out.push 0x2F) := by
  simp [unescaped.go, isLineEnd, isOctal]

theorem go_dollar {t : Bool} {rest : List Nat} {fuel : Nat} {out : Array Nat} :
    unescaped.go t (fuel + 1) (0x5C :: 0x24 :: rest) out = unescaped.go t fuel rest (out.push 0x24) := by
  simp [unescaped.go, isLineEnd, isOctal]

theorem go_nul {t : Bool} {rest : List Nat} {fuel : Nat} {out : Array Nat}
    (h : ¬(0x30 ≤ rest.head?.getD 0 ∧ rest.head?.getD 0 ≤ 0x39)) :
    unescaped.go t (fuel + 1) (0x5C :: 0x30 :: rest) out = unescaped.go t fuel rest (out.push 0) := by
  simp [unescaped.go, isLineEnd, isOctal, h]

theorem go_hex0 {t : Bool} {rest : List Nat} {fuel : Nat} {out : Array Nat} :
    unescaped.go t (fuel + 1) (0x5C :: 0x78 :: 0x30 :: 0x30 :: rest) out = unescaped.go t fuel rest (out.push 0) := by
  simp [unescaped.go, digitsIn, hexValue]

theorem go_u4 {t : Bool} {a b c d : Nat} {rest : List Nat} {fuel : Nat} {out : Array Nat} {n : Nat}
    (ha : a ≠ 0x7B) (h : digitsIn 16 [a, b, c, d] = some n) :
    unescaped.go t (fuel + 1) (0x5C :: 0x75 :: a :: b :: c :: d :: rest) out = unescaped.go t fuel rest (out.push n) := by
  simp [unescaped.go, ha, h]

/-! ## Hex digits -/

/-- The digit that `quotedBy` writes for a value below 16. -/
def hexDigit (n : Nat) : Nat := if n < 10 then 0x30 + n else 0x57 + n

theorem hexValue_digit {n : Nat} (h : n < 16) : hexValue (hexDigit n) = some n := by
  unfold hexDigit hexValue
  by_cases h10 : n < 10
  · have hd : 0x30 ≤ 0x30 + n ∧ 0x30 + n ≤ 0x39 := by omega
    simp [h10, hd]
  · have hA : ¬(0x30 ≤ 0x57 + n ∧ 0x57 + n ≤ 0x39) := by omega
    have hB : ¬(0x41 ≤ 0x57 + n ∧ 0x57 + n ≤ 0x46) := by omega
    have hC : 0x61 ≤ 0x57 + n ∧ 0x57 + n ≤ 0x66 := by omega
    simp [h10, hA, hB, hC]

theorem hexDigit_ne_brace {n : Nat} (h : n < 16) : hexDigit n ≠ 0x7B := by
  unfold hexDigit
  by_cases h10 : n < 10 <;> simp [h10] <;> omega

theorem hexDigit_ne_cr (n : Nat) : hexDigit n ≠ 0x0D := by
  unfold hexDigit
  by_cases h10 : n < 10 <;> simp [h10] <;> omega

theorem rebuild (u : Nat) :
    (((u / 4096) * 16 + u / 256 % 16) * 16 + u / 16 % 16) * 16 + u % 16 = u := by
  have h1 : 16 * (u / 16) + u % 16 = u := Nat.div_add_mod u 16
  have h2 : 16 * ((u / 16) / 16) + (u / 16) % 16 = u / 16 := Nat.div_add_mod (u / 16) 16
  have h3 : 16 * (((u / 16) / 16) / 16) + ((u / 16) / 16) % 16 = (u / 16) / 16 :=
    Nat.div_add_mod ((u / 16) / 16) 16
  have d256 : u / 256 = (u / 16) / 16 := by rw [Nat.div_div_eq_div_mul]
  have d4096 : u / 4096 = ((u / 16) / 16) / 16 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  omega

theorem digitsIn_hex4 {u : Nat} (hu : u < 0x10000) :
    digitsIn 16 [hexDigit (u / 4096), hexDigit (u / 256 % 16), hexDigit (u / 16 % 16), hexDigit (u % 16)] = some u := by
  have h0 : u / 4096 < 16 := Nat.div_lt_of_lt_mul (by omega)
  have h1 : u / 256 % 16 < 16 := Nat.mod_lt _ (by decide)
  have h2 : u / 16 % 16 < 16 := Nat.mod_lt _ (by decide)
  have h3 : u % 16 < 16 := Nat.mod_lt _ (by decide)
  simp [digitsIn, hexValue_digit h0, hexValue_digit h1, hexValue_digit h2, hexValue_digit h3, h0, h1, h2, h3, rebuild]

/-! ## What is printed -/

def scriptTail (us : List Nat) : Bool :=
  ((us.take 6).map fun c => if c < 0x60 then c + 0x20 else c) == [0x73, 0x63, 0x72, 0x69, 0x70, 0x74]

/-- The units that `quotedBy` writes for one code unit. -/
def printUnit (q before u : Nat) (rest : List Nat) : List Nat :=
  let next := rest.head?.getD 0
  if u == q || u == 0x5C then [0x5C, u]
  else if u == 0x0A then (if q == 0x60 then [u] else [0x5C, 0x6E])
  else if u == 0x0D then [0x5C, 0x72]
  else if u == 0 then (if 0x30 ≤ next && next ≤ 0x39 then [0x5C, 0x78, 0x30, 0x30] else [0x5C, 0x30])
  else if q == 0x60 && u == 0x24 && next == 0x7B then [0x5C, u]
  else if u == 0x2F && before == 0x3C && scriptTail rest then [0x5C, u]
  else if (0xD800 ≤ u && u ≤ 0xDBFF && !(0xDC00 ≤ next && next ≤ 0xDFFF)) ||
      (0xDC00 ≤ u && u ≤ 0xDFFF && !(0xD800 ≤ before && before ≤ 0xDBFF)) || u == 0xFEFF then
    [0x5C, 0x75, hexDigit (u / 4096), hexDigit (u / 256 % 16), hexDigit (u / 16 % 16), hexDigit (u % 16)]
  else [u]

/-- The units that `quotedBy` writes for a text, without the closing quote. -/
def printedFrom (q before : Nat) : List Nat → List Nat
  | [] => []
  | u :: us => printUnit q before u us ++ printedFrom q u us

theorem printUnit_ne_nil (q before u : Nat) (rest : List Nat) : printUnit q before u rest ≠ [] := by
  dsimp [printUnit]
  repeat (any_goals split)
  all_goals exact List.cons_ne_nil _ _

theorem printUnit_cases (q before u : Nat) (rest : List Nat) :
    printUnit q before u rest = [u] ∨ (printUnit q before u rest).head? = some 0x5C := by
  dsimp [printUnit]
  split
  · exact Or.inr rfl
  · split
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · split
      · exact Or.inr rfl
      · split
        · split <;> exact Or.inr rfl
        · split
          · exact Or.inr rfl
          · split
            · exact Or.inr rfl
            · split
              · exact Or.inr rfl
              · exact Or.inl rfl

theorem quoted_cons (q before u : Nat) (us : List Nat) :
    quotedBy.go q (fun n => if n < 10 then 0x30 + n else 0x57 + n) before (u :: us) =
      printUnit q before u us ++ quotedBy.go q (fun n => if n < 10 then 0x30 + n else 0x57 + n) u us := by
  cases us with
  | nil => unfold quotedBy.go printUnit scriptTail hexDigit; rfl
  | cons v vs => unfold quotedBy.go printUnit scriptTail hexDigit; rfl

theorem quoted_go (q : Nat) : ∀ (before : Nat) (us : List Nat),
    quotedBy.go q (fun n => if n < 10 then 0x30 + n else 0x57 + n) before us = printedFrom q before us ++ [q]
  | _, [] => by simp [printedFrom]; rfl
  | before, u :: us => by
    rw [quoted_cons, quoted_go q u us]
    simp [printedFrom]

theorem quotedBy_eq (q : Nat) (us : List Nat) : quotedBy q us = q :: printedFrom q 0 us ++ [q] := by
  simp [quotedBy, quoted_go]

theorem body_eq (q : Nat) (us : List Nat) : ((quotedBy q us).drop 1).dropLast = printedFrom q 0 us := by
  rw [quotedBy_eq]
  simp

/-! ## The first unit of a printed text -/

theorem printedFrom_head_not_digit {q before : Nat} {us : List Nat}
    (hn : ∀ u, us.head? = some u → ¬(0x30 ≤ u ∧ u ≤ 0x39)) :
    ¬(0x30 ≤ (printedFrom q before us).head?.getD 0 ∧ (printedFrom q before us).head?.getD 0 ≤ 0x39) := by
  match us with
  | [] => simp [printedFrom]
  | u :: us =>
    have hu : ¬(0x30 ≤ u ∧ u ≤ 0x39) := hn u rfl
    cases hp : printUnit q before u us with
    | nil => exact (printUnit_ne_nil q before u us hp).elim
    | cons d ds =>
      simp [printedFrom, hp]
      rcases printUnit_cases q before u us with h | h
      · simp [hp] at h
        obtain ⟨rfl, _⟩ := h
        intro hle
        by_cases h57 : d ≤ 0x39
        · exact (hu ⟨hle, h57⟩).elim
        · omega
      · simp [hp] at h
        subst h
        omega

/-! ## Reading what was printed -/

theorem push_toList (out : Array Nat) (n : Nat) : (out.push n).toList = out.toList ++ [n] := by
  simp

theorem go_printed {t : Bool} {q : Nat} (hq : (t = false ∧ (q = 0x22 ∨ q = 0x27)) ∨ (t = true ∧ q = 0x60)) :
    ∀ (before : Nat) (us : List Nat) (fuel : Nat) (out : Array Nat),
      (∀ u ∈ us, u < 0x10000) → (printedFrom q before us).length ≤ fuel →
      unescaped.go t fuel (printedFrom q before us) out = some (out.toList ++ us)
  | _, [], fuel, out, _, _ => by simp [printedFrom, go_nil]
  | before, u :: us, fuel, out, ht, hf => by
    have hu : u < 0x10000 := ht u (by simp)
    have ht' : ∀ v ∈ us, v < 0x10000 := fun v hv => ht v (List.mem_cons_of_mem _ hv)
    have hquote : q = 0x22 ∨ q = 0x27 ∨ q = 0x60 := by
      rcases hq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h.elim Or.inl (Or.inr ∘ Or.inl)
      · exact Or.inr (Or.inr h)
    have hne : printedFrom q before (u :: us) ≠ [] := by
      intro h
      have := (List.append_eq_nil_iff.mp (by simpa [printedFrom] using h)).1
      exact printUnit_ne_nil q before u us this
    cases fuel with
    | zero =>
      have : (printedFrom q before (u :: us)).length ≤ 0 := hf
      exact (hne (List.eq_nil_of_length_eq_zero (by omega))).elim
    | succ fuel =>
      have rest_len : (printedFrom q u us).length ≤ fuel := by
        simp [printedFrom, List.length_append] at hf
        have : 1 ≤ (printUnit q before u us).length := List.length_pos_iff.mpr (printUnit_ne_nil _ _ _ _)
        omega
      have ih := go_printed hq u us fuel
      simp [printedFrom]
      dsimp [printUnit]
      split
      · -- the quote, or a backslash
        rename_i h1
        simp
        simp only [Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with h | h
        · rw [h] at ih rest_len
          rw [h, go_quote hquote]
          simpa [push_toList] using ih (out.push q) ht' rest_len
        · rw [h] at ih rest_len
          rw [h, go_backslash]
          simpa [push_toList] using ih (out.push 0x5C) ht' rest_len
      · rename_i h1
        split
        · -- a line feed
          rename_i h2
          split
          · -- in a template it stands for itself
            rename_i hq60
            simp
            simp only [beq_iff_eq] at h2 hq60
            subst h2
            rw [go_plain (by decide)]
            simpa [push_toList] using ih (out.push 0x0A) ht' rest_len
          · rename_i hq60
            simp
            simp only [beq_iff_eq] at h2
            subst h2
            rw [go_n]
            simpa [push_toList] using ih (out.push 0x0A) ht' rest_len
        · rename_i h2
          split
          · -- a carriage return
            rename_i h3
            simp
            simp only [beq_iff_eq] at h3
            subst h3
            rw [go_r]
            simpa [push_toList] using ih (out.push 0x0D) ht' rest_len
          · rename_i h3
            split
            · -- a zero
              rename_i h4
              simp only [beq_iff_eq] at h4
              subst h4
              split
              · -- before a digit it is written as `\x00`
                rename_i hd
                simp
                rw [go_hex0]
                simpa [push_toList] using ih (out.push 0) ht' rest_len
              · rename_i hd
                simp
                have head : ¬(0x30 ≤ (printedFrom q 0 us).head?.getD 0 ∧ (printedFrom q 0 us).head?.getD 0 ≤ 0x39) :=
                  printedFrom_head_not_digit fun v hv => by
                    cases us with
                    | nil => cases hv
                    | cons w ws =>
                      simp at hv
                      subst hv
                      intro hd'
                      apply hd
                      simp [hd']
                rw [go_nul head]
                simpa [push_toList] using ih (out.push 0) ht' rest_len
            · rename_i h4
              split
              · -- `${` in a template
                rename_i h5
                simp
                simp only [Bool.and_eq_true, beq_iff_eq] at h5
                obtain ⟨⟨_, hu24⟩, _⟩ := h5
                subst hu24
                rw [go_dollar]
                simpa [push_toList] using ih (out.push 0x24) ht' rest_len
              · rename_i h5
                split
                · -- `</script`
                  rename_i h6
                  simp
                  simp only [Bool.and_eq_true, beq_iff_eq] at h6
                  obtain ⟨⟨hu2f, _⟩, _⟩ := h6
                  subst hu2f
                  rw [go_slash]
                  simpa [push_toList] using ih (out.push 0x2F) ht' rest_len
                · rename_i h6
                  split
                  · -- a half of a surrogate pair, or a byte order mark
                    rename_i h7
                    simp
                    have h0 : u / 4096 < 16 := Nat.div_lt_of_lt_mul (by omega)
                    rw [go_u4 (hexDigit_ne_brace h0) (digitsIn_hex4 hu)]
                    simpa [push_toList] using ih (out.push u) ht' rest_len
                  · -- the unit itself
                    rename_i h7
                    simp
                    have hne' : u ≠ 0x5C := by
                      intro h
                      subst h
                      simp at h1
                    rw [go_plain hne']
                    simpa [push_toList] using ih (out.push u) ht' rest_len

/-! ## Templates -/

theorem rawText_of_no_cr : ∀ us, (∀ u ∈ us, u ≠ 0x0D) → rawText us = us
  | [], _ => rfl
  | u :: us, h => by
    have hu : u ≠ 0x0D := h u (by simp)
    have := rawText_of_no_cr us fun v hv => h v (List.mem_cons_of_mem _ hv)
    simp [rawText, hu, this]

theorem printUnit_no_cr {before u : Nat} {rest : List Nat} : ∀ v ∈ printUnit 0x60 before u rest, v ≠ 0x0D := by
  intro v hv
  dsimp [printUnit] at hv
  split at hv
  · rename_i h1
    simp at hv
    rcases hv with rfl | rfl
    · decide
    · simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with rfl | rfl <;> decide
  · rename_i h1
    split at hv
    · rename_i h2
      simp at hv
      subst hv
      simp only [beq_iff_eq] at h2
      omega
    · rename_i h2
      split at hv
      · simp at hv
        rcases hv with rfl | rfl <;> decide
      · rename_i h3
        split at hv
        · split at hv <;> (simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> decide)
        · rename_i h4
          split at hv
          · rename_i hDollar
            simp at hv
            rcases hv with rfl | rfl
            · decide
            · simp only [Bool.and_eq_true, beq_iff_eq] at hDollar
              obtain ⟨⟨_, hu⟩, _⟩ := hDollar
              omega
          · rename_i h5
            split at hv
            · rename_i hSlash
              simp at hv
              rcases hv with rfl | rfl
              · decide
              · simp only [Bool.and_eq_true, beq_iff_eq] at hSlash
                obtain ⟨⟨hu, _⟩, _⟩ := hSlash
                omega
            · rename_i h6
              split at hv
              · simp at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · decide
                · decide
                · exact hexDigit_ne_cr _
                · exact hexDigit_ne_cr _
                · exact hexDigit_ne_cr _
                · exact hexDigit_ne_cr _
              · rename_i h7
                simp at hv
                subst hv
                simp only [beq_iff_eq] at h3
                exact h3

theorem printed_no_cr : ∀ (before : Nat) (us : List Nat), ∀ v ∈ printedFrom 0x60 before us, v ≠ 0x0D
  | _, [], _, h => by cases h
  | before, u :: us, v, hv => by
    simp [printedFrom] at hv
    rcases hv with hv | hv
    · exact printUnit_no_cr v hv
    · exact printed_no_cr u us v hv

/-! ## The theorems -/

/-- spec 050 FR5: what stands between the quotes of a String literal means the String that was printed. -/
theorem unescaped_quotedBy (q : Nat) (isQuote : q = 0x22 ∨ q = 0x27) (us : Units) (isText : ∀ u ∈ us, u < 0x10000) :
    unescaped false (((quotedBy q us).drop 1).dropLast) = some us := by
  rw [body_eq]
  unfold unescaped
  have := go_printed (t := false) (q := q) (.inl ⟨rfl, isQuote⟩) 0 us (printedFrom q 0 us).length #[] isText (Nat.le_refl _)
  simpa using this

/-- The same for a template without expressions. -/
theorem unescaped_template (us : Units) (isText : ∀ u ∈ us, u < 0x10000) :
    unescaped true (rawText (((quotedBy 0x60 us).drop 1).dropLast)) = some us := by
  rw [body_eq, rawText_of_no_cr _ (printed_no_cr 0 us)]
  unfold unescaped
  have := go_printed (t := true) (q := 0x60) (.inr ⟨rfl, rfl⟩) 0 us (printedFrom 0x60 0 us).length #[] isText (Nat.le_refl _)
  simpa using this

end Facts.Syntax
