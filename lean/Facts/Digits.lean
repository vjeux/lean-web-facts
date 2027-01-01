import EcmaEngine.Binary64.Correct
import EcmaEngine.NumberCorrect
import Facts.Operation

/-!
# How long the text of a Number is

The law for step 5 of Number::toString (§6.1.6.1.20) says that the digits are as few as possible, and 55 are always enough. Where the point is follows from the size of a finite
Number: it is below 2^1024, and at least 2^-1074 when it isn't 0. So the text of a Number has 63 code units at most, in every model (spec 025 FR5). A Number that is a whole
number below 2^53 has the same text as its decimal digits.
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine.Binary64
open EcmaEngine.ShortcutCorrect.Keys (digitUnits_lt digitsOf_lt)
open EcmaEngine.ShortcutCorrect.Numbers (numIs_of_view numLt_of_view view_zero)
open EcmaEngine.ShortcutCorrect.Dates (view_int isFinite_int)

variable {M : Model}

/-! ## Digits as code units -/

theorem digitsOf_length {radix : Nat} : ∀ (fuel n k : Nat) (acc : List Nat), n < radix ^ k → (Prim.digitsOf radix fuel n acc).length ≤ k + acc.length
  | 0, _, _, _, _ => by unfold Prim.digitsOf; omega
  | _ + 1, 0, _, _, _ => by unfold Prim.digitsOf; simp only; omega
  | _ + 1, _ + 1, 0, _, h => by rw [Nat.pow_zero] at h; omega
  | fuel + 1, n + 1, k + 1, acc, h => by
    unfold Prim.digitsOf
    have less : Nat.div (n + 1) radix < radix ^ k := Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ, Nat.mul_comm] at h)
    have := digitsOf_length fuel _ k (Nat.mod (n + 1) radix :: acc) less
    rw [List.length_cons] at this
    simp only
    omega

/-- A number below 10^`k` has `k` digits at most. -/
theorem digitUnits_length {n k : Nat} (hk : 1 ≤ k) (h : n < 10 ^ k) : (Prim.digitUnits 10 n).length ≤ k := by
  unfold Prim.digitUnits
  split
  · exact hk
  · rw [List.length_map]
    exact digitsOf_length _ _ _ [] h

/-- The text of few digits, with the point near enough, is short. -/
theorem digitsText_short {n : Int} {k s : Nat} (hk : 1 ≤ k ∧ k ≤ 55) (hs : s < 10 ^ k) (hn : -323 ≤ n ∧ n ≤ 309) :
    (digitsText (n, k, s)).length ≤ 62 ∧ ∀ u ∈ digitsText (n, k, s), u < 65536 := by
  have hl := digitUnits_length hk.1 hs
  have hu := digitUnits_lt s
  have he : (Prim.digitUnits 10 (n - 1).natAbs).length ≤ 3 := digitUnits_length (by decide) (by omega)
  have hv := digitUnits_lt (n - 1).natAbs
  have zeros {m u : Nat} (h : u ∈ List.replicate m 0x30) : u < 65536 := by rw [List.eq_of_mem_replicate h]; decide
  unfold digitsText
  simp only
  split
  · next small =>
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at small
    split
    · next whole =>
      rw [decide_eq_true_eq] at whole
      refine ⟨by rw [List.length_append, List.length_replicate]; omega, fun u h => ?_⟩
      exact (List.mem_append.1 h).elim (hu u) zeros
    · split
      · refine ⟨by simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega, fun u h => ?_⟩
        rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · exact hu u (List.mem_of_mem_take h)
          · rw [List.mem_singleton.1 h]; decide
        · exact hu u (List.mem_of_mem_drop h)
      · refine ⟨by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega, fun u h => ?_⟩
        rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
          · exact zeros h
        · exact hu u h
  · have hsign : (if n < 0 then 0x2D else 0x2B) < 65536 := by split <;> decide
    generalize (if n < 0 then 0x2D else 0x2B) = sign at hsign ⊢
    split
    · refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun u h => ?_⟩
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact hu u h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · exact hv u h
    · refine ⟨by simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega, fun u h => ?_⟩
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · rcases List.mem_append.1 h with h | h
            · exact hu u (List.mem_of_mem_take h)
            · rw [List.mem_singleton.1 h]; decide
          · exact hu u (List.mem_of_mem_drop h)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · exact hv u h

/-! ## How many digits there are, and where the point is -/

section
set_option exponentiation.threshold 2100

theorem ofUnits_nonneg (A : Nat) : 0 ≤ ofUnits false A := Rat.mul_nonneg (Rat.intCast_nonneg.2 (Int.natCast_nonneg _)) (Rat.le_of_lt unit_pos)

/-- 55 digits are enough for a finite Number above 0. -/
theorem some_digits {q : Rat} (hf : IsFinite q) (hq : 0 < q) : ∃ n s, Digits (.real q) 10 n 55 s := by
  rcases hf with rfl | ⟨m, hm⟩
  · exact absurd hq (by decide)
  · obtain ⟨pos, neg, e, h, rfl⟩ := hasSignificand_iff.1 hm
    obtain ⟨m, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    cases neg with
    | true =>
      rw [valueOf_eq, ofUnits_true] at hq
      have := ofUnits_nonneg ((m + 1) * 2 ^ e)
      grind
    | false =>
      obtain ⟨low, high⟩ := scale_spec (b := 10) (by decide) (Nat.mul_pos pos (Nat.two_pow_pos e)) (Nat.two_pow_pos 1074 : 0 < one)
      have := enough_digits h pos (by decide) low high
      rwa [view_succ] at this

/-- What rounds to a finite Number above 0 is below 2^1024, and above 2^-1076. -/
theorem size_of_rounded {x q : Rat} (h : NumberValueFor x (.real q)) (hq : 0 < q) (hx : 0 < x) : x < 2 ^ 1024 ∧ unit < 4 * x := by
  obtain ⟨p, hp, h⟩ := h
  split at h
  · cases h
  next top =>
  split at h
  · cases h
  split at h
  · cases h
  cases h
  obtain ⟨neg, A, hA, he⟩ := candidate_iff.1 hp.candidate
  have := ofUnits_nonneg A
  cases neg with
  | true => rw [ofUnits_true] at he; grind
  | false =>
    have small : q < 2 ^ 1024 := by
      rcases hA with ⟨m, e, hc, rfl⟩ | rfl
      · rw [he, two_pow_1024]
        exact (Rat.mul_lt_mul_right unit_pos).2 (Rat.natCast_lt_natCast.2 (finite_lt hc))
      · exact absurd (he.trans two_pow_1024.symm) top
    have large : unit ≤ q := by
      rcases Nat.eq_zero_or_pos A with rfl | hA
      · rw [he, ofUnits_zero] at hq; exact absurd hq (by decide)
      · have := (natCast_mul_le unit_pos).2 (show 1 ≤ A from hA)
        rw [he]
        rwa [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at this
    have far := abs_cases (x - q)
    constructor
    · have near := hp.closest _ (.inr (.inl rfl))
      have := abs_cases (x - 2 ^ 1024)
      generalize (2 : Rat) ^ 1024 = t at *
      grind
    · have near := hp.closest _ (.inl (.inl rfl))
      have := abs_cases (x - 0)
      have := unit_pos
      grind

/-- The digits of a finite Number above 0 are not far from its point. -/
theorem point_near {q : Rat} {n : Int} {k s : Nat} (hq : 0 < q) (h : Digits (.real q) 10 n k s) : -323 ≤ n ∧ n ≤ 309 := by
  obtain ⟨hk, h1, h2, h3⟩ := h
  have hb : 2 ≤ 10 := by decide
  have hp := pw_pos hb (n - k)
  have low : ((10 : Nat) : Rat) ^ (n - 1) ≤ (s : Rat) * ((10 : Nat) : Rat) ^ (n - k) := by
    have : ((10 : Nat) : Rat) ^ (n - 1) = ((10 ^ (k - 1) : Nat) : Rat) * ((10 : Nat) : Rat) ^ (n - k) := by rw [← pw_nat, ← pw_add hb]; congr 1; omega
    rw [this]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h1) (Rat.le_of_lt hp)
  have high : (s : Rat) * ((10 : Nat) : Rat) ^ (n - k) < ((10 : Nat) : Rat) ^ n := by
    have : ((10 : Nat) : Rat) ^ n = ((10 ^ k : Nat) : Rat) * ((10 : Nat) : Rat) ^ (n - k) := by rw [← pw_nat, ← pw_add hb]; congr 1; omega
    rw [this, Rat.mul_lt_mul_right hp]
    exact Rat.natCast_lt_natCast.2 h2
  obtain ⟨top, bottom⟩ := size_of_rounded h3 hq (Std.lt_of_lt_of_le (pw_pos hb _) low)
  constructor
  · have least : 4 * ((10 : Nat) : Rat) ^ (-324 : Int) < unit := by decide +kernel
    have := lt_of_pw_lt hb (show ((10 : Nat) : Rat) ^ (-324 : Int) < ((10 : Nat) : Rat) ^ n by grind)
    omega
  · have most : (2 : Rat) ^ 1024 < ((10 : Nat) : Rat) ^ (309 : Int) := by decide +kernel
    have := lt_of_pw_lt hb (show ((10 : Nat) : Rat) ^ (n - 1) < ((10 : Nat) : Rat) ^ (309 : Int) by grind)
    omega
end

/-! ## The text of a Number -/

/-- A Number above 0. -/
def IsAbove (x : M.Number) : Prop := M.numView x = .posInf ∨ ∃ q, M.numView x = .real q ∧ 0 < q

/-- What the steps ask of it. -/
theorem IsAbove.asks {x : M.Number} (h : IsAbove x) : M.numIs x M.numNaN = false ∧ isZero x = false ∧ M.numLt x M.numNegZero = false := by
  unfold isZero
  rcases h with h | ⟨q, h, hq⟩
  · rw [numIs_of_view h M.laws.numView_nan, numIs_of_view h view_zero, numIs_of_view h M.laws.numView_negZero, numLt_of_view h M.laws.numView_negZero (b := false) ⟨nofun, nofun⟩]
    exact ⟨rfl, rfl, rfl⟩
  · have ne : q ≠ 0 := by rintro rfl; exact absurd hq (by decide)
    rw [numIs_of_view h M.laws.numView_nan, numIs_of_view h view_zero, numIs_of_view h M.laws.numView_negZero,
      numLt_of_view h M.laws.numView_negZero (b := false) ⟨fun (less : q < 0) => absurd (Std.lt_trans hq less) (by decide), nofun⟩]
    exact ⟨rfl, by simp [ne], rfl⟩

/-- A Number that is neither *NaN* nor a zero is above 0, or it is below 0 and its negation above. -/
theorem above_or_below {x : M.Number} (hn : M.numIs x M.numNaN = false) (hz : isZero x = false) :
    IsAbove x ∨ (M.numLt x M.numNegZero = true ∧ IsAbove (M.numNeg x)) := by
  have neg := M.laws.numView_neg x
  generalize h : M.numView x = v at neg
  unfold isZero at hz
  rw [numIs_of_view h M.laws.numView_nan] at hn
  rw [numIs_of_view h view_zero, numIs_of_view h M.laws.numView_negZero] at hz
  cases v with
  | nan => cases hn
  | negZero => cases hz
  | posInf => exact .inl (.inl h)
  | negInf => exact .inr ⟨numLt_of_view h M.laws.numView_negZero ⟨fun _ => rfl, fun _ => nofun⟩, .inl neg⟩
  | real q =>
    have ne : q ≠ 0 := by rintro rfl; cases hz
    rcases Rat.le_total (a := q) (b := 0) with le | le
    · refine .inr ⟨numLt_of_view h M.laws.numView_negZero ⟨fun _ => rfl, fun _ => show q < 0 by grind⟩, .inr ⟨-q, neg.trans (ite_eq_right ne), by grind⟩⟩
    · exact .inl (.inr ⟨q, h, by grind⟩)

/-- The code units of the text of a Number above 0. -/
def aboveUnits (x : M.Number) : List Nat :=
  match M.numIs x (M.numOf .posInf) with
  | true => (u%"Infinity").units
  | false => digitsText (M.numDigits x 10)

theorem numberUnits_eq (x : M.Number) : numberUnits x = match M.numIs x M.numNaN, isZero x, M.numLt x M.numNegZero with
  | true, _, _ => (u%"NaN").units
  | false, true, _ => (u%"0").units
  | false, false, true => 0x2D :: aboveUnits (M.numNeg x)
  | false, false, false => aboveUnits x := rfl

/-- The digits of a finite Number above 0: there are few, and the point is near. -/
theorem numDigits_few {x : M.Number} {q : Rat} (h : M.numView x = .real q) (hq : 0 < q) :
    (1 ≤ (M.numDigits x 10).2.1 ∧ (M.numDigits x 10).2.1 ≤ 55) ∧ (M.numDigits x 10).2.2 < 10 ^ (M.numDigits x 10).2.1 ∧ (-323 ≤ (M.numDigits x 10).1 ∧ (M.numDigits x 10).1 ≤ 309) := by
  obtain ⟨digits, least⟩ := M.laws.numDigits_shortest x q 10 h hq (by decide)
  rw [h] at digits least
  obtain ⟨n, s, some⟩ := some_digits (M.laws.numView_finite x q h) hq
  exact ⟨⟨digits.1, least _ _ _ some⟩, digits.2.2.1, point_near hq digits⟩

theorem aboveUnits_short {x : M.Number} (h : IsAbove x) : (aboveUnits x).length ≤ 62 ∧ ∀ u ∈ aboveUnits x, u < 65536 := by
  unfold aboveUnits
  split
  · exact ⟨by rw [Utf16.length_units]; decide, Utf16.units_lt _⟩
  · next notInf =>
    rcases h with h | ⟨q, h, hq⟩
    · rw [numIs_of_view h M.laws.numView_of_inf.1] at notInf; cases notInf
    · obtain ⟨hk, hs, hn⟩ := numDigits_few h hq
      exact digitsText_short hk hs hn

/-- The text of a Number has 63 code units at most. -/
theorem numberUnits_length (x : M.Number) : (numberUnits x).length ≤ 63 ∧ ∀ u ∈ numberUnits x, u < 65536 := by
  rw [numberUnits_eq]
  split
  · exact ⟨by rw [Utf16.length_units]; decide, Utf16.units_lt _⟩
  · exact ⟨by rw [Utf16.length_units]; decide, Utf16.units_lt _⟩
  · next nan zero below =>
    rcases above_or_below nan zero with h | ⟨_, h⟩
    · rw [h.asks.2.2] at below; cases below
    · obtain ⟨hl, hu⟩ := aboveUnits_short h
      refine ⟨Nat.succ_le_succ hl, fun u h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · decide
      · exact hu u h
  · next nan zero above =>
    rcases above_or_below nan zero with h | ⟨h, _⟩
    · obtain ⟨hl, hu⟩ := aboveUnits_short h
      exact ⟨Nat.le_succ_of_le hl, hu⟩
    · rw [h] at above; cases above

/-- spec 025 FR5 (§6.1.6.1.20): the text of a Number is short, and made of code units. -/
theorem numberUnits_short (x : M.Number) : (numberUnits x).length ≤ 100 ∧ ∀ u ∈ numberUnits x, u < 65536 :=
  ⟨Nat.le_trans (numberUnits_length x).1 (by decide), (numberUnits_length x).2⟩

/-! ## Decimal digits of a whole number -/

theorem two_pow_le_ten (k : Nat) : 2 ^ k ≤ 10 ^ k := Nat.pow_le_pow_left (by decide) k

theorem digit_fuel {n : Nat} (_h : 0 < n) : n < 10 ^ (log2 n + 1) := by
  rw [log2_eq]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (two_pow_le_ten _)

theorem digitsOf_succ {fuel n : Nat} {acc : List Nat} (h : n ≠ 0) :
    Prim.digitsOf 10 (fuel + 1) n acc = Prim.digitsOf 10 fuel (n / 10) (n % 10 :: acc) := by
  cases n with
  | zero => cases h rfl
  | succ _ => rfl

theorem digitsOf_same_fuel : ∀ {fuel fuel' n : Nat} {acc : List Nat}, n < 10 ^ fuel → fuel ≤ fuel' →
    Prim.digitsOf 10 fuel' n acc = Prim.digitsOf 10 fuel n acc
  | 0, fuel', n, _, h, _ => by
    have : n = 0 := by rw [Nat.pow_zero] at h; omega
    subst this
    cases fuel' <;> rfl
  | _ + 1, 0, _, _, _, hle => by omega
  | fuel + 1, fuel' + 1, n, acc, h, hle => by
    cases n with
    | zero => rfl
    | succ n =>
      rw [digitsOf_succ (by omega), digitsOf_succ (by omega)]
      exact digitsOf_same_fuel (Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ, Nat.mul_comm] at h)) (by omega)

theorem digitsOf_acc : ∀ (fuel n : Nat) (acc : List Nat), Prim.digitsOf 10 fuel n acc = Prim.digitsOf 10 fuel n [] ++ acc
  | 0, _, _ => by simp [Prim.digitsOf]
  | _ + 1, 0, _ => by simp [Prim.digitsOf]
  | fuel + 1, n + 1, acc => by
    rw [digitsOf_succ (n := n + 1) (by omega), digitsOf_succ (n := n + 1) (acc := []) (by omega),
      digitsOf_acc fuel ((n + 1) / 10) ((n + 1) % 10 :: acc), digitsOf_acc fuel ((n + 1) / 10) [(n + 1) % 10]]
    simp

theorem digitsOf_ne_nil {fuel n : Nat} (hn : 0 < n) (hf : 0 < fuel) : Prim.digitsOf 10 fuel n [] ≠ [] := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digitsOf_succ (by omega), digitsOf_acc]
      simp

theorem foldl_digits_from (acc : Nat) : ∀ ds : List Nat,
    ds.foldl (fun m d => 10 * m + d) acc = acc * 10 ^ ds.length + ds.foldl (fun m d => 10 * m + d) 0
  | [] => by simp
  | d :: ds => by
    simp only [List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [foldl_digits_from (10 * acc + d) ds, foldl_digits_from d ds]
    simp [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.pow_succ]

/-- The number that decimal digits spell. -/
def digitsFold (ds : List Nat) : Nat := ds.foldl (fun m d => 10 * m + d) 0

theorem digitsFold_cons (d : Nat) (ds : List Nat) : digitsFold (d :: ds) = d * 10 ^ ds.length + digitsFold ds := by
  unfold digitsFold
  simpa using foldl_digits_from d ds

theorem digitsFold_of : ∀ (fuel n : Nat) (acc : List Nat), n < 10 ^ fuel →
    digitsFold (Prim.digitsOf 10 fuel n acc) = n * 10 ^ acc.length + digitsFold acc
  | 0, n, acc, h => by
    have : n = 0 := by rw [Nat.pow_zero] at h; omega
    subst this
    simp [Prim.digitsOf, digitsFold]
  | _ + 1, 0, _, _ => by simp [Prim.digitsOf, digitsFold]
  | fuel + 1, n + 1, acc, h => by
    rw [digitsOf_succ (by omega)]
    have less : (n + 1) / 10 < 10 ^ fuel := Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ, Nat.mul_comm] at h)
    rw [digitsFold_of fuel _ _ less, List.length_cons, digitsFold_cons]
    have split := Nat.div_add_mod (n + 1) 10
    have eq : (n + 1) / 10 * 10 ^ (acc.length + 1) + (n + 1) % 10 * 10 ^ acc.length = (n + 1) * 10 ^ acc.length := by
      simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]
      rw [← Nat.mul_assoc, ← Nat.add_mul, split]
    omega

theorem digitUnit_small {d : Nat} (h : d < 10) : Prim.digitUnit d = 0x30 + d := by
  unfold Prim.digitUnit
  have hb : Nat.blt d 10 = true := by
    cases h' : Nat.blt d 10
    · have : ¬ d < 10 := fun hd => by
        have : Nat.blt d 10 = true := (Iff.of_eq Nat.blt_eq).2 hd
        rw [h'] at this
        cases this
      exact absurd h this
    · rfl
  rw [hb]

theorem unitsFold_map (acc : Nat) : ∀ (ds : List Nat), (∀ d ∈ ds, d < 10) →
    List.foldl (fun m u => 10 * m + (u - 0x30)) acc (ds.map Prim.digitUnit) = List.foldl (fun m d => 10 * m + d) acc ds
  | [], _ => rfl
  | d :: ds, h => by
    have hd : d < 10 := h d List.mem_cons_self
    have hu : Prim.digitUnit d = 0x30 + d := digitUnit_small hd
    simp only [List.map_cons, List.foldl_cons, hu, Nat.add_sub_cancel_left]
    exact unitsFold_map _ ds fun e he => h e (List.mem_cons_of_mem _ he)

theorem digitUnits_digits_lt {n : Nat} : ∀ d ∈ Prim.digitsOf 10 (log2 n + 1) n [], d < 10 :=
  digitsOf_lt (by decide) _ _ [] fun _ h => nomatch h

theorem digitUnits_fold (n : Nat) : (Prim.digitUnits 10 n).foldl (fun m u => 10 * m + (u - 0x30)) 0 = n := by
  unfold Prim.digitUnits
  split
  · rfl
  · next n =>
    rw [unitsFold_map 0 _ digitUnits_digits_lt]
    simpa [digitsFold] using digitsFold_of (log2 (n + 1) + 1) (n + 1) [] (digit_fuel (by omega))

theorem digitUnits_pos (n : Nat) : 0 < (Prim.digitUnits 10 n).length := by
  unfold Prim.digitUnits
  split
  · decide
  · next n =>
    rw [List.length_map]
    exact List.length_pos_iff.2 (digitsOf_ne_nil (by omega) (by omega))

theorem digitUnits_succ (n : Nat) :
    Prim.digitUnits 10 (n + 1) = (Prim.digitsOf 10 (log2 (n + 1) + 1) (n + 1) []).map Prim.digitUnit := rfl

theorem digitUnits_small {n : Nat} (h : n < 10) : Prim.digitUnits 10 n = [0x30 + n] := by
  cases n with
  | zero => rfl
  | succ n =>
    have hn : n + 1 ≠ 0 := by omega
    rw [digitUnits_succ, digitsOf_succ hn, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    have hu : Prim.digitUnit (n + 1) = 0x30 + (n + 1) := digitUnit_small h
    cases log2 (n + 1) <;> simp [Prim.digitsOf, hu]

theorem digitUnits_div {n : Nat} (h : 10 ≤ n) : Prim.digitUnits 10 n = Prim.digitUnits 10 (n / 10) ++ [0x30 + n % 10] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd : 0 < (m + 1) / 10 := Nat.div_pos h (by decide)
  obtain ⟨k, hk⟩ : ∃ k, (m + 1) / 10 = k + 1 := ⟨(m + 1) / 10 - 1, by omega⟩
  rw [digitUnits_succ, digitsOf_succ (n := m + 1) (by omega), hk]
  have fuel : k + 1 < 10 ^ (log2 (k + 1) + 1) := digit_fuel (by omega)
  have more : log2 (k + 1) + 1 ≤ log2 (m + 1) := by
    rw [log2_eq, log2_eq, ← hk]
    have half : (m + 1) / 10 ≤ (m + 1) / 2 := Nat.div_le_div_left (by decide) (by decide)
    have h2 : 2 ≤ m + 1 := by omega
    have le : Nat.log2 ((m + 1) / 10) ≤ Nat.log2 ((m + 1) / 2) := by
      by_cases hz : (m + 1) / 10 = 0
      · rw [hz, Nat.log2_zero]; exact Nat.zero_le _
      · exact (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le hz) half)
    have eq : Nat.log2 (m + 1) = Nat.log2 ((m + 1) / 2) + 1 := by
      rw [Nat.log2_def, ite_eq_left h2]
    omega
  rw [digitsOf_same_fuel (n := k + 1) (acc := [(m + 1) % 10]) (by simpa [hk] using fuel) more, digitsOf_acc, List.map_append,
    ← digitUnits_succ]
  have hu : Prim.digitUnit ((m + 1) % 10) = 0x30 + (m + 1) % 10 := digitUnit_small (Nat.mod_lt _ (by decide))
  simp [hu]

theorem digitUnits_bounds : ∀ n : Nat, 0 < n →
    10 ^ ((Prim.digitUnits 10 n).length - 1) ≤ n ∧ n < 10 ^ (Prim.digitUnits 10 n).length
  | n, hn => by
    if h : n < 10 then
      have len : (Prim.digitUnits 10 n).length = 1 := by rw [digitUnits_small h]; rfl
      rw [len]
      exact ⟨hn, h⟩
    else
      have h10 : 10 ≤ n := Nat.le_of_not_lt h
      have hd : 0 < n / 10 := Nat.div_pos h10 (by decide)
      obtain ⟨lo, hi⟩ := digitUnits_bounds (n / 10) hd
      have len : (Prim.digitUnits 10 n).length = (Prim.digitUnits 10 (n / 10)).length + 1 := by
        rw [digitUnits_div h10, List.length_append, List.length_singleton]
      rw [len]
      constructor
      · have : (Prim.digitUnits 10 (n / 10)).length + 1 - 1 = (Prim.digitUnits 10 (n / 10)).length := by omega
        rw [this]
        have hlen : 1 ≤ (Prim.digitUnits 10 (n / 10)).length := digitUnits_pos _
        have := Nat.mul_le_mul_left 10 lo
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hlen] at this
        exact Nat.le_trans this (Nat.mul_div_le n 10)
      · have step : n < 10 * (n / 10 + 1) := by
          have := Nat.div_add_mod n 10
          have := Nat.mod_lt n (by decide : 0 < 10)
          omega
        have up : n / 10 + 1 ≤ 10 ^ (Prim.digitUnits 10 (n / 10)).length := Nat.succ_le_of_lt hi
        have := Nat.mul_le_mul_left 10 up
        rw [← Nat.pow_succ'] at this
        exact Nat.lt_of_lt_of_le step this
termination_by n => n
decreasing_by exact Nat.div_lt_self hn (by decide)

theorem digitUnits_mul10 {n : Nat} (h : 0 < n) : Prim.digitUnits 10 (n * 10) = Prim.digitUnits 10 n ++ [0x30] := by
  rw [digitUnits_div (Nat.le_mul_of_pos_left 10 h), Nat.mul_div_cancel n (by decide), Nat.mul_mod_left]

theorem digitUnits_mul_pow {s : Nat} (hs : 0 < s) : ∀ m, Prim.digitUnits 10 (s * 10 ^ m) = Prim.digitUnits 10 s ++ List.replicate m 0x30
  | 0 => by simp
  | m + 1 => by
    rw [Nat.pow_succ, ← Nat.mul_assoc, digitUnits_mul10 (Nat.mul_pos hs (Nat.pow_pos (by decide : 0 < 10))), digitUnits_mul_pow hs m,
      List.replicate_succ', List.append_assoc]

set_option exponentiation.threshold 2100 in
theorem digitUnits_few {n : Nat} (h : n < 2 ^ 53) : (Prim.digitUnits 10 n).length ≤ 16 := by
  cases n with
  | zero => decide
  | succ n =>
    obtain ⟨lo, _⟩ := digitUnits_bounds (n + 1) (by omega)
    have small : n + 1 < 10 ^ 16 := Nat.lt_of_lt_of_le h (by decide : 2 ^ 53 ≤ 10 ^ 16)
    refine Nat.le_of_not_lt fun hk => Nat.not_lt.2 ?_ small
    have : 16 ≤ (Prim.digitUnits 10 (n + 1)).length - 1 := by omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 10) this) lo

/-! ## Rounding a whole Number -/

set_option exponentiation.threshold 2100

theorem valueFor_nat {M : Model} {n : Nat} (h : n ≤ 2 ^ 53) : NumberValueFor (n : Rat) (.real n) := by
  have hv := view_int (M := M) (n := n) (by simpa using h)
  have := M.laws.numView_of (.int n) n rfl
  rwa [hv] at this

theorem candidate_nat {n : Nat} (h : n ≤ 2 ^ 53) : Candidate (n : Rat) :=
  .inl (isFinite_int (n := n) (by simpa using h))

theorem near_whole {v : Rat} {n : Nat} (h1 : 1 ≤ n) (h53 : n < 2 ^ 53) (hv : NumberValueFor v (.real n)) :
    (n : Rat) - mkRat 1 2 ≤ v ∧ v ≤ (n : Rat) + mkRat 1 2 := by
  obtain ⟨q, hq, hv⟩ := hv
  have big : ((2 ^ 53 : Nat) : Rat) < 2 ^ 1024 := by
    rw [show (2 : Rat) ^ 1024 = ((2 ^ 1024 : Nat) : Rat) from (Rat.natCast_pow 2 1024).symm, Rat.natCast_lt_natCast]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have qn : q = n := by
    by_cases t1 : q = 2 ^ 1024
    · rw [ite_eq_left t1] at hv; cases hv
    · rw [ite_eq_right t1] at hv
      by_cases t2 : q = -2 ^ 1024
      · rw [ite_eq_left t2] at hv; cases hv
      · rw [ite_eq_right t2] at hv
        split at hv
        · cases hv
        · cases hv; rfl
  subst qn
  have below : Candidate ((n : Rat) - 1) := by
    have eq : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
      have hi : (n : Int) - 1 = ↑(n - 1) := by omega
      have hn : (n : Rat) = ((n : Int) : Rat) := rfl
      rw [hn, show (1 : Rat) = ((1 : Int) : Rat) from rfl, ← Rat.intCast_sub, hi]
      rfl
    rw [← eq]
    exact candidate_nat (by omega)
  have above : Candidate ((n : Rat) + 1) := by
    have eq : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [← eq]
    exact candidate_nat (by omega)
  have c1 := hq.closest _ below
  have c2 := hq.closest _ above
  have a0 := abs_cases (v - n)
  have a1 := abs_cases (v - ((n : Rat) - 1))
  have a2 := abs_cases (v - ((n : Rat) + 1))
  have half : (0 : Rat) < mkRat 1 2 := by decide +kernel
  have two : mkRat 1 2 + mkRat 1 2 = 1 := by decide +kernel
  constructor <;> grind

theorem tenths_not_one {s : Nat} (h5 : 5 ≤ s) (h9 : s ≤ 9) : ¬ NumberValueFor ((s : Rat) / 10) (.real 1) := by
  intro hv
  have eq := numberValueFor_unique hv (round_correct ((s : Rat) / 10))
  have : s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> exact absurd eq (by decide +kernel)

theorem scaled_bounds {k s : Nat} {e : Int} (hk : 1 ≤ k) (hs1 : 10 ^ (k - 1) ≤ s) (hs2 : s < 10 ^ k) :
    ((10 : Nat) : Rat) ^ (e + k - 1) ≤ (s : Rat) * ((10 : Nat) : Rat) ^ e ∧
      (s : Rat) * ((10 : Nat) : Rat) ^ e < ((10 : Nat) : Rat) ^ (e + k) := by
  have hb : 2 ≤ 10 := by decide
  have hp := pw_pos hb e
  constructor
  · have : ((10 : Nat) : Rat) ^ (e + k - 1) = ((10 ^ (k - 1) : Nat) : Rat) * ((10 : Nat) : Rat) ^ e := by
      rw [← pw_nat, ← pw_add hb]; congr 1; omega
    rw [this]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hs1) (Rat.le_of_lt hp)
  · have : ((10 : Nat) : Rat) ^ (e + k) = ((10 ^ k : Nat) : Rat) * ((10 : Nat) : Rat) ^ e := by
      rw [← pw_nat, ← pw_add hb]; congr 1; omega
    rw [this, Rat.mul_lt_mul_right hp]
    exact Rat.natCast_lt_natCast.2 hs2

/-- spec 025 FR5 (§6.1.6.1.20): the text of a Number that is a whole number below 2^53 is its decimal digits. -/
theorem numberUnits_nat {n : Nat} (h : n < 2 ^ 53) : numberUnits (M := M) (M.numOf (.int n)) = Prim.digitUnits 10 n := by
  have view : M.numView (M.numOf (.int n)) = .real n := view_int (by simpa using Nat.le_of_lt h)
  cases n with
  | zero =>
    have view0 : M.numView (M.numOf (.int 0)) = .real 0 := by simpa using view
    rw [numberUnits_eq]
    have nan : M.numIs (M.numOf (.int 0)) M.numNaN = false := by rw [numIs_of_view view0 M.laws.numView_nan]; rfl
    have zero : isZero (M.numOf (.int 0)) = true := by
      unfold isZero
      rw [numIs_of_view view0 view_zero, numIs_of_view view0 M.laws.numView_negZero]
      rfl
    simp [nan, zero]
    rfl
  | succ n =>
    let N := n + 1
    have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
    have viewN : M.numView (M.numOf (.int N)) = .real N := view
    have above : IsAbove (M.numOf (.int N)) := .inr ⟨N, viewN, by exact_mod_cast (Nat.succ_pos n)⟩
    obtain ⟨nan, zero, below⟩ := above.asks
    have inf : M.numIs (M.numOf (.int N)) (M.numOf .posInf) = false := by
      rw [numIs_of_view viewN M.laws.numView_of_inf.1]; rfl
    rw [numberUnits_eq, nan, zero, below]
    unfold aboveUnits
    rw [inf]
    obtain ⟨digits, least⟩ := M.laws.numDigits_shortest (M.numOf (.int N)) N 10 viewN (by exact_mod_cast (Nat.succ_pos n)) (by decide)
    rw [viewN] at digits least
    obtain ⟨hk0, hs10, hs20, hval0⟩ := digits
    rcases hdig : M.numDigits (M.numOf (.int N)) 10 with ⟨nExp, k, s⟩
    have hk : 1 ≤ k := by simpa [hdig] using hk0
    have hs1 : 10 ^ (k - 1) ≤ s := by simpa [hdig] using hs10
    have hs2 : s < 10 ^ k := by simpa [hdig] using hs20
    have hval : NumberValueFor ((s : Rat) * ((10 : Nat) : Rat) ^ (nExp - k)) (.real N) := by
      simpa [hdig] using hval0
    have leastK : ∀ (n' : Int) (k' s' : Nat), Digits (.real N) 10 n' k' s' → k ≤ k' := by
      intro n' k' s' hd
      simpa [hdig] using least n' k' s' hd
    let dlen := (Prim.digitUnits 10 N).length
    obtain ⟨lo, hi⟩ := digitUnits_bounds N (by omega)
    have dpos : 1 ≤ dlen := digitUnits_pos N
    have canon : Digits (.real N) 10 dlen dlen N := by
      refine ⟨dpos, lo, hi, ?_⟩
      have hz : ((N : Rat) * ((10 : Nat) : Rat) ^ ((dlen : Int) - dlen)) = N := by
        rw [Int.sub_self]; simp
      rw [hz]
      exact valueFor_nat (M := M) (Nat.le_of_lt h)
    have kle : k ≤ dlen := leastK dlen dlen N canon
    have few : dlen ≤ 16 := digitUnits_few h
    obtain ⟨nearLo, nearHi⟩ := near_whole (n := N) hN h hval
    obtain ⟨scLo, scHi⟩ := scaled_bounds (e := nExp - k) hk hs1 hs2
    have hb : 2 ≤ 10 := by decide
    have half_lt_one : mkRat 1 2 < (1 : Rat) := by decide +kernel
    have nEq : nExp = dlen := by
      rcases Int.lt_trichotomy nExp dlen with hlt | heq | hgt
      · have hle : nExp ≤ (dlen : Int) - 1 := by omega
        have vlt : (s : Rat) * ((10 : Nat) : Rat) ^ (nExp - k) < ((10 : Nat) : Rat) ^ nExp := by
          have := scHi; rwa [show nExp - ↑k + ↑k = nExp from by omega] at this
        have vlow : ((10 : Nat) : Rat) ^ (nExp - 1) ≤ (s : Rat) * ((10 : Nat) : Rat) ^ (nExp - k) := by
          have := scLo; rwa [show nExp - ↑k + ↑k - 1 = nExp - 1 from by omega] at this
        by_cases hp : 10 ^ (dlen - 1) < N
        · have powle : ((10 : Nat) : Rat) ^ nExp ≤ ((10 ^ (dlen - 1) : Nat) : Rat) := by
            have : nExp ≤ ((dlen - 1 : Nat) : Int) := by omega
            have := pw_le hb this
            rwa [pw_nat] at this
          have vsmall : (s : Rat) * ((10 : Nat) : Rat) ^ (nExp - k) < (N : Rat) - 1 := by
            have hp1 : ((10 ^ (dlen - 1) : Nat) : Rat) + 1 ≤ (N : Rat) := by
              have := Rat.natCast_le_natCast.2 (Nat.succ_le_of_lt hp)
              rw [Nat.succ_eq_add_one] at this
              have hcast : (((10 ^ (dlen - 1) + 1 : Nat) : Rat)) =
                  ((10 ^ (dlen - 1) : Nat) : Rat) + 1 := by
                rw [Rat.natCast_add]; rfl
              rwa [hcast] at this
            have : ((10 ^ (dlen - 1) : Nat) : Rat) ≤ (N : Rat) - 1 := (Rat.le_sub_iff).2 hp1
            exact Std.lt_of_lt_of_le (Std.lt_of_lt_of_le vlt powle) this
          have gap : (N : Rat) - 1 < (N : Rat) - mkRat 1 2 := by
            have : (N : Rat) - 1 + mkRat 1 2 < (N : Rat) - 1 + 1 := (Rat.add_lt_add_left).2 half_lt_one
            rw [Rat.sub_add_cancel] at this
            exact (Rat.lt_sub_right_iff_add_lt).2 this
          exact absurd nearLo (Rat.not_le.2 (Std.lt_trans vsmall gap))
        · have powN : N = 10 ^ (dlen - 1) := Nat.le_antisymm (Nat.le_of_not_gt hp) lo
          have k1 : k = 1 := by
            have strip : Digits (.real N) 10 dlen 1 1 := by
              refine ⟨by decide, by decide, by decide, ?_⟩
              have eq : (↑(1 : Nat) : Rat) * ((10 : Nat) : Rat) ^ ((dlen : Int) - ↑(1 : Nat)) = N := by
                rw [powN, show (dlen : Int) - ↑(1 : Nat) = ((dlen - 1 : Nat) : Int) from by omega, pw_nat]
                simp
              change NumberValueFor ((↑(1 : Nat) : Rat) * ((10 : Nat) : Rat) ^ ((dlen : Int) - ↑(1 : Nat))) (.real N)
              rw [eq]
              exact valueFor_nat (M := M) (Nat.le_of_lt h)
            exact Nat.le_antisymm (leastK dlen 1 1 strip) hk
          have hs : s < 10 := by
            have hs' := hs2
            rw [k1] at hs'
            exact Nat.lt_of_lt_of_eq hs' (Nat.pow_one 10)
          have hs0 : 1 ≤ s := by
            have hs' := hs1
            rw [k1] at hs'
            exact hs'
          by_cases hd1 : dlen = 1
          · have N1 : N = 1 := by rw [powN, hd1]
            have nle : nExp ≤ 0 := by omega
            rcases Int.lt_or_eq_of_le nle with hneg | hz
            · have : nExp ≤ -1 := by omega
              have vsmall : (s : Rat) * ((10 : Nat) : Rat) ^ (nExp - k) < mkRat 1 10 := by
                have := pw_le hb this
                have tenth : ((10 : Nat) : Rat) ^ (-1 : Int) = mkRat 1 10 := by decide +kernel
                exact Std.lt_of_lt_of_le vlt (tenth ▸ this)
              have near1 : mkRat 1 2 ≤ (s : Rat) * ((10 : Nat) : Rat) ^ (nExp - k) := by
                have hnear := nearLo
                rw [N1] at hnear
                have hone : (1 : Rat) - mkRat 1 2 = mkRat 1 2 := by decide +kernel
                have hnear' : (1 : Rat) - mkRat 1 2 ≤ (s : Rat) * ((10 : Nat) : Rat) ^ (nExp - k) := by
                  simpa using hnear
                rwa [hone] at hnear'
              have : mkRat 1 2 < mkRat 1 10 := Std.lt_of_le_of_lt near1 vsmall
              exact absurd this (by decide +kernel)
            · subst hz
              have hv : (s : Rat) * ((10 : Nat) : Rat) ^ ((0 : Int) - k) = (s : Rat) / 10 := by
                rw [k1, show (0 : Int) - ↑(1 : Nat) = (-1 : Int) from rfl, Rat.zpow_neg, Rat.zpow_one]
                rw [show ((10 : Nat) : Rat) = 10 from rfl, ← Rat.div_def]
              have half : (1 : Rat) / 2 ≤ (s : Rat) / 10 := by
                have hnear := nearLo
                rw [N1, hv] at hnear
                have hone : (1 : Rat) - mkRat 1 2 = mkRat 1 2 := by decide +kernel
                have hnear' : (1 : Rat) - mkRat 1 2 ≤ (s : Rat) / 10 := by simpa using hnear
                rw [hone] at hnear'
                have hmk : mkRat 1 2 = (1 : Rat) / 2 := by decide +kernel
                rwa [hmk] at hnear'
              have hs5 : 5 ≤ s := by
                have : (5 : Rat) ≤ s := by
                  have mul := Rat.mul_le_mul_of_nonneg_right half (by decide : (0 : Rat) ≤ 10)
                  have left : (1 : Rat) / 2 * 10 = 5 := by decide +kernel
                  have right : (s : Rat) / 10 * 10 = s := Rat.div_mul_cancel (by decide : (10 : Rat) ≠ 0)
                  rwa [left, right] at mul
                exact_mod_cast this
              have := hval
              rw [hv, N1] at this
              exact absurd this (tenths_not_one hs5 (Nat.le_of_lt_succ hs))
          · have nle : nExp ≤ (dlen : Int) - 1 := hle
            have d2 : 2 ≤ dlen := by omega
            have vmax : (s : Rat) * ((10 : Nat) : Rat) ^ (nExp - k) ≤ 9 * ((10 : Nat) : Rat) ^ ((dlen : Int) - 2) := by
              rw [k1]
              have hs9 : (s : Rat) ≤ 9 := Rat.natCast_le_natCast.2 (Nat.le_of_lt_succ hs)
              have exp : nExp - 1 ≤ (dlen : Int) - 2 := by omega
              have p : ((10 : Nat) : Rat) ^ (nExp - 1) ≤ ((10 : Nat) : Rat) ^ ((dlen : Int) - 2) := pw_le hb exp
              have hp0 : 0 ≤ ((10 : Nat) : Rat) ^ (nExp - 1) := Rat.le_of_lt (pw_pos hb _)
              have left : (s : Rat) * ((10 : Nat) : Rat) ^ (nExp - 1) ≤ 9 * ((10 : Nat) : Rat) ^ (nExp - 1) :=
                Rat.mul_le_mul_of_nonneg_right hs9 hp0
              have right : 9 * ((10 : Nat) : Rat) ^ (nExp - 1) ≤ 9 * ((10 : Nat) : Rat) ^ ((dlen : Int) - 2) :=
                Rat.mul_le_mul_of_nonneg_left p (by decide)
              exact Rat.le_trans left right
            have far : 9 * ((10 : Nat) : Rat) ^ ((dlen : Int) - 2) < (N : Rat) - mkRat 1 2 := by
              have t1 : (1 : Rat) ≤ ((10 ^ (dlen - 2) : Nat) : Rat) := by
                exact_mod_cast Nat.one_le_pow (dlen - 2) 10 (by decide)
              have Nrat : (N : Rat) = 10 * ((10 ^ (dlen - 2) : Nat) : Rat) := by
                rw [powN, show dlen - 1 = dlen - 2 + 1 from by omega, Nat.pow_succ, Nat.mul_comm, Rat.natCast_mul]
                rfl
              have ht : mkRat 1 2 < ((10 ^ (dlen - 2) : Nat) : Rat) := Std.lt_of_lt_of_le half_lt_one t1
              have sum : 9 * ((10 ^ (dlen - 2) : Nat) : Rat) + mkRat 1 2 <
                  10 * ((10 ^ (dlen - 2) : Nat) : Rat) := by
                have : 9 * ((10 ^ (dlen - 2) : Nat) : Rat) + mkRat 1 2 <
                    9 * ((10 ^ (dlen - 2) : Nat) : Rat) + ((10 ^ (dlen - 2) : Nat) : Rat) :=
                  (Rat.add_lt_add_left).2 ht
                have ten : 9 * ((10 ^ (dlen - 2) : Nat) : Rat) + ((10 ^ (dlen - 2) : Nat) : Rat) =
                    10 * ((10 ^ (dlen - 2) : Nat) : Rat) := by
                  have h := (Rat.add_mul (9 : Rat) 1 ((10 ^ (dlen - 2) : Nat) : Rat)).symm
                  rw [Rat.one_mul] at h
                  exact h.trans (by rw [show (9 + 1 : Rat) = 10 from by decide +kernel])
                rwa [ten] at this
              have : 9 * ((10 ^ (dlen - 2) : Nat) : Rat) <
                  10 * ((10 ^ (dlen - 2) : Nat) : Rat) - mkRat 1 2 :=
                (Rat.lt_sub_right_iff_add_lt).2 sum
              rw [Nrat, show ((dlen : Int) - 2) = ((dlen - 2 : Nat) : Int) from by omega, pw_nat]
              exact this
            exact absurd nearLo (Rat.not_le.2 (Std.lt_of_le_of_lt vmax far))
      · exact heq
      · have hge : (dlen : Int) + 1 ≤ nExp := by omega
        have vge : ((10 : Nat) : Rat) ^ (nExp - 1) ≤ (s : Rat) * ((10 : Nat) : Rat) ^ (nExp - k) := by
          have := scLo; rwa [show nExp - ↑k + ↑k - 1 = nExp - 1 from by omega] at this
        have p : ((10 : Nat) : Rat) ^ (dlen : Int) ≤ ((10 : Nat) : Rat) ^ (nExp - 1) :=
          pw_le hb (by omega)
        have big : (N : Rat) + mkRat 1 2 < ((10 : Nat) : Rat) ^ (dlen : Int) := by
          have hN1 : (N : Rat) + 1 ≤ ((10 ^ dlen : Nat) : Rat) := by
            have := Rat.natCast_le_natCast.2 (Nat.succ_le_of_lt hi)
            rw [Nat.succ_eq_add_one] at this
            have hcast : ((N + 1 : Nat) : Rat) = (N : Rat) + 1 := by
              rw [Rat.natCast_add]; rfl
            rwa [hcast] at this
          have hhalf : (N : Rat) + mkRat 1 2 < (N : Rat) + 1 := (Rat.add_lt_add_left).2 half_lt_one
          exact Std.lt_of_lt_of_le hhalf (pw_nat (b := 10) dlen ▸ hN1)
        exact absurd nearHi (Rat.not_le.2 (Std.lt_of_lt_of_le (Std.lt_of_lt_of_le big p) vge))
    have epos : 0 ≤ nExp - k := by omega
    obtain ⟨m, hm⟩ : ∃ m : Nat, nExp - (k : Int) = m := ⟨(nExp - k).toNat, (Int.toNat_of_nonneg epos).symm⟩
    have scaledN : s * 10 ^ m = N := by
      have hvN : NumberValueFor ((s * 10 ^ m : Nat) : Rat) (.real N) := by
        have := hval
        rw [hm, pw_nat] at this
        have hcast : ((s * 10 ^ m : Nat) : Rat) = (s : Rat) * ((10 ^ m : Nat) : Rat) :=
          Rat.natCast_mul s (10 ^ m)
        rwa [hcast]
      obtain ⟨lo', hi'⟩ := near_whole (n := N) hN h hvN
      have hle : s * 10 ^ m ≤ N := by
        have : ((s * 10 ^ m : Nat) : Rat) < (N : Rat) + 1 :=
          Std.lt_of_le_of_lt hi' ((Rat.add_lt_add_left).2 half_lt_one)
        have : s * 10 ^ m < N + 1 := by
          have hlt : ((s * 10 ^ m : Nat) : Rat) < ((N + 1 : Nat) : Rat) := by
            have hcast : ((N + 1 : Nat) : Rat) = (N : Rat) + 1 := by
              rw [Rat.natCast_add]; rfl
            rwa [hcast]
          exact Rat.natCast_lt_natCast.1 hlt
        omega
      have hge : N ≤ s * 10 ^ m := by
        have gap : (N : Rat) - 1 < (N : Rat) - mkRat 1 2 := by
          have : (N : Rat) - 1 + mkRat 1 2 < (N : Rat) - 1 + 1 := (Rat.add_lt_add_left).2 half_lt_one
          rw [Rat.sub_add_cancel] at this
          exact (Rat.lt_sub_right_iff_add_lt).2 this
        have hltv : (N : Rat) - 1 < ((s * 10 ^ m : Nat) : Rat) := Std.lt_of_lt_of_le gap lo'
        have : N < s * 10 ^ m + 1 := by
          have hlt : (N : Rat) < ((s * 10 ^ m : Nat) : Rat) + 1 := (Rat.sub_lt_iff).1 hltv
          have hlt' : ((N : Nat) : Rat) < ((s * 10 ^ m + 1 : Nat) : Rat) := by
            have hcast : ((s * 10 ^ m + 1 : Nat) : Rat) = ((s * 10 ^ m : Nat) : Rat) + 1 := by
              rw [Rat.natCast_add]; rfl
            rwa [hcast]
          exact Rat.natCast_lt_natCast.1 hlt'
        omega
      omega
    have hspos : 0 < s := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 10)) hs1
    have smallN : -5 ≤ nExp ∧ nExp ≤ 21 := by omega
    have kleN : (k : Int) ≤ nExp := by omega
    unfold digitsText
    have dtrue : (decide (-5 ≤ nExp) && decide (nExp ≤ 21)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact smallN
    have ktrue : decide ((k : Int) ≤ nExp) = true := decide_eq_true kleN
    simp [dtrue, ktrue]
    have hrep : nExp.toNat - k = m := by
      have : nExp - (k : Int) = m := hm
      omega
    rw [hrep]
    change Prim.digitUnits 10 s ++ List.replicate m 0x30 = Prim.digitUnits 10 N
    rw [← scaledN]
    exact (digitUnits_mul_pow hspos m).symm

end Facts
