import Facts.Text
import Facts.Steps
import EcmaEngine.Binary64.DigitsCorrect
import Ecma.Digits

/-!
# What Number::toString returns with a radix other than 10

Number::toString (§6.1.6.1.20) with a radix from 2 to 36, other than 10, writes the digits without an exponent. Here is the String it returns for every Number, in every
model whose Strings have room for 1,100 code units, with every host, and for every program that has these steps of ES2026. The text has 1,100 code units at most: the
smallest Number above 0, with the radix 2, is the longest (spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect
open EcmaEngine.StringCorrect (Part Parts)
open EcmaEngine.ShortcutCorrect.Keys (HasKeys isAmong_zeros eval_index)
open EcmaEngine.ShortcutCorrect.Dates (test_is test_compare test_or test_and eval_var evalArgs_one evalArgs_two eval_prim eval_sub eval_neg)
open EcmaEngine.ShortcutCorrect.Numbers (numIs_of_view numLt_of_view view_zero)
open EcmaEngine.Binary64

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref}

/-- The code units of the text of a Number that isn't negative with a radix other than 10, by step 6 of Number::toString (§6.1.6.1.20). -/
def radixText (radix : Nat) : Int × Nat × Nat → List Nat
  | (n, k, s) =>
    let ds := Prim.digitUnits radix s
    if k ≤ n then ds ++ List.replicate (n - k).toNat 0x30
    else if 0 < n then ds.take n.toNat ++ [0x2E] ++ ds.drop n.toNat
    else [0x30, 0x2E] ++ List.replicate (-n).toNat 0x30 ++ ds

/-- The code units of the text of a Number with such a radix. -/
def unitsIn (radix : Nat) (x : M.Number) : List Nat :=
  let positive (x : M.Number) := if M.numIs x (M.numOf .posInf) then (u%"Infinity").units else radixText radix (M.numDigits x radix)
  if M.numIs x M.numNaN then (u%"NaN").units
  else if M.numIs x (M.numOf (.int 0)) || M.numIs x M.numNegZero then (u%"0").units
  else if M.numLt x M.numNegZero then 0x2D :: positive (M.numNeg x)
  else positive x

/-! ## Digits as code units -/

theorem digitsOf_lt_radix {radix : Nat} (hr : 0 < radix) : ∀ (fuel n : Nat) (acc : List Nat), (∀ d ∈ acc, d < radix) → ∀ d ∈ Prim.digitsOf radix fuel n acc, d < radix
  | 0, _, acc, h => by unfold Prim.digitsOf; exact h
  | fuel + 1, n, acc, h => by
    unfold Prim.digitsOf
    split
    · exact h
    · refine digitsOf_lt_radix hr fuel _ _ fun d hd => ?_
      rcases List.mem_cons.1 hd with rfl | hd
      · exact Nat.mod_lt _ hr
      · exact h d hd

/-- A digit of a radix up to 36 is a code unit. -/
theorem digitUnits_radix_lt {radix n : Nat} (h2 : 2 ≤ radix) (h36 : radix ≤ 36) : ∀ u ∈ Prim.digitUnits radix n, u < 65536 := by
  intro u hu
  unfold Prim.digitUnits at hu
  split at hu
  · rw [List.mem_singleton.1 hu]; decide
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hu
    have := digitsOf_lt_radix (by omega) _ _ [] (fun _ h => absurd h List.not_mem_nil) d hd
    unfold Prim.digitUnit
    split <;> omega

/-- A number below `radix^k` has `k` digits at most. -/
theorem digitUnits_radix_length {radix n k : Nat} (hk : 1 ≤ k) (h : n < radix ^ k) : (Prim.digitUnits radix n).length ≤ k := by
  unfold Prim.digitUnits
  split
  · exact hk
  · rw [List.length_map]
    exact digitsOf_length _ _ _ [] h

/-! ## How far two Numbers are -/

set_option exponentiation.threshold 2100

/-- A finite Number above 0 is at least one unit. -/
theorem finite_ge_unit {q : Rat} (hf : IsFinite q) (hq : 0 < q) : unit ≤ q := by
  rcases hf with rfl | ⟨m, hm⟩
  · exact absurd hq (by decide)
  · obtain ⟨pos, neg, e, hc, rfl⟩ := hasSignificand_iff.1 hm
    cases neg with
    | true =>
      rw [valueOf_eq, ofUnits_true] at hq
      have := ofUnits_nonneg (m * 2 ^ e)
      grind
    | false =>
      rw [valueOf_eq]
      have hA : 1 ≤ m * 2 ^ e := Nat.mul_pos pos (Nat.two_pow_pos e)
      have := Rat.natCast_le_natCast.2 hA
      have hu := unit_pos
      have : (1 : Rat) * unit ≤ ((m * 2 ^ e : Nat) : Rat) * unit := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hu)
      rwa [Rat.one_mul] at this

/-- Two different candidates are at least one unit apart, when the first is above 0. -/
theorem candidate_apart {q r : Rat} (hq : Candidate q) (hr : Candidate r) (hne : r ≠ q) (hqp : 0 < q) : unit ≤ (q - r).abs := by
  obtain ⟨negq, A, hA, rfl⟩ := candidate_iff.1 hq
  obtain ⟨negr, B, hB, rfl⟩ := candidate_iff.1 hr
  have hu := unit_pos
  have hqA : ofUnits false A = (A : Rat) * unit := rfl
  cases negq with
  | true =>
    rw [ofUnits_true] at hqp
    have := ofUnits_nonneg A
    grind
  | false =>
    have hApos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with rfl | h
      · rw [ofUnits_zero] at hqp; exact absurd hqp (by decide)
      · exact h
    have hqge : unit ≤ ofUnits false A := by
      have := Rat.natCast_le_natCast.2 (show 1 ≤ A from hApos)
      have : (1 : Rat) * unit ≤ (A : Rat) * unit := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hu)
      rwa [Rat.one_mul, ← hqA] at this
    cases negr with
    | true =>
      have hr0 : ofUnits true B ≤ 0 := by
        rw [ofUnits_true]
        have := ofUnits_nonneg B
        grind
      have : ofUnits false A - ofUnits true B ≥ ofUnits false A := by grind
      have habs : (ofUnits false A - ofUnits true B).abs = ofUnits false A - ofUnits true B := Rat.abs_of_nonneg (by grind)
      rw [habs]
      exact Rat.le_trans hqge this
    | false =>
      have hAB : A ≠ B := fun h => hne (by rw [h])
      have hsub : ofUnits false A - ofUnits false B = ((A : Rat) - (B : Rat)) * unit := by
        rw [hqA, show ofUnits false B = (B : Rat) * unit from rfl]
        grind
      rcases Nat.lt_or_gt_of_ne hAB with hlt | hgt
      · have hle : ofUnits false A - ofUnits false B ≤ 0 := by
          rw [hsub]
          have hdiff : 0 ≤ (B : Rat) - (A : Rat) := by
            have := Rat.natCast_le_natCast.2 (Nat.le_of_lt hlt)
            grind
          have : 0 ≤ ((B : Rat) - (A : Rat)) * unit := Rat.mul_nonneg hdiff (Rat.le_of_lt hu)
          have : ((A : Rat) - (B : Rat)) * unit = -(((B : Rat) - (A : Rat)) * unit) := by grind
          grind
        rw [Rat.abs_of_nonpos hle, hsub]
        have hge : (1 : Rat) ≤ (B : Rat) - (A : Rat) := by
          have := Rat.natCast_le_natCast.2 (Nat.succ_le_of_lt hlt)
          grind
        have : unit ≤ ((B : Rat) - (A : Rat)) * unit := by
          have := Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt hu)
          rwa [Rat.one_mul] at this
        have : -(((A : Rat) - (B : Rat)) * unit) = ((B : Rat) - (A : Rat)) * unit := by grind
        rwa [this]
      · have hle : 0 ≤ ofUnits false A - ofUnits false B := by
          rw [hsub]
          have : 0 ≤ (A : Rat) - (B : Rat) := by
            have := Rat.natCast_le_natCast.2 (Nat.le_of_lt hgt)
            grind
          exact Rat.mul_nonneg this (Rat.le_of_lt hu)
        rw [Rat.abs_of_nonneg hle, hsub]
        have hge : (1 : Rat) ≤ (A : Rat) - (B : Rat) := by
          have := Rat.natCast_le_natCast.2 (Nat.succ_le_of_lt hgt)
          grind
        have := Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt hu)
        rwa [Rat.one_mul] at this

theorem abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  have hx := abs_cases x
  have hy := abs_cases y
  have hxy := abs_cases (x + y)
  grind

/-- What is closer to a finite Number than half a unit rounds to that Number. -/
theorem close_half {q v : Rat} (hf : IsFinite q) (hq : 0 < q) (hnear : 2 * (v - q).abs < unit) : NumberValueFor v (.real q) := by
  have hqc : Candidate q := .inl hf
  have hne2 : q ≠ 2 ^ 1024 ∧ q ≠ -2 ^ 1024 := by
    rcases hf with rfl | ⟨m, hm⟩
    · exact absurd hq (by decide)
    · obtain ⟨_, neg, e, hc, rfl⟩ := hasSignificand_iff.1 hm
      rw [valueOf_eq]
      exact ofUnits_eq_two_pow (finite_lt hc)
  have farther {r : Rat} (hr : Candidate r) (hne : r ≠ q) : (v - q).abs < (v - r).abs := by
    have hap := candidate_apart hqc hr hne hq
    have htri : (q - r).abs ≤ (q - v).abs + (v - r).abs := by
      rw [show q - r = (q - v) + (v - r) by grind]
      exact abs_add_le _ _
    have hcomm : (q - v).abs = (v - q).abs := Rat.abs_sub_comm
    grind
  refine ⟨q, ⟨hqc, fun r hr => ?_, fun r hr hne heq => False.elim (absurd heq.symm (Rat.ne_of_lt (farther hr hne)))⟩, ?_⟩
  · by_cases h : r = q
    · rw [h]; exact Rat.le_refl
    · exact Rat.le_of_lt (farther hr h)
  · rw [ite_eq_right hne2.1, ite_eq_right hne2.2, ite_eq_right]
    intro h; exact absurd hq (by rw [h.1]; decide)

theorem abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  by_cases hx0 : 0 ≤ x
  · rw [Rat.abs_of_nonneg hx0]
    by_cases hy0 : 0 ≤ y
    · rw [Rat.abs_of_nonneg hy0]
      exact Rat.abs_of_nonneg (Rat.mul_nonneg hx0 hy0)
    · have hyneg : y ≤ 0 := Rat.le_of_lt (Rat.not_le.1 hy0)
      rw [Rat.abs_of_nonpos hyneg]
      have hxy : x * y ≤ 0 := by
        have := Rat.mul_le_mul_of_nonneg_left hyneg hx0
        rwa [Rat.mul_zero] at this
      rw [Rat.abs_of_nonpos hxy]
      grind
  · have hxneg : x ≤ 0 := Rat.le_of_lt (Rat.not_le.1 hx0)
    rw [Rat.abs_of_nonpos hxneg]
    by_cases hy0 : 0 ≤ y
    · rw [Rat.abs_of_nonneg hy0]
      have hxy : x * y ≤ 0 := by
        have := Rat.mul_le_mul_of_nonneg_right hxneg hy0
        rwa [Rat.zero_mul] at this
      rw [Rat.abs_of_nonpos hxy]
      grind
    · have hyneg : y ≤ 0 := Rat.le_of_lt (Rat.not_le.1 hy0)
      rw [Rat.abs_of_nonpos hyneg]
      have hxy : 0 ≤ x * y := by
        have hx' : 0 ≤ -x := by grind
        have hy' : 0 ≤ -y := by grind
        have := Rat.mul_nonneg hx' hy'
        grind
      rw [Rat.abs_of_nonneg hxy]
      grind

theorem inv_le_inv {a b : Rat} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := Std.lt_of_lt_of_le ha h
  have hmul : a * (a⁻¹ * b⁻¹) ≤ b * (a⁻¹ * b⁻¹) :=
    Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.2 ha)) (Rat.le_of_lt (Rat.inv_pos.2 hb)))
  have left : a * (a⁻¹ * b⁻¹) = b⁻¹ := by
    rw [← Rat.mul_assoc, Rat.mul_inv_cancel a (Rat.ne_of_gt ha), Rat.one_mul]
  have right : b * (a⁻¹ * b⁻¹) = a⁻¹ := by
    rw [Rat.mul_comm a⁻¹ b⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel b (Rat.ne_of_gt hb), Rat.one_mul]
  rwa [left, right] at hmul

theorem inv_lt_inv {a b : Rat} (ha : 0 < a) (h : a < b) : b⁻¹ < a⁻¹ := by
  have hb : 0 < b := Std.lt_trans ha h
  refine Rat.lt_of_le_of_ne (inv_le_inv ha (Rat.le_of_lt h)) ?_
  intro eq
  have : a = b := by
    calc
      a = a * (b * b⁻¹) := by rw [Rat.mul_inv_cancel b (Rat.ne_of_gt hb), Rat.mul_one]
      _ = a * (b * a⁻¹) := by rw [eq]
      _ = (a * a⁻¹) * b := by grind
      _ = b := by rw [Rat.mul_inv_cancel a (Rat.ne_of_gt ha), Rat.one_mul]
  rw [this] at h
  exact (Rat.lt_irrefl h).elim

theorem zero_candidate : Candidate (0 : Rat) := .inl (.inl rfl)

/-- What rounds to a finite Number above 0 is at most twice that value. -/
theorem rounded_le_twice {v q : Rat} (h : NumberValueFor v (.real q)) (hv : 0 < v) : q ≤ 2 * v := by
  obtain ⟨p, hp, h⟩ := h
  split at h
  · cases h
  next top =>
  split at h
  · cases h
  split at h
  · cases h
  cases h
  have near := hp.closest _ zero_candidate
  have habs : (v - 0).abs = v := by
    rw [show v - 0 = v by grind, Rat.abs_of_nonneg (Rat.le_of_lt hv)]
  have := abs_cases (v - q)
  grind

/-- The nearest integer, with a half rounded away from 0 when the value is above 0. -/
def nearestInt (x : Rat) : Int := (x + (2 : Rat)⁻¹).floor

theorem half_pos : (0 : Rat) < (2 : Rat)⁻¹ := Rat.inv_pos.2 (by decide)

theorem nearestInt_near {x : Rat} (hx : 0 ≤ x) : (((nearestInt x : Int) : Rat) - x).abs ≤ (2 : Rat)⁻¹ ∧ 0 ≤ nearestInt x := by
  have hf := Rat.floor_le (x + (2 : Rat)⁻¹)
  have hg := Rat.lt_floor_add_one (x + (2 : Rat)⁻¹)
  have hhalf := half_pos
  constructor
  · unfold nearestInt
    by_cases h : 0 ≤ ((x + (2 : Rat)⁻¹).floor : Rat) - x
    · rw [Rat.abs_of_nonneg h]; grind
    · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.1 h))]; grind
  · unfold nearestInt
    exact (Rat.le_floor_iff (x := (0 : Int))).2 (by grind)

/-- The whole number nearest `q × radix^1076`. -/
def fineWhole (radix : Nat) (q : Rat) : Nat := (nearestInt (q * (radix : Rat) ^ 1076)).toNat

theorem unit_two_pow : unit = (2 : Rat) ^ (-1074 : Int) := by
  unfold unit
  rw [Rat.zpow_neg, show (1074 : Int) = ((1074 : Nat) : Int) from rfl, Rat.zpow_natCast]
  rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, Rat.natCast_pow]

theorem radix_pow_ge_two {radix : Nat} (hr : 2 ≤ radix) {n : Nat} (hn : 1 ≤ n) : (2 : Rat) ≤ (radix : Rat) ^ n := by
  have h1 : 2 ^ n ≤ radix ^ n := Nat.pow_le_pow_left hr n
  have h2 : (2 : Rat) ^ n ≤ (radix : Rat) ^ n := by
    exact_mod_cast h1
  have h3 : (2 : Rat) ≤ (2 : Rat) ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    have : (2 : Rat) ^ 1 ≤ (2 : Rat) ^ n := by exact_mod_cast this
    rwa [Rat.pow_one] at this
  exact Rat.le_trans h3 h2

theorem fine_pos {radix : Nat} {q : Rat} (hr : 2 ≤ radix) (hf : IsFinite q) (hq : 0 < q) : 0 < fineWhole radix q := by
  have hq1 := finite_ge_unit hf hq
  have hpow : (2 : Rat) ^ 1076 ≤ (radix : Rat) ^ 1076 := by
    exact_mod_cast Nat.pow_le_pow_left hr 1076
  have hu4 : unit * (2 : Rat) ^ 1076 = 4 := by
    rw [unit_two_pow, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
    decide +kernel
  have h4 : (4 : Rat) ≤ q * (radix : Rat) ^ 1076 := by
    have hleft : unit * (2 : Rat) ^ 1076 ≤ q * (2 : Rat) ^ 1076 :=
      Rat.mul_le_mul_of_nonneg_right hq1 (Rat.pow_nonneg (by decide))
    have hright : q * (2 : Rat) ^ 1076 ≤ q * (radix : Rat) ^ 1076 :=
      Rat.mul_le_mul_of_nonneg_left hpow (Rat.le_of_lt hq)
    rw [← hu4]
    exact Rat.le_trans hleft hright
  have hx : 0 ≤ q * (radix : Rat) ^ 1076 := Rat.mul_nonneg (Rat.le_of_lt hq) (Rat.pow_nonneg (Rat.natCast_nonneg (a := radix)))
  have hn := nearestInt_near hx
  have hge : (4 : Int) ≤ nearestInt (q * (radix : Rat) ^ 1076) := by
    have : (4 : Rat) ≤ q * (radix : Rat) ^ 1076 + (2 : Rat)⁻¹ := by
      have := half_pos
      grind
    exact (Rat.le_floor_iff).2 this
  unfold fineWhole
  omega

/-- Digits of 1,076 places after the point always round to the Number. -/
theorem fine_digits {radix : Nat} {q : Rat} (hr : 2 ≤ radix) (hf : IsFinite q) (hq : 0 < q) :
    Digits (.real q) radix ((digitCount radix (fineWhole radix q) : Int) - 1076)
      (digitCount radix (fineWhole radix q)) (fineWhole radix q) := by
  have hs := fine_pos hr hf hq
  obtain ⟨hk, hlow, hhigh⟩ := digitCount_spec hr hs
  have hx : 0 ≤ q * (radix : Rat) ^ 1076 :=
    Rat.mul_nonneg (Rat.le_of_lt hq) (Rat.pow_nonneg (Rat.natCast_nonneg (a := radix)))
  have hnear := nearestInt_near hx
  have hs0eq : (fineWhole radix q : Int) = nearestInt (q * (radix : Rat) ^ 1076) := by
    unfold fineWhole
    rw [Int.toNat_of_nonneg hnear.2]
  have hscale : (((fineWhole radix q : Nat) : Rat) - q * (radix : Rat) ^ 1076).abs ≤ (2 : Rat)⁻¹ := by
    have := hnear.1
    rwa [← hs0eq] at this
  have hp : (0 : Rat) < (radix : Rat) ^ 1076 := Rat.pow_pos (Rat.natCast_pos.2 (by omega))
  have hval : ((fineWhole radix q : Nat) : Rat) *
      (radix : Rat) ^ (((digitCount radix (fineWhole radix q) : Int) - 1076) - digitCount radix (fineWhole radix q)) =
      ((fineWhole radix q : Nat) : Rat) * ((radix : Rat) ^ 1076)⁻¹ := by
    rw [show ((digitCount radix (fineWhole radix q) : Int) - 1076) - digitCount radix (fineWhole radix q) = (-1076 : Int) by omega]
    rw [Rat.zpow_neg, show (1076 : Int) = ((1076 : Nat) : Int) from rfl, Rat.zpow_natCast]
  have hdist : ((((fineWhole radix q : Nat) : Rat) * ((radix : Rat) ^ 1076)⁻¹) - q).abs ≤
      ((2 : Rat)⁻¹) * ((radix : Rat) ^ 1076)⁻¹ := by
    have hrew : (((fineWhole radix q : Nat) : Rat) * ((radix : Rat) ^ 1076)⁻¹) - q =
        (((fineWhole radix q : Nat) : Rat) - q * (radix : Rat) ^ 1076) * ((radix : Rat) ^ 1076)⁻¹ := by
      have hc := Rat.mul_inv_cancel ((radix : Rat) ^ 1076) (Rat.ne_of_gt hp)
      have : q = q * (((radix : Rat) ^ 1076) * ((radix : Rat) ^ 1076)⁻¹) := by rw [hc, Rat.mul_one]
      grind
    rw [hrew, abs_mul, Rat.abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.2 hp))]
    exact Rat.mul_le_mul_of_nonneg_right hscale (Rat.le_of_lt (Rat.inv_pos.2 hp))
  have hclose : 2 * ((((fineWhole radix q : Nat) : Rat) * ((radix : Rat) ^ 1076)⁻¹) - q).abs < unit := by
    have hle : 2 * ((((fineWhole radix q : Nat) : Rat) * ((radix : Rat) ^ 1076)⁻¹) - q).abs ≤ ((radix : Rat) ^ 1076)⁻¹ := by
      have := Rat.mul_le_mul_of_nonneg_left hdist (by decide : (0 : Rat) ≤ 2)
      have htwo : (2 : Rat) * ((2 : Rat)⁻¹) = 1 := Rat.mul_inv_cancel 2 (by decide)
      grind
    have hpow : (2 : Rat) ^ 1076 ≤ (radix : Rat) ^ 1076 := by
      exact_mod_cast Nat.pow_le_pow_left hr 1076
    have hinv : ((radix : Rat) ^ 1076)⁻¹ ≤ ((2 : Rat) ^ 1076)⁻¹ := inv_le_inv (Rat.pow_pos (by decide)) hpow
    have hlt : ((2 : Rat) ^ 1076)⁻¹ < unit := by
      rw [unit_two_pow, Rat.zpow_neg, show (1074 : Int) = ((1074 : Nat) : Int) from rfl, Rat.zpow_natCast]
      have : (2 : Rat) ^ 1074 < (2 : Rat) ^ 1076 := by exact_mod_cast (by decide : (2 : Nat) ^ 1074 < 2 ^ 1076)
      exact inv_lt_inv (Rat.pow_pos (by decide)) this
    exact Std.lt_of_le_of_lt hle (Std.lt_of_le_of_lt hinv hlt)
  refine ⟨hk, hlow, hhigh, ?_⟩
  rw [hval]
  exact close_half hf hq hclose

/-! ## How many digits there are, and where the point is -/

/-- 55 digits are enough for a finite Number above 0, in every radix from 2. -/
theorem some_digits_in {radix : Nat} {q : Rat} (hr : 2 ≤ radix) (hf : IsFinite q) (hq : 0 < q) : ∃ n s, Digits (.real q) radix n 55 s := by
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
      obtain ⟨low, high⟩ := scale_spec (b := radix) hr (Nat.mul_pos pos (Nat.two_pow_pos e)) (Nat.two_pow_pos 1074 : 0 < Binary64.one)
      have := enough_digits h pos hr low high
      rwa [view_succ] at this

theorem digits_bounds {radix : Nat} {q : Rat} {n : Int} {k s : Nat} (hr : 2 ≤ radix) (h : Digits (.real q) radix n k s) :
    (radix : Rat) ^ (n - 1) ≤ (s : Rat) * (radix : Rat) ^ (n - k) ∧
      (s : Rat) * (radix : Rat) ^ (n - k) < (radix : Rat) ^ n := by
  obtain ⟨hk, h1, h2, _⟩ := h
  have hp := pw_pos hr (n - k)
  constructor
  · have : (radix : Rat) ^ (n - 1) = ((radix ^ (k - 1) : Nat) : Rat) * (radix : Rat) ^ (n - k) := by
      rw [← pw_nat, ← pw_add hr]; congr 1; omega
    rw [this]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h1) (Rat.le_of_lt hp)
  · have : (radix : Rat) ^ n = ((radix ^ k : Nat) : Rat) * (radix : Rat) ^ (n - k) := by
      rw [← pw_nat, ← pw_add hr]; congr 1; omega
    rw [this, Rat.mul_lt_mul_right hp]
    exact Rat.natCast_lt_natCast.2 h2

theorem zpow_neg_le_two {radix : Nat} (hr : 2 ≤ radix) {n : Int} (hn : n ≤ 0) : (radix : Rat) ^ n ≤ (2 : Rat) ^ n := by
  obtain ⟨m, hm⟩ : ∃ m : Nat, n = -(m : Int) := ⟨(-n).toNat, by omega⟩
  rw [hm, Rat.zpow_neg, Rat.zpow_neg, Rat.zpow_natCast, Rat.zpow_natCast]
  have hpow : (2 : Rat) ^ m ≤ (radix : Rat) ^ m := by
    exact_mod_cast Nat.pow_le_pow_left hr m
  exact inv_le_inv (Rat.pow_pos (by decide)) hpow

/-- The digits of a finite Number above 0 are not far from its point, in every radix from 2. -/
theorem point_near_in {radix : Nat} {q : Rat} {n : Int} {k s : Nat} (hr : 2 ≤ radix) (hq : 0 < q) (h : Digits (.real q) radix n k s) :
    -1075 ≤ n ∧ n ≤ 1024 := by
  obtain ⟨low, high⟩ := digits_bounds hr h
  have hv : 0 < (s : Rat) * (radix : Rat) ^ (n - k) := Std.lt_of_lt_of_le (pw_pos hr _) low
  obtain ⟨top, bottom⟩ := size_of_rounded h.2.2.2 hq hv
  constructor
  · refine Int.not_lt.1 fun hlt => ?_
    have hle : n ≤ -1076 := by omega
    have hpow := zpow_neg_le_two hr (Int.le_trans hle (by decide))
    have hsmall : (2 : Rat) ^ n ≤ (2 : Rat) ^ (-1076 : Int) := pw_le (b := 2) (by decide) hle
    have hquarter : (4 : Rat) * (2 : Rat) ^ (-1076 : Int) = unit := by
      rw [unit_two_pow, show (4 : Rat) = (2 : Rat) ^ (2 : Nat) from by decide +kernel, ← Rat.zpow_natCast,
        ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
      decide +kernel
    have hvlt : (s : Rat) * (radix : Rat) ^ (n - k) < (2 : Rat) ^ (-1076 : Int) :=
      Std.lt_of_lt_of_le high (Rat.le_trans hpow hsmall)
    have : (4 : Rat) * ((s : Rat) * (radix : Rat) ^ (n - k)) < unit := by
      have := Rat.mul_lt_mul_of_pos_left hvlt (by decide : (0 : Rat) < 4)
      rwa [hquarter] at this
    grind
  · refine Int.not_lt.1 fun hlt => ?_
    have hge : 1025 ≤ n := by omega
    have hpow : (2 : Rat) ^ 1024 ≤ (radix : Rat) ^ (n - 1) := by
      have h1024 : (2 : Rat) ^ 1024 ≤ (radix : Rat) ^ 1024 := by
        exact_mod_cast Nat.pow_le_pow_left hr 1024
      have hle : (1024 : Int) ≤ n - 1 := by omega
      have := pw_le hr hle
      have heq : (radix : Rat) ^ (1024 : Int) = (radix : Rat) ^ 1024 := by
        rw [show (1024 : Int) = ((1024 : Nat) : Int) from rfl, Rat.zpow_natCast]
      exact Rat.le_trans h1024 (heq ▸ this)
    have : (2 : Rat) ^ 1024 ≤ (s : Rat) * (radix : Rat) ^ (n - k) := Rat.le_trans hpow low
    have htop : (s : Rat) * (radix : Rat) ^ (n - k) < (2 : Rat) ^ 1024 := by
      have : (2 : Rat) ^ 1024 = (2 : Rat) ^ (1024 : Nat) := rfl
      -- top is v < 2^1024, and 2^1024 as Rat power
      simpa using top
    grind

/-- The shortest digits of a Number whose point is at most 0 have few more digits than that. -/
theorem short_far {radix : Nat} {q : Rat} {n : Int} {k s : Nat} (hr : 2 ≤ radix) (hf : IsFinite q) (hq : 0 < q)
    (hd : Digits (.real q) radix n k s) (hn : n ≤ 0) (hleast : ∀ n' k' s', Digits (.real q) radix n' k' s' → k ≤ k') :
    (k : Int) ≤ n + 1078 := by
  have hfne := fine_digits hr hf hq
  have hk0 := hleast _ _ _ hfne
  obtain ⟨_, high⟩ := digits_bounds hr hd
  have hv : 0 < (s : Rat) * (radix : Rat) ^ (n - k) := by
    obtain ⟨low, _⟩ := digits_bounds hr hd
    exact Std.lt_of_lt_of_le (pw_pos hr _) low
  have hqv := rounded_le_twice hd.2.2.2 hv
  have hs0 := fine_pos hr hf hq
  have hx : 0 ≤ q * (radix : Rat) ^ 1076 :=
    Rat.mul_nonneg (Rat.le_of_lt hq) (Rat.pow_nonneg (Rat.natCast_nonneg (a := radix)))
  have hnear := nearestInt_near hx
  have hs0le : ((fineWhole radix q : Nat) : Rat) ≤ q * (radix : Rat) ^ 1076 + (2 : Rat)⁻¹ := by
    have hf := Rat.floor_le (q * (radix : Rat) ^ 1076 + (2 : Rat)⁻¹)
    have hnn := hnear.2
    have heq : (((nearestInt (q * (radix : Rat) ^ 1076)).toNat : Nat) : Rat) =
        ((nearestInt (q * (radix : Rat) ^ 1076) : Int) : Rat) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    unfold fineWhole
    rw [heq]
    exact hf
  have hq2 : q < 2 * (radix : Rat) ^ n := by
    have := Rat.mul_lt_mul_of_pos_left high (by decide : (0 : Rat) < 2)
    grind
  have hpow : (0 : Rat) < (radix : Rat) ^ 1076 := Rat.pow_pos (Rat.natCast_pos.2 (by omega))
  have hslt : ((fineWhole radix q : Nat) : Rat) < 2 * (radix : Rat) ^ n * (radix : Rat) ^ 1076 + (2 : Rat)⁻¹ := by
    have := Rat.mul_lt_mul_of_pos_right hq2 hpow
    grind
  have hnlo := (point_near_in hr hq hd).1
  have hbound : 2 * (radix : Rat) ^ n * (radix : Rat) ^ 1076 + (2 : Rat)⁻¹ < (radix : Rat) ^ (n + 1078) := by
    have hnpos : 0 ≤ n + 1076 := by omega
    have hx2 : (2 : Rat) ≤ (radix : Rat) ^ (n + 1076) := by
      have : (radix : Rat) ^ (n + 1076) = (radix : Rat) ^ (n + 1076).toNat := by
        rw [← Rat.zpow_natCast, Int.toNat_of_nonneg hnpos]
      rw [this]
      exact radix_pow_ge_two hr (by omega)
    have heq : (radix : Rat) ^ (n + 1078) = (radix : Rat) ^ n * (radix : Rat) ^ 1076 * (radix : Rat) ^ 2 := by
      have h1 := pw_add hr n 1076
      have h2 := pw_add hr (n + 1076) 2
      have : n + 1078 = n + 1076 + 2 := by omega
      rw [this, h2, h1, show (2 : Int) = ((2 : Nat) : Int) from rfl, Rat.zpow_natCast]
      rfl
    rw [heq]
    have hr2 : (4 : Rat) ≤ (radix : Rat) ^ 2 := by
      have : 4 ≤ radix ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hr 2)
      exact_mod_cast this
    have hxpos : (0 : Rat) < (radix : Rat) ^ n * (radix : Rat) ^ 1076 :=
      Rat.mul_pos (pw_pos hr n) hpow
    have hhalf := half_pos
    have hxge : (2 : Rat) ≤ (radix : Rat) ^ n * (radix : Rat) ^ 1076 := by
      rw [pw_add hr n (1076 : Int)] at hx2
      exact hx2
    have hxnn : (0 : Rat) ≤ (radix : Rat) ^ n * (radix : Rat) ^ 1076 := Rat.le_of_lt hxpos
    have h4 : (4 : Rat) * ((radix : Rat) ^ n * (radix : Rat) ^ 1076) ≤
        ((radix : Rat) ^ n * (radix : Rat) ^ 1076) * (radix : Rat) ^ 2 := by
      have := Rat.mul_le_mul_of_nonneg_left hr2 hxnn
      rwa [Rat.mul_comm] at this
    have hmid : 2 * ((radix : Rat) ^ n * (radix : Rat) ^ 1076) + (2 : Rat)⁻¹ <
        4 * ((radix : Rat) ^ n * (radix : Rat) ^ 1076) := by
      have htwo : (2 : Rat) + 2 = 4 := by decide +kernel
      have hhalf1 : (2 : Rat)⁻¹ < 1 := by
        have hc := Rat.mul_inv_cancel 2 (by decide)
        have := half_pos
        have : (2 : Rat)⁻¹ * 2 = 1 := by rw [Rat.mul_comm, hc]
        have : (2 : Rat)⁻¹ * 1 < (2 : Rat)⁻¹ * 2 :=
          Rat.mul_lt_mul_of_pos_left (by decide : (1 : Rat) < 2) half_pos
        grind
      have hx1 : (1 : Rat) ≤ (radix : Rat) ^ n * (radix : Rat) ^ 1076 :=
        Rat.le_trans (by decide) hxge
      have h2x : (2 : Rat) ≤ 2 * ((radix : Rat) ^ n * (radix : Rat) ^ 1076) := by
        have := Rat.mul_le_mul_of_nonneg_left hx1 (by decide : (0 : Rat) ≤ 2)
        rwa [Rat.mul_one] at this
      have : (2 : Rat)⁻¹ < 2 * ((radix : Rat) ^ n * (radix : Rat) ^ 1076) :=
        Std.lt_of_lt_of_le hhalf1 (Rat.le_trans (by decide : (1 : Rat) ≤ 2) h2x)
      have : 2 * ((radix : Rat) ^ n * (radix : Rat) ^ 1076) + (2 : Rat)⁻¹ <
          2 * ((radix : Rat) ^ n * (radix : Rat) ^ 1076) + 2 * ((radix : Rat) ^ n * (radix : Rat) ^ 1076) :=
        (Rat.add_lt_add_left).2 this
      have hsum : 2 * ((radix : Rat) ^ n * (radix : Rat) ^ 1076) + 2 * ((radix : Rat) ^ n * (radix : Rat) ^ 1076) =
          4 * ((radix : Rat) ^ n * (radix : Rat) ^ 1076) := by
        rw [← Rat.add_mul, htwo]
      rwa [hsum] at this
    have hassoc : 2 * (radix : Rat) ^ n * (radix : Rat) ^ 1076 = 2 * ((radix : Rat) ^ n * (radix : Rat) ^ 1076) :=
      Rat.mul_assoc _ _ _
    rw [hassoc]
    exact Std.lt_of_lt_of_le hmid h4
  have hnn : 0 ≤ n + 1078 := by omega
  have hnat : fineWhole radix q < radix ^ (n + 1078).toNat := by
    have : ((fineWhole radix q : Nat) : Rat) < (radix : Rat) ^ (n + 1078) := Std.lt_trans hslt hbound
    rw [← Int.toNat_of_nonneg hnn, Rat.zpow_natCast, ← Rat.natCast_pow] at this
    exact Rat.natCast_lt_natCast.1 this
  have hk0le : digitCount radix (fineWhole radix q) ≤ (n + 1078).toNat := by
    refine Nat.not_lt.1 fun hlt => ?_
    obtain ⟨_, hlow, _⟩ := digitCount_spec hr hs0
    have hpowle : radix ^ (n + 1078).toNat ≤ radix ^ (digitCount radix (fineWhole radix q) - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have : (k : Int) ≤ (digitCount radix (fineWhole radix q) : Int) := Int.ofNat_le.2 hk0
  have : (digitCount radix (fineWhole radix q) : Int) ≤ n + 1078 := by
    have := Int.ofNat_le.2 hk0le
    rwa [Int.toNat_of_nonneg hnn] at this
  omega

/-! ## The text of a Number -/

theorem zeros_lt_radix (m : Nat) : ∀ u ∈ List.replicate m 0x30, u < 65536 := fun u h => by
  rw [List.eq_of_mem_replicate h]; decide

/-- The text of the digits, with a radix other than 10, is short. -/
theorem radixText_short {radix : Nat} {n : Int} {k s : Nat} (h2 : 2 ≤ radix) (h36 : radix ≤ 36) (hk : 1 ≤ k)
    (hs : s < radix ^ k) (hk55 : k ≤ 55) (hfar : n ≤ 0 → (k : Int) ≤ n + 1078) (hn : -1075 ≤ n ∧ n ≤ 1024) :
    (radixText radix (n, k, s)).length ≤ 1099 ∧ ∀ u ∈ radixText radix (n, k, s), u < 65536 := by
  have hl := digitUnits_radix_length hk hs
  have hu := digitUnits_radix_lt h2 h36 (n := s)
  unfold radixText
  simp only
  split
  · refine ⟨by rw [List.length_append, List.length_replicate]; omega, fun u h => ?_⟩
    exact (List.mem_append.1 h).elim (hu u) (zeros_lt_radix _ u)
  · split
    · refine ⟨by simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega, fun u h => ?_⟩
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact hu u (List.mem_of_mem_take h)
        · rw [List.mem_singleton.1 h]; decide
      · exact hu u (List.mem_of_mem_drop h)
    · next _ hnle =>
      have hn0 : n ≤ 0 := by omega
      have hkfar := hfar hn0
      refine ⟨by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega, fun u h => ?_⟩
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
        · exact zeros_lt_radix ((-n).toNat) u h
      · exact hu u h

/-- The digits of a finite Number above 0, in a radix from 2. -/
theorem numDigits_in {x : M.Number} {q : Rat} {radix : Nat} (h : M.numView x = .real q) (hq : 0 < q) (hr : 2 ≤ radix) :
    Digits (.real q) radix (M.numDigits x radix).1 (M.numDigits x radix).2.1 (M.numDigits x radix).2.2 ∧
      (∀ n k s, Digits (.real q) radix n k s → (M.numDigits x radix).2.1 ≤ k) ∧
      1 ≤ (M.numDigits x radix).2.1 ∧ (M.numDigits x radix).2.1 ≤ 55 ∧
      (M.numDigits x radix).2.2 < radix ^ (M.numDigits x radix).2.1 ∧
      (-1075 ≤ (M.numDigits x radix).1 ∧ (M.numDigits x radix).1 ≤ 1024) := by
  obtain ⟨digits, least⟩ := M.laws.numDigits_shortest x q radix h hq hr
  rw [h] at digits least
  obtain ⟨n, s, some⟩ := some_digits_in hr (M.laws.numView_finite x q h) hq
  exact ⟨digits, least, digits.1, least _ _ _ some, digits.2.2.1, point_near_in hr hq digits⟩

/-- The code units of the text of a Number above 0, with a radix other than 10. -/
def aboveIn (radix : Nat) (x : M.Number) : List Nat :=
  match M.numIs x (M.numOf .posInf) with
  | true => (u%"Infinity").units
  | false => radixText radix (M.numDigits x radix)

theorem unitsIn_eq (radix : Nat) (x : M.Number) : unitsIn radix x = match M.numIs x M.numNaN, isZero x, M.numLt x M.numNegZero with
  | true, _, _ => (u%"NaN").units
  | false, true, _ => (u%"0").units
  | false, false, true => 0x2D :: aboveIn radix (M.numNeg x)
  | false, false, false => aboveIn radix x := by
  unfold unitsIn aboveIn isZero
  cases M.numIs x M.numNaN <;> cases (M.numIs x (M.numOf (.int 0)) || M.numIs x M.numNegZero) <;>
    cases M.numLt x M.numNegZero <;> cases hpos : M.numIs x (M.numOf .posInf) <;>
    cases hneg : M.numIs (M.numNeg x) (M.numOf .posInf) <;> simp [hpos, hneg]

theorem aboveIn_short {radix : Nat} {x : M.Number} (h2 : 2 ≤ radix) (h36 : radix ≤ 36) (h : IsAbove x) :
    (aboveIn radix x).length ≤ 1099 ∧ ∀ u ∈ aboveIn radix x, u < 65536 := by
  unfold aboveIn
  split
  · exact ⟨by rw [Utf16.length_units]; decide, Utf16.units_lt _⟩
  · next notInf =>
    rcases h with h | ⟨q, h, hq⟩
    · rw [numIs_of_view h M.laws.numView_of_inf.1] at notInf; cases notInf
    · obtain ⟨digits, least, hk, hk55, hs, hn⟩ := numDigits_in h hq h2
      refine radixText_short h2 h36 hk hs hk55 (fun hn0 => short_far h2 (M.laws.numView_finite x q h) hq digits hn0 least) hn

/-- spec 025 FR5: the text of a Number with a radix other than 10 has 1,100 code units at most. -/
theorem unitsIn_short {radix : Nat} (h2 : 2 ≤ radix) (h36 : radix ≤ 36) (x : M.Number) :
    (unitsIn radix x).length ≤ 1100 ∧ ∀ u ∈ unitsIn radix x, u < 65536 := by
  rw [unitsIn_eq]
  split
  · exact ⟨by rw [Utf16.length_units]; decide, Utf16.units_lt _⟩
  · exact ⟨by rw [Utf16.length_units]; decide, Utf16.units_lt _⟩
  · next nan zero below =>
    rcases above_or_below nan zero with h | ⟨_, h⟩
    · rw [h.asks.2.2] at below; cases below
    · obtain ⟨hl, hu⟩ := aboveIn_short h2 h36 h
      refine ⟨Nat.succ_le_succ hl, fun u h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · decide
      · exact hu u h
  · next nan zero above =>
    rcases above_or_below nan zero with h | ⟨h, _⟩
    · obtain ⟨hl, hu⟩ := aboveIn_short h2 h36 h
      exact ⟨Nat.le_succ_of_le hl, hu⟩
    · rw [h] at above; cases above

/-! ## Number::toString with another radix -/

/-- The digits of a natural number in a radix from 2. -/
theorem Makes.digitsIn {L : Locals M} {e i : Exp} {n radix : Nat} (he : IsNat L e n) (hi : IsNat L i radix) :
    Makes L (.prim .digits [e, i]) (Prim.digitUnits radix n) :=
  .new fun E σ => eval_prim (evalArgs_two (he E σ) (hi E σ))

/-- What the steps have in their locals, once they know the digits of a finite Number above 0, with a radix other than 10. -/
structure HasRadix (L : Locals M) (radix : Nat) (n : Int) (k s : Nat) : Prop where
  radix : local? L 1 = Prim.nat radix
  n : local? L 2 = Prim.int n
  k : local? L 3 = Prim.nat k
  s : local? L 4 = Prim.nat s

section
variable (has : HasKeys P) {L : Locals M} {radix n : Nat} {n' : Int} {k s : Nat} {K : List (Frame M.toSorts) → Prop} {τ : M.Store}
include has

/-- Steps 6 to 9: the text of the digits, without an exponent, when the radix isn't 10. -/
theorem digits_in (h2 : 2 ≤ radix) (h36 : radix ≤ 36) (ten : radix ≠ 10) (h : HasRadix L radix n' k s) (_size : L.size = 7)
    (_hk : 1 ≤ k) (_hk55 : k ≤ 55) (_hs : s < radix ^ k) (hnbd : -1075 ≤ n' ∧ n' ≤ 1024) (adds : Adds σ τ)
    (room : (radixText radix (n', k, s)).length ≤ M.limits.stringLength) :
    Ends P H cx ag K τ n%"Number::toString" 13 L fun v σ' => v = .str (M.strOfUnits (radixText radix (n', k, s))) ∧ Adds σ σ' := by
  have at_ := has.fetch (a := n%"Number::toString") (by decide)
  have digits := Makes.digitsIn (L := L) (e := .var 4) (i := .var 1) (fun _ _ => eval_var h.s nofun) (fun _ _ => eval_var h.radix nofun)
  have hn (E : Env M) (σ : M.Store) : eval E L (.var 2) σ = .ok (Prim.int n') σ := eval_var h.n nofun
  have hu := digitUnits_radix_lt h2 h36 (n := s)
  generalize hus : radixText radix (n', k, s) = us at room ⊢
  unfold radixText at hus
  simp only at hus
  refine .branch (at_ 13) (b := true) (fun E _ => ?_) (fun _ => ?_) fun far => nomatch far
  · have ne : decide ((radix : Int) ≠ 10) = true := decide_eq_true (fun eq => ten (Int.ofNat.inj eq))
    refine (test_or (test_compare .ne (a := (radix : Int)) (b := 10) (eval_var h.radix nofun) rfl)
      (test_and (test_compare .le (a := -5) (eval_neg rfl) (hn E τ)) (fun _ => test_compare .le (hn E τ) (b := 21) rfl) fun _ => rfl)).trans ?_
    rw [ne, Bool.true_or]
  · refine .branch (at_ 14) (b := decide ((k : Int) ≤ n')) (fun E _ => test_compare .ge (hn E τ) (eval_var h.k nofun)) (fun whole => ?_) fun whole => ?_
    · have hk_le : (k : Int) ≤ n' := of_decide_eq_true whole
      simp only [ite_eq_left hk_le] at hus
      have few : (n' - k).toNat ≤ 4194304 := by
        have : 0 ≤ n' - k := Int.sub_nonneg_of_le hk_le
        have : (n' - k).toNat ≤ n'.toNat := by omega
        have : n'.toNat ≤ 1024 := by omega
        omega
      exact (Writes.list digits hu (.list (.replicate (.of_int (fun _ _ => eval_sub (b := (k : Int)) (hn _ _) (eval_var h.k nofun)) (Int.sub_nonneg_of_le hk_le))
        few) (zeros_lt_radix _) .nil)).returns (.trans (by simp) hus) room (at_ 15) adds
    · have hk_le : ¬(k : Int) ≤ n' := of_decide_eq_false whole
      simp only [ite_eq_right hk_le] at hus
      refine .branch (at_ 16) (b := decide (0 < n')) (fun E _ => test_compare .gt (hn E τ) (b := 0) rfl) (fun above => ?_) fun above => ?_
      · have hn0 : 0 < n' := of_decide_eq_true above
        simp only [ite_eq_left hn0] at hus
        have hn := IsNat.of_int hn (Int.le_of_lt hn0)
        exact (Writes.list (digits.take hn) (fun u hu' => hu u (List.mem_of_mem_take hu')) (.unit (u := 46) (fun _ _ => rfl) (by decide)
          (.list (digits.drop hn) (fun u hu' => hu u (List.mem_of_mem_drop hu')) .nil))).returns (.trans (by simp) hus) room (at_ 17) adds
      · have hn0 : ¬0 < n' := of_decide_eq_false above
        simp only [ite_eq_right hn0] at hus
        have few : (-n').toNat ≤ 4194304 := by omega
        refine .assert (at_ 18) (fun E _ => (test_compare .le (hn E τ) (b := 0) rfl).trans (congrArg (Res.ok · τ) (decide_eq_true (by omega)))) ?_
        exact (Writes.unit (u := 48) (fun _ _ => rfl) (by decide) (.unit (u := 46) (fun _ _ => rfl) (by decide)
          (.list (.replicate (.of_int (fun _ _ => eval_neg (hn _ _)) (by omega)) few) (zeros_lt_radix _)
            (.list digits hu .nil)))).returns (.trans (by simp) hus) room (at_ 19) adds

/-- Number::toString of a Number above 0, with a radix other than 10. -/
theorem above_in {x : M.Number} {radix : Nat} (h2 : 2 ≤ radix) (h36 : radix ≤ 36) (ten : radix ≠ 10) (h : IsAbove x)
    (room : 1100 ≤ M.limits.stringLength) :
    EndsIn P H cx ag σ n%"Number::toString" [.num x, Prim.nat radix] fun v σ' => v = .str (M.strOfUnits (aboveIn radix x)) ∧ Adds σ σ' := by
  have at_ := has.fetch (a := n%"Number::toString") (by decide)
  obtain ⟨nan, zero, less⟩ := h.asks
  have short := Nat.le_trans (aboveIn_short h2 h36 h).1 (Nat.le_trans (by decide : 1099 ≤ 1100) room)
  refine ⟨_, has.steps n%"Number::toString" (by decide), rfl, rfl, .no (at_ 0) (fun _ _ => test_nan rfl nan) (.no (at_ 2) (fun _ _ => test_zero rfl zero)
    (.no (at_ 4) (fun _ _ => congrArg (Res.ok · σ) less) (.branch (at_ 7) (b := M.numIs x (M.numOf .posInf)) (fun _ _ => test_is (v := .num x) (w := .num (M.numOf .posInf)) rfl rfl)
      (fun inf => ?_) fun inf => ?_)))⟩
  · unfold aboveIn
    rw [inf]
    exact .ret (at_ 8) (v := .str (M.strLit u%"Infinity")) (fun _ _ => rfl) ⟨congrArg Val.str (str_of_units (M.laws.strUnits_lit _)), .none⟩
  · rcases hd : M.numDigits x radix with ⟨n, k, s⟩
    unfold aboveIn at short ⊢
    rw [inf, hd] at short ⊢
    rcases h with h | ⟨q, hq, hpos⟩
    · rw [numIs_of_view h M.laws.numView_of_inf.1] at inf; cases inf
    · obtain ⟨_, _, hk, hk55, hs, hnbd⟩ := numDigits_in hq hpos h2
      rw [hd] at hk hk55 hs hnbd
      obtain ⟨r, σ₁, made, makes⟩ := newList_makes σ [Prim.int n, Prim.nat k, Prim.nat s]
      have list := IsList.of makes
      refine .eval (at_ 9) (v := .list r) (σ' := σ₁) (fun E _ => ?_) ?_
      · show (match M.numDigits x radix with | (n, k, s) => Prim.newList [Prim.int n, Prim.nat k, Prim.nat s] σ) = _
        rw [hd]; exact made
      refine .eval (at_ 10) (v := Prim.int n) (σ' := σ₁) (fun E _ => eval_index (k := 0) rfl rfl list rfl) ?_
      refine .eval (at_ 11) (v := Prim.nat k) (σ' := σ₁) (fun E _ => eval_index (k := 1) rfl rfl list rfl) ?_
      refine .eval (at_ 12) (v := Prim.nat s) (σ' := σ₁) (fun E _ => eval_index (k := 2) rfl rfl list rfl) ?_
      exact digits_in has h2 h36 ten ⟨rfl, rfl, rfl, rfl⟩ rfl hk hk55 hs hnbd (.one made) short

end

/-- Number::toString (§6.1.6.1.20) with a radix other than 10 -/
theorem radix_steps (has : HasSteps P) (x : M.Number) (radix : Nat) (h : 2 ≤ radix ∧ radix ≤ 36) (ten : radix ≠ 10) (room : 1100 ≤ M.limits.stringLength) :
    EndsIn P H cx ag σ n%"Number::toString" [.num x, Prim.nat radix] fun v σ' => v = .str (M.strOfUnits (unitsIn radix x)) ∧ Adds σ σ' := by
  have keys := has.numbers.keys
  have at_ := keys.fetch (a := n%"Number::toString") (by decide)
  obtain ⟨h2, h36⟩ := h
  rw [unitsIn_eq]
  split
  · next nan =>
    exact ⟨_, keys.steps n%"Number::toString" (by decide), rfl, rfl, .yes (at_ 0) (fun _ _ => test_nan rfl nan)
      (.ret (at_ 1) (v := .str (M.strLit u%"NaN")) (fun _ _ => rfl) ⟨congrArg Val.str (str_of_units (M.laws.strUnits_lit _)), .none⟩)⟩
  · next nan zero =>
    exact ⟨_, keys.steps n%"Number::toString" (by decide), rfl, rfl, .no (at_ 0) (fun _ _ => test_nan rfl nan) (.yes (at_ 2) (fun _ _ => test_zero rfl zero)
      (.ret (at_ 3) (v := .str (M.strLit u%"0")) (fun _ _ => rfl) ⟨congrArg Val.str (str_of_units (M.laws.strUnits_lit _)), .none⟩))⟩
  · next nan zero below =>
    rcases above_or_below nan zero with h | ⟨_, h⟩
    · rw [h.asks.2.2] at below; cases below
    have short := aboveIn_short (M := M) h2 h36 h
    refine ⟨_, keys.steps n%"Number::toString" (by decide), rfl, rfl, .no (at_ 0) (fun _ _ => test_nan rfl nan) (.no (at_ 2) (fun _ _ => test_zero rfl zero)
      (.yes (at_ 4) (fun _ _ => congrArg (Res.ok · σ) below) (.gives (at_ 5) (vs := [.num (M.numNeg x), Prim.nat radix]) (fun _ _ => rfl)
        (above_in keys h2 h36 ten h room) fun v σ₁ ⟨e, adds⟩ => ?_)))⟩
    subst e
    have parts : Parts σ₁ [.str (M.strLit u%"-"), .str (M.strOfUnits (aboveIn radix (M.numNeg x)))] _ := .cons (.string _) (.cons (.string _) .nil)
    rw [M.laws.strUnits_lit, M.laws.strUnits_of _ short.2, List.append_nil] at parts
    exact .ret (at_ 6) (σ' := σ₁) (fun E _ => concat_parts (E := E) parts (Nat.le_trans (Nat.succ_le_succ short.1) (Nat.le_trans (by decide) room))) ⟨rfl, adds⟩
  · next nan zero above =>
    rcases above_or_below nan zero with h | ⟨h, _⟩
    · exact above_in keys h2 h36 ten h room
    · rw [h] at above; cases above

end Facts
