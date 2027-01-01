import Facts.Integers

/-!
# Calculating with unknown integers

What the mathematical operations of the standard give for integers that are not known. A sum is an unknown with a known integer added to it, so that `n + 1 - 1` is `n`, and two ways to get
to the same place in a String get to the same value. Which of two integers is less is a question, or the bounds say it, and then one of them is the minimum and the other one the maximum:
no operation is needed for these. The infinities of §5.2.6 come before and after all integers (spec 025 FR4, FR6).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts}

/-! ## Which values are integers -/

/-- Whether a value is a mathematical one that is an integer. -/
def Knowledge.isInteger (K : Knowledge M.toSorts) : Value M → Bool
  | .math (.int _) => true
  | .real x => (K.limits (.real x)).isSome
  | _ => false

theorem isInteger_sound (hF : F.Knows K) {v : Value M} (h : K.isInteger v = true) : ∃ n, F.val v = .math (.int n) := by
  unfold Knowledge.isInteger at h
  split at h
  · exact ⟨_, rfl⟩
  · obtain ⟨⟨l, m⟩, hl⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨n, hn, _⟩ := limits_sound hF hl
    exact ⟨n, real_integer (limits_seen hF hl) hn⟩
  · cases h

/-- Whether a value is a known mathematical value, or an unknown integer. -/
def Knowledge.isQuantity (K : Knowledge M.toSorts) : Value M → Bool
  | .math _ => true
  | v => K.isInteger v

theorem isQuantity_sound (hF : F.Knows K) {v : Value M} (h : K.isQuantity v = true) : ∃ a, F.val v = .math a := by
  unfold Knowledge.isQuantity at h
  split at h
  · exact ⟨_, rfl⟩
  · obtain ⟨n, hn⟩ := isInteger_sound hF h; exact ⟨_, hn⟩

/-- The place of an integer is that of a mathematical value, too. -/
theorem place_math (hF : F.Knows K) {v : Value M} {n : Int} (hv : F.val v = .math (.int n)) :
    match K.place v with | (none, k) => n = k | (some b, k) => F.val b = .math (.int (n - k)) := by
  have at_ := place_sound hF (v := v) (n := n) (by rw [hv]; rfl)
  have which : ∀ b k, K.place v = (some b, k) → (b = v ∧ k = 0) ∨ ∃ x l, b = .real x ∧ K.limits (.real x) = some l := by
    intro b k h
    unfold Knowledge.place at h
    split at h
    · cases h
    · split at h
      · split at h
        · next hl => cases h; exact .inr ⟨_, _, rfl, hl⟩
        · cases h; exact .inl ⟨rfl, rfl⟩
      · cases h; exact .inl ⟨rfl, rfl⟩
  revert at_ which
  generalize K.place v = p
  obtain ⟨b, k⟩ := p
  intro at_ which
  cases b with
  | none => exact at_
  | some b =>
    rcases which b k rfl with ⟨rfl, rfl⟩ | ⟨x, l, rfl, hl⟩
    · show F.val b = _; rw [Int.sub_zero]; exact hv
    · exact real_integer (limits_seen hF hl) at_

/-! ## Sums -/

/-- The sum of an unknown integer and a known one. -/
def Knowledge.further (K : Knowledge M.toSorts) (v : Value M) (n : Int) : Told M.toSorts (Value M) :=
  match decide (n = 0) with
  | true => .ok v
  | false => K.valueOf .sum [v, .math (.int n)]

theorem further_sound (hF : F.Knows K) {v w : Value M} {k n : Int} (hv : F.val v = .math (.int k)) (h : K.further v n = .ok w) : F.val w = .math (.int (k + n)) := by
  unfold Knowledge.further at h
  split at h
  · next hn => cases h; rw [of_decide_eq_true hn, Int.add_zero]; exact hv
  · exact hF.valueOf h (by rw [List.map_cons, List.map_cons, List.map_nil, hv]; rfl)

/-- The sum of two unknown integers. -/
def Knowledge.sumOf (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts (Value M) := K.valueOf .sum (inOrder v w)

theorem sumOf_sound (hF : F.Knows K) {v w u : Value M} {n m : Int} (hv : F.val v = .math (.int n)) (hw : F.val w = .math (.int m)) (h : K.sumOf v w = .ok u) :
    F.val u = .math (.int (n + m)) := by
  unfold Knowledge.sumOf at h
  rcases inOrder_or v w with e | e <;> rw [e] at h
  · exact hF.valueOf h (by rw [List.map_cons, List.map_cons, List.map_nil, hv, hw]; rfl)
  · rw [Int.add_comm]; exact hF.valueOf h (by rw [List.map_cons, List.map_cons, List.map_nil, hv, hw]; rfl)

/-- The sum of two integers. -/
def Knowledge.plus (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts (Value M) :=
  match K.place v, K.place w with
  | (none, n), (none, m) => .ok (.math (.int (n + m)))
  | (some b, n), (none, m) => K.further b (n + m)
  | (none, n), (some c, m) => K.further c (n + m)
  | (some b, n), (some c, m) => match K.sumOf b c with
    | .ok d => K.further d (n + m)
    | .error q => .error q

theorem plus_sound (hF : F.Knows K) {v w u : Value M} {n m : Int} (hv : F.val v = .math (.int n)) (hw : F.val w = .math (.int m)) (h : K.plus v w = .ok u) :
    F.val u = .math (.int (n + m)) := by
  have hn := place_math hF hv
  have hm := place_math hF hw
  unfold Knowledge.plus at h
  split at h <;> (rename_i e e'; rw [e] at hn; rw [e'] at hm; simp only at hn hm)
  · cases h; rw [hn, hm]; rfl
  · rw [further_sound hF hn h, hm]; exact congrArg (fun n => Val.math (.int n)) (by omega)
  · rw [further_sound hF hm h, hn]; exact congrArg (fun n => Val.math (.int n)) (by omega)
  · split at h
    · next d hd => rw [further_sound hF (sumOf_sound hF hn hm hd) h]; exact congrArg (fun n => Val.math (.int n)) (by omega)
    · cases h

/-- An unknown integer with the other sign. -/
def Knowledge.negative (K : Knowledge M.toSorts) (v : Value M) : Told M.toSorts (Value M) :=
  match K.madeOf v with
  | some (.minus, [w]) => match K.isInteger w with
    | true => .ok w
    | false => K.valueOf .minus [v]
  | _ => K.valueOf .minus [v]

theorem negative_sound (hF : F.Knows K) {v w : Value M} {n : Int} (hv : F.val v = .math (.int n)) (h : K.negative v = .ok w) : F.val w = .math (.int (-n)) := by
  have made (h : K.valueOf .minus [v] = .ok w) : F.val w = .math (.int (-n)) := hF.valueOf h (by rw [List.map_cons, List.map_nil, hv]; rfl)
  unfold Knowledge.negative at h
  split at h
  · next u hm =>
    split at h
    · next hu =>
      cases h
      obtain ⟨k, hk⟩ := isInteger_sound hF hu
      have := hF.madeOf hm (w := .math (.int (-k))) (by rw [List.map_cons, List.map_nil, hk]; rfl)
      rw [hv] at this; cases this
      rw [hk, Int.neg_neg]
    · exact made h
  · exact made h

/-- The difference of two integers. -/
def Knowledge.difference (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts (Value M) :=
  match K.place v, K.place w with
  | (none, n), (none, m) => .ok (.math (.int (n - m)))
  | (some b, n), (none, m) => K.further b (n - m)
  | (none, n), (some c, m) => match K.negative c with
    | .ok d => K.further d (n - m)
    | .error q => .error q
  | (some b, n), (some c, m) => match areOne b c with
    | true => .ok (.math (.int (n - m)))
    | false => match K.negative c with
      | .ok d => match K.sumOf b d with
        | .ok e => K.further e (n - m)
        | .error q => .error q
      | .error q => .error q

theorem difference_sound (hF : F.Knows K) {v w u : Value M} {n m : Int} (hv : F.val v = .math (.int n)) (hw : F.val w = .math (.int m)) (h : K.difference v w = .ok u) :
    F.val u = .math (.int (n - m)) := by
  have hn := place_math hF hv
  have hm := place_math hF hw
  unfold Knowledge.difference at h
  split at h <;> (rename_i e e'; rw [e] at hn; rw [e'] at hm; simp only at hn hm)
  · cases h; rw [hn, hm]; rfl
  · rw [further_sound hF hn h, hm]; exact congrArg (fun n => Val.math (.int n)) (by omega)
  · split at h
    · next d hd => rw [further_sound hF (negative_sound hF hm hd) h, hn]; exact congrArg (fun n => Val.math (.int n)) (by omega)
    · cases h
  · split at h
    · next ho =>
      cases h
      rw [areOne_eq ho, hm] at hn
      have hn := Math.int.inj (Val.math.inj hn)
      exact congrArg (fun n => Val.math (.int n)) (by omega)
    · split at h
      · next d hd =>
        split at h
        · next e he => rw [further_sound hF (sumOf_sound hF hn (negative_sound hF hm hd) he) h]; exact congrArg (fun n => Val.math (.int n)) (by omega)
        · cases h
      · cases h

/-- The product of two integers. -/
def Knowledge.times (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts (Value M) :=
  match integerOf v, integerOf w with
  | some n, some m => .ok (.math (.int (n * m)))
  | some n, none => match decide (n = 1), decide (n = 0) with
    | true, _ => .ok w
    | false, true => .ok (.math (.int 0))
    | false, false => K.valueOf .product (inOrder v w)
  | none, some m => match decide (m = 1), decide (m = 0) with
    | true, _ => .ok v
    | false, true => .ok (.math (.int 0))
    | false, false => K.valueOf .product (inOrder v w)
  | none, none => K.valueOf .product (inOrder v w)

theorem times_sound (hF : F.Knows K) {v w u : Value M} {n m : Int} (hv : F.val v = .math (.int n)) (hw : F.val w = .math (.int m)) (h : K.times v w = .ok u) :
    F.val u = .math (.int (n * m)) := by
  have made (h : K.valueOf .product (inOrder v w) = .ok u) : F.val u = .math (.int (n * m)) := by
    rcases inOrder_or v w with e | e <;> rw [e] at h
    · exact hF.valueOf h (by rw [List.map_cons, List.map_cons, List.map_nil, hv, hw]; rfl)
    · rw [Int.mul_comm]; exact hF.valueOf h (by rw [List.map_cons, List.map_cons, List.map_nil, hv, hw]; rfl)
  have known {v : Value M} {n k : Int} (hv : F.val v = .math (.int n)) (h : integerOf v = some k) : n = k := by
    rw [← integerOf_known (F := F) h, hv] at h; cases h; rfl
  unfold Knowledge.times at h
  split at h
  · next h₁ h₂ => cases h; rw [known hv h₁, known hw h₂]; rfl
  · next h₁ _ =>
    obtain rfl := known hv h₁
    split at h
    · next e => cases h; rw [of_decide_eq_true e, Int.one_mul]; exact hw
    · next e => cases h; rw [of_decide_eq_true e, Int.zero_mul]; rfl
    · exact made h
  · next _ h₂ =>
    obtain rfl := known hw h₂
    split at h
    · next e => cases h; rw [of_decide_eq_true e, Int.mul_one]; exact hv
    · next e => cases h; rw [of_decide_eq_true e, Int.mul_zero]; rfl
    · exact made h
  · exact made h

/-! ## Numbers and mathematical values -/

/-- 𝔽(_x_) of an integer. -/
def Knowledge.asNumber (K : Knowledge M.toSorts) (v : Value M) : Told M.toSorts (Value M) :=
  match integerOf v with
  | some n => .ok (.num (M.numOf (.int n)))
  | none => match K.madeOf v with
    | some (.toMath, [.sym r]) => match K.limits (.sym r) with
      | some (l, m) => match areExact l m with
        | true => .ok (.sym r)
        | false => K.valueOf .toNumber [v]
      | none => K.valueOf .toNumber [v]
    | _ => K.valueOf .toNumber [v]

/-- A Number that is an integer up to 2^53 is the Number of that integer. -/
theorem num_of_whole {x : M.Number} {n : Int} (hx : M.numView x = .real n) (h : n.natAbs ≤ 2 ^ 53) : M.numOf (.int n) = x :=
  EcmaEngine.ShortcutCorrect.Numbers.eq_of_view (EcmaEngine.ShortcutCorrect.Dates.view_int h) hx

theorem asNumber_sound (hF : F.Knows K) {v w : Value M} {n : Int} (hv : F.val v = .math (.int n)) (h : K.asNumber v = .ok w) : F.val w = .num (M.numOf (.int n)) := by
  have made (h : K.valueOf .toNumber [v] = .ok w) : F.val w = .num (M.numOf (.int n)) := hF.valueOf h (by rw [List.map_cons, List.map_nil, hv]; rfl)
  unfold Knowledge.asNumber at h
  split at h
  · next k hk => rw [← integerOf_known (F := F) hk, hv] at hk; cases hk; cases h; rfl
  · split at h
    · next r hm =>
      split at h
      · next l m hl =>
        split at h
        · next he =>
          cases h
          obtain ⟨k, hk, hb⟩ := limits_sound hF hl
          obtain ⟨x, e, hx⟩ := sym_integer hk
          have := hF.madeOf hm (w := .math (.int k)) (by rw [List.map_cons, List.map_nil, e]; simp only [Op.value, numMath_whole hx, Option.map_some])
          rw [hv] at this; cases this
          rw [e, num_of_whole hx (areExact_sound he hb)]
        · exact made h
      · exact made h
    · exact made h

/-- ℝ(_x_) of an unknown Number that is an integer. -/
def Knowledge.asMath (K : Knowledge M.toSorts) (v : Value M) : Told M.toSorts (Value M) :=
  match K.limits v with
  | some _ => match K.madeOf v with
    | some (.toNumber, [.real x]) => match K.limits (.real x) with
      | some (l, m) => match areExact l m with
        | true => .ok (.real x)
        | false => K.valueOf .toMath [v]
      | none => K.valueOf .toMath [v]
    | _ => K.valueOf .toMath [v]
  | none => .error none

theorem asMath_sound (hF : F.Knows K) {v w : Value M} {y : M.Number} (hv : F.val v = .num y) (h : K.asMath v = .ok w) : ∃ m, M.numMath y = some m ∧ F.val w = .math m := by
  unfold Knowledge.asMath at h
  split at h
  case h_2 => cases h
  next b hl =>
  obtain ⟨l, m⟩ := b
  obtain ⟨n, hn, _⟩ := limits_sound hF hl
  rw [hv] at hn
  have hy := wholeOf_iff.1 hn
  refine ⟨.int n, numMath_whole hy, ?_⟩
  have made (h : K.valueOf .toMath [v] = .ok w) : F.val w = .math (.int n) :=
    hF.valueOf h (by rw [List.map_cons, List.map_nil, hv]; simp only [Op.value, numMath_whole hy, Option.map_some])
  split at h
  · next x hm =>
    split at h
    · next l m hl =>
      split at h
      · next he =>
        cases h
        obtain ⟨k, hk, hb⟩ := limits_sound hF hl
        have := hF.madeOf hm (by rw [List.map_cons, List.map_nil, real_integer (limits_seen hF hl) hk]; rfl)
        rw [hv] at this; cases this
        rw [show integerOf (.num (M.numOf (.int k)) : Value M) = some k from integerOf_num (areExact_sound he hb)] at hn
        cases hn
        exact real_integer (limits_seen hF hl) hk
      · exact made h
    · exact made h
  · exact made h

/-! ## The order of integers and infinities -/

/-- How far an unknown integer is from another one. -/
def Knowledge.gap (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts (Value M) :=
  match K.negative w with
  | .ok u => K.sumOf v u
  | .error q => .error q

theorem gap_sound (hF : F.Knows K) {v w u : Value M} {n m : Int} (hv : F.val v = .math (.int n)) (hw : F.val w = .math (.int m)) (h : K.gap v w = .ok u) :
    F.val u = .math (.int (n - m)) := by
  unfold Knowledge.gap at h
  split at h
  · next t ht => rw [sumOf_sound hF hv (negative_sound hF hw ht) h, Int.sub_eq_add_neg]
  · cases h

/-- Whether an integer is less than another one, when both are mathematical values. Of two unknowns it is asked how far they are apart, and always of the same one from the other one. So
`i < n` and `i + 1 <= n` are one question, and where the answer is yes, `i + 1` is a place in a String with `n` code units. -/
def Knowledge.isAhead (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts Bool :=
  match K.place v, K.place w with
  | (some b, n), (some c, m) => match areOne b c, (match K.span v, K.span w with | some p, some q => areBefore p q | _, _ => none) with
    | true, _ => .ok (decide (n < m))
    | false, some yes => .ok yes
    | false, none => match areOne ((inOrder b c).headD b) b with
      | true => match K.gap b c with
        | .ok d => K.isLessThan d (m - n)
        | .error q => .error q
      | false => match K.gap c b with
        | .ok d => (K.isLessThan d (n - m + 1)).map not
        | .error q => .error q
  | _, _ => K.isBefore v w

theorem isAhead_sound (hF : F.Knows K) {v w : Value M} {n m : Int} (hv : F.val v = .math (.int n)) (hw : F.val w = .math (.int m)) {b : Bool} (h : K.isAhead v w = .ok b) :
    decide (n < m) = b := by
  have iv : integerOf (F.val v) = some n := by rw [hv]; rfl
  have iw : integerOf (F.val w) = some m := by rw [hw]; rfl
  have hn := place_math hF hv
  have hm := place_math hF hw
  unfold Knowledge.isAhead at h
  split at h
  · next c k d j e e' =>
    rw [e] at hn; rw [e'] at hm
    simp only at hn hm
    split at h
    · next ho =>
      cases h
      rw [areOne_eq ho, hm] at hn
      have hn := Math.int.inj (Val.math.inj hn)
      exact decide_eq_decide.2 (by omega)
    · next yes _ hs =>
      cases h
      split at hs
      · next p q hp hq => exact areBefore_sound (span_sound hF iv hp) (span_sound hF iw hq) hs
      · cases hs
    · split at h
      · split at h
        · next u hu =>
          have gap := gap_sound hF hn hm hu
          rw [← isLessThan_sound hF (by rw [gap]; rfl) h]; exact decide_eq_decide.2 (by omega)
        · cases h
      · split at h
        · next u hu =>
          have gap := gap_sound hF hm hn hu
          obtain ⟨a, ha, rfl⟩ := map_ok h
          rw [← isLessThan_sound hF (by rw [gap]; rfl) ha, ← decide_not]; exact decide_eq_decide.2 (by omega)
        · cases h
  · exact isBefore_sound hF iv iw (by rw [hv, hw]; exact .integers _ _) h

/-- Whether a mathematical value is less than another one, when that is known: of two integers, or of an integer and an infinity (§5.2.6). -/
def Knowledge.precedes (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts Bool :=
  match K.isInteger v, K.isInteger w with
  | true, true => K.isAhead v w
  | true, false => match w with
    | .math .posInf => .ok true
    | .math .negInf => .ok false
    | _ => .error none
  | false, true => match v with
    | .math .negInf => .ok true
    | .math .posInf => .ok false
    | _ => .error none
  | false, false => match v, w with
    | .math a, .math b => .ok (a.lt b)
    | _, _ => .error none

theorem precedes_sound (hF : F.Knows K) {v w : Value M} {a b : Math} (hv : F.val v = .math a) (hw : F.val w = .math b) {r : Bool} (h : K.precedes v w = .ok r) : a.lt b = r := by
  unfold Knowledge.precedes at h
  split at h
  · next h₁ h₂ =>
    obtain ⟨n, hn⟩ := isInteger_sound hF h₁
    obtain ⟨m, hm⟩ := isInteger_sound hF h₂
    rw [hv] at hn; rw [hw] at hm; cases hn; cases hm
    rw [← isAhead_sound hF hv hw h]
    exact Math.intLt_eq n m
  · next h₁ _ =>
    obtain ⟨n, hn⟩ := isInteger_sound hF h₁
    rw [hv] at hn; cases hn
    split at h <;> cases h <;> cases hw <;> rfl
  · next _ h₂ =>
    obtain ⟨m, hm⟩ := isInteger_sound hF h₂
    rw [hw] at hm; cases hm
    split at h <;> cases h <;> cases hv <;> rfl
  · split at h
    · cases h; cases hv; cases hw; rfl
    · cases h

/-- Whether two mathematical values are the same one, when that is known. For two unknowns these are two questions. -/
def Knowledge.coincide (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts Bool :=
  match K.isInteger v, K.isInteger w with
  | true, true => match K.isEqual v w with
    | .error none => match K.isAhead v w with
      | .ok true => .ok false
      | .ok false => (K.isAhead w v).map not
      | .error q => .error q
    | r => r
  | true, false => match w with
    | .math _ => .ok false
    | _ => .error none
  | false, true => match v with
    | .math _ => .ok false
    | _ => .error none
  | false, false => match v, w with
    | .math a, .math b => .ok (Math.same a b)
    | _, _ => .error none

theorem same_integers (n m : Int) : Math.same (.int n) (.int m) = decide (n = m) := by
  rw [Bool.eq_iff_iff, Math.same_iff, decide_eq_true_eq]; exact ⟨Math.int.inj, congrArg Math.int⟩

theorem coincide_sound (hF : F.Knows K) {v w : Value M} {a b : Math} (hv : F.val v = .math a) (hw : F.val w = .math b) {r : Bool} (h : K.coincide v w = .ok r) : Math.same a b = r := by
  have other {v : Value M} {a : Math} {n : Int} (e : F.val v = .math a) (hn : K.isInteger v = false) (hm : ∃ c, v = .math c) : Math.same a (.int n) = false ∧ Math.same (.int n) a = false := by
    obtain ⟨c, rfl⟩ := hm
    cases e
    cases a <;> first
      | (cases hn; done)
      | (constructor <;> (rw [Bool.eq_false_iff, Ne, Math.same_iff]; exact nofun))
  unfold Knowledge.coincide at h
  split at h
  · next h₁ h₂ =>
    obtain ⟨n, hn⟩ := isInteger_sound hF h₁
    obtain ⟨m, hm⟩ := isInteger_sound hF h₂
    rw [hv] at hn; rw [hw] at hm; cases hn; cases hm
    have iv : integerOf (F.val v) = some n := by rw [hv]; rfl
    have iw : integerOf (F.val w) = some m := by rw [hw]; rfl
    rw [same_integers]
    split at h
    · split at h
      · next hb => cases h; have := of_decide_eq_true (isAhead_sound hF hv hw hb); exact decide_eq_false (by omega)
      · next hb =>
        have := of_decide_eq_false (isAhead_sound hF hv hw hb)
        obtain ⟨c, hc, rfl⟩ := map_ok h
        rw [← isAhead_sound hF hw hv hc, ← decide_not]
        exact decide_eq_decide.2 (by omega)
      · cases h
    · exact isEqual_sound hF iv iw h
  · next h₁ h₂ =>
    obtain ⟨n, hn⟩ := isInteger_sound hF h₁
    rw [hv] at hn; cases hn
    split at h
    · cases h; exact (other hw h₂ ⟨_, rfl⟩).2
    · cases h
  · next h₁ h₂ =>
    obtain ⟨n, hn⟩ := isInteger_sound hF h₂
    rw [hw] at hn; cases hn
    split at h
    · cases h; exact (other hv h₁ ⟨_, rfl⟩).1
    · cases h
  · split at h
    · cases h; cases hv; cases hw; rfl
    · cases h

theorem compareValues_math (op : Notation.Compare) (a b : Math) : compareValues op (.math a : Value M) (.math b) = .ok (match op with
    | .lt => a.lt b | .le => a.le b | .gt => b.lt a | .ge => b.le a | .eq => Math.same a b | .ne => !Math.same a b) := by
  cases a <;> cases op <;> rfl

/-- "`v` < `w`" and the like (§5.2.6) of two mathematical values, when that is known. -/
def Knowledge.compareQuantities (K : Knowledge M.toSorts) (op : Notation.Compare) (v w : Value M) : Told M.toSorts Bool :=
  match op with
  | .lt => K.precedes v w
  | .gt => K.precedes w v
  | .le => (K.precedes w v).map not
  | .ge => (K.precedes v w).map not
  | .eq => K.coincide v w
  | .ne => (K.coincide v w).map not

theorem compareQuantities_sound (hF : F.Knows K) {op : Notation.Compare} {v w : Value M} {a b : Math} (hv : F.val v = .math a) (hw : F.val w = .math b) {r : Bool}
    (h : K.compareQuantities op v w = .ok r) : compareValues op (F.val v) (F.val w) = .ok r := by
  rw [hv, hw, compareValues_math]
  cases op with
  | lt => exact congrArg Except.ok (precedes_sound hF hv hw h)
  | gt => exact congrArg Except.ok (precedes_sound hF hw hv h)
  | le => obtain ⟨c, hc, rfl⟩ := map_ok h; exact congrArg (fun b => Except.ok !b) (precedes_sound hF hw hv hc)
  | ge => obtain ⟨c, hc, rfl⟩ := map_ok h; exact congrArg (fun b => Except.ok !b) (precedes_sound hF hv hw hc)
  | eq => exact congrArg Except.ok (coincide_sound hF hv hw h)
  | ne => obtain ⟨c, hc, rfl⟩ := map_ok h; exact congrArg (fun b => Except.ok !b) (coincide_sound hF hv hw hc)

/-- min(_v_, _w_) and max(_v_, _w_) (§5.2.6), which are one of the two. -/
def Knowledge.least (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts (Value M) := (K.precedes w v).map fun b => match b with | true => w | false => v
def Knowledge.most (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts (Value M) := (K.precedes v w).map fun b => match b with | true => w | false => v

theorem least_sound (hF : F.Knows K) {v w u : Value M} {a b : Math} (hv : F.val v = .math a) (hw : F.val w = .math b) (h : K.least v w = .ok u) : F.val u = .math (a.min b) := by
  obtain ⟨c, hc, rfl⟩ := map_ok h
  have := precedes_sound hF hw hv hc
  unfold Math.min
  cases c with
  | true => rw [ite_eq_left this]; exact hw
  | false => rw [ite_eq_right (by rw [this]; exact nofun)]; exact hv

theorem most_sound (hF : F.Knows K) {v w u : Value M} {a b : Math} (hv : F.val v = .math a) (hw : F.val w = .math b) (h : K.most v w = .ok u) : F.val u = .math (a.max b) := by
  obtain ⟨c, hc, rfl⟩ := map_ok h
  have := precedes_sound hF hv hw hc
  unfold Math.max
  cases c with
  | true => rw [ite_eq_left this]; exact hw
  | false => rw [ite_eq_right (by rw [this]; exact nofun)]; exact hv

/-- The same of some values, one after the other. -/
def folded (f : Value M → Value M → Told M.toSorts (Value M)) : Value M → List (Value M) → Told M.toSorts (Value M)
  | v, [] => .ok v
  | v, w :: ws => match f v w with
    | .ok u => folded f u ws
    | .error q => .error q

theorem folded_sound (hF : F.Knows K) {f : Value M → Value M → Told M.toSorts (Value M)} {g : Math → Math → Math}
    (hf : ∀ {v w u : Value M} {a b : Math}, F.val v = .math a → F.val w = .math b → f v w = .ok u → F.val u = .math (g a b)) :
    ∀ {vs : List (Value M)} {v u : Value M} {a : Math}, F.val v = .math a → vs.all K.isQuantity = true → folded f v vs = .ok u → ∃ b, Prim.fold g a (vs.map F.val) = some b ∧ F.val u = .math b
  | [], _, _, a, hv, _, h => by cases h; exact ⟨a, rfl, hv⟩
  | w :: ws, v, u, a, hv, hs, h => by
    rw [List.all_cons, Bool.and_eq_true] at hs
    obtain ⟨b, hw⟩ := isQuantity_sound hF hs.1
    unfold folded at h
    split at h
    · next t ht =>
      obtain ⟨c, hc, hu⟩ := folded_sound hF hf (hf hv hw ht) hs.2 h
      exact ⟨c, by rw [List.map_cons, hw]; exact hc, hu⟩
    · cases h

/-! ## The primitives -/

/-- What a primitive about numbers gives when some integers among its arguments are unknown. -/
def Knowledge.ofNumbers (K : Knowledge M.toSorts) (p : Notation.Prim) (vs : List (Value M)) : Told M.toSorts (Value M) :=
  match p, vs with
  | .add, [v, w] => match K.isInteger v && K.isInteger w with
    | true => K.plus v w
    | false => .error none
  | .sub, [v, w] => match K.isInteger v && K.isInteger w with
    | true => K.difference v w
    | false => .error none
  | .mul, [v, w] => match K.isInteger v && K.isInteger w with
    | true => K.times v w
    | false => .error none
  | .min, v :: vs => match K.isQuantity v && vs.all K.isQuantity with
    | true => folded K.least v vs
    | false => .error none
  | .max, v :: vs => match K.isQuantity v && vs.all K.isQuantity with
    | true => folded K.most v vs
    | false => .error none
  | .clamp, [v, a, b] => match K.isQuantity v && K.isQuantity a && K.isQuantity b with
    | true => match K.most v a with
      | .ok u => K.least u b
      | .error q => .error q
    | false => .error none
  | .toNumber, [v] => match K.isInteger v with
    | true => K.asNumber v
    | false => .error none
  | .toMath, [v] => match K.isNumber v with
    | true => K.asMath v
    | false => .error none
  | .truncate, [v] | .floor, [v] => match K.isInteger v with
    | true => .ok v
    | false => .error none
  | .numericValue, [v] => match K.isInteger v with
    | true => match K.isAhead v (.math (.int 0)) with
      | .ok false => .ok v
      | .ok true => .error none
      | .error q => .error q
    | false => .error none
  | .abs, [v] => match K.isInteger v with
    | true => match K.isAhead v (.math (.int 0)) with
      | .ok true => K.negative v
      | .ok false => .ok v
      | .error q => .error q
    | false => .error none
  | .modulo, [v, w] => match K.isInteger v && K.isInteger w with
    | true => match K.isAhead v (.math (.int 0)), K.isAhead v w with
      | .ok false, .ok true => .ok v
      | .error q, _ | _, .error q => .error q
      | _, _ => .error none
    | false => .error none
  | _, _ => .error none

/-- spec 025 FR4, FR6: what is said of integers that are unknown is what the primitive gives for the integers that they are. -/
theorem ofNumbers_sound (hF : F.Knows K) {p : Notation.Prim} {vs : List (Value M)} {v : Value M} (h : K.ofNumbers p vs = .ok v) (E : Env M) (τ : M.Store) :
    Prim.run p E (vs.map F.val) τ = .ok (F.val v) τ := by
  have both {v w : Value M} (h : (K.isInteger v && K.isInteger w) = true) : ∃ n m, F.val v = .math (.int n) ∧ F.val w = .math (.int m) := by
    rw [Bool.and_eq_true] at h
    obtain ⟨n, hn⟩ := isInteger_sound hF h.1
    obtain ⟨m, hm⟩ := isInteger_sound hF h.2
    exact ⟨n, m, hn, hm⟩
  have defined {x : Option Math} {a : Math} (hx : x = some a) (e : F.val v = .math a) : Prim.defined x τ = Res.ok (F.val v) τ := by rw [hx, e]; rfl
  unfold Knowledge.ofNumbers at h
  split at h
  · split at h
    · next hi => obtain ⟨n, m, hv, hw⟩ := both hi; rw [List.map_cons, List.map_cons, List.map_nil, hv, hw, plus_sound hF hv hw h]; rfl
    · cases h
  · split at h
    · next hi =>
      obtain ⟨n, m, hv, hw⟩ := both hi
      rw [List.map_cons, List.map_cons, List.map_nil, hv, hw, difference_sound hF hv hw h, Int.sub_eq_add_neg]; rfl
    · cases h
  · split at h
    · next hi => obtain ⟨n, m, hv, hw⟩ := both hi; rw [List.map_cons, List.map_cons, List.map_nil, hv, hw, times_sound hF hv hw h]; rfl
    · cases h
  · next u us =>
    split at h
    · next hq =>
      rw [Bool.and_eq_true] at hq
      obtain ⟨a, ha⟩ := isQuantity_sound hF hq.1
      obtain ⟨b, hb, e⟩ := folded_sound hF (least_sound hF) ha hq.2 h
      rw [List.map_cons, ha]; exact defined hb e
    · cases h
  · next u us =>
    split at h
    · next hq =>
      rw [Bool.and_eq_true] at hq
      obtain ⟨a, ha⟩ := isQuantity_sound hF hq.1
      obtain ⟨b, hb, e⟩ := folded_sound hF (most_sound hF) ha hq.2 h
      rw [List.map_cons, ha]; exact defined hb e
    · cases h
  · next u a b =>
    split at h
    · next hq =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at hq
      obtain ⟨x, hx⟩ := isQuantity_sound hF hq.1.1
      obtain ⟨y, hy⟩ := isQuantity_sound hF hq.1.2
      obtain ⟨z, hz⟩ := isQuantity_sound hF hq.2
      split at h
      · next t ht => rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, hx, hy, hz, least_sound hF (most_sound hF hx hy ht) hz h]; rfl
      · cases h
    · cases h
  · split at h
    · next hi => obtain ⟨n, hn⟩ := isInteger_sound hF hi; rw [List.map_cons, List.map_nil, hn, asNumber_sound hF hn h]; rfl
    · cases h
  · split at h
    · next hi =>
      obtain ⟨x, hx⟩ := isNumber_sound hF hi
      obtain ⟨m, hm, e⟩ := asMath_sound hF hx h
      rw [List.map_cons, List.map_nil, hx]; exact defined hm e
    · cases h
  · split at h
    · next hi => cases h; obtain ⟨n, hn⟩ := isInteger_sound hF hi; rw [List.map_cons, List.map_nil, hn]; rfl
    · cases h
  · split at h
    · next hi => cases h; obtain ⟨n, hn⟩ := isInteger_sound hF hi; rw [List.map_cons, List.map_nil, hn]; rfl
    · cases h
  · split at h
    · next hi =>
      obtain ⟨n, hn⟩ := isInteger_sound hF hi
      split at h
      · next hb =>
        cases h
        have := of_decide_eq_false (isAhead_sound hF hn (show F.val (.math (.int 0)) = .math (.int 0) from rfl) hb)
        obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ n by omega)
        rw [List.map_cons, List.map_nil, hn]; rfl
      · cases h
      · cases h
    · cases h
  · split at h
    · next hi =>
      obtain ⟨n, hn⟩ := isInteger_sound hF hi
      have zero : F.val (.math (.int 0)) = .math (.int 0) := rfl
      rw [List.map_cons, List.map_nil, hn]
      split at h
      · next hb =>
        have := of_decide_eq_true (isAhead_sound hF hn zero hb)
        rw [negative_sound hF hn h]
        show Prim.pure (.math (.int n.natAbs)) τ = _
        rw [show (n.natAbs : Int) = -n by omega]; rfl
      · next hb =>
        cases h
        have := of_decide_eq_false (isAhead_sound hF hn zero hb)
        rw [hn]
        show Prim.pure (.math (.int n.natAbs)) τ = _
        rw [show (n.natAbs : Int) = n by omega]; rfl
      · cases h
    · cases h
  · split at h
    · next hi =>
      obtain ⟨n, m, hv, hw⟩ := both hi
      have zero : F.val (.math (.int 0)) = .math (.int 0) := rfl
      split at h
      · next h₀ h₁ =>
        cases h
        have h₀ := of_decide_eq_false (isAhead_sound hF hv zero h₀)
        have h₁ := of_decide_eq_true (isAhead_sound hF hv hw h₁)
        rw [List.map_cons, List.map_cons, List.map_nil, hv, hw]
        refine (defined (x := Math.modulo (.int n) (.int m)) ?_ hv).trans (by rw [hv])
        show (if m = 0 then none else some (Math.int (Int.fmod n m))) = _
        rw [ite_eq_right (by omega), Int.fmod_eq_emod_of_nonneg _ (by omega), Int.emod_eq_of_lt (by omega) h₁]
      · cases h
      · cases h
      · cases h
    · cases h
  · cases h

end Facts
