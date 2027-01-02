import Facts.Calculating
import Facts.Comparing
import Facts.Questions
import Facts.Rounding
import Facts.Terms
import Facts.Text

/-!
# What algorithms of the standard return for unknown arguments

A `Summary` says what an algorithm returns, so that a run with unknowns doesn't have to go through its steps, where it would have to know which value it has. It is
`Right` about a program when the steps of that program return this for all values that the unknowns can have, and leave nothing behind but new Lists (spec 025 FR5). Where
that depends on a question, such as whether a Number is less than another one, it is asked what the answer is here (spec 025 FR6).
-/

namespace Facts

open Ecma Ecma.Machine
open EcmaEngine.ShortcutCorrect (EndsIn)
open EcmaEngine.ShortcutCorrect.Dates (test_is eval_var eval_prim evalArgs_one)
open EcmaEngine.ShortcutCorrect.Numbers (HasNumbers)

variable {M : Model}

/-- What an algorithm returns for some arguments, if that is known. -/
structure Summary (M : Model) where
  alg : AlgId
  answer : Knowledge M.toSorts → List (Value M) → Told M.toSorts (Value M)
  /-- The lowest bits of the name. Names are large numbers, so these are compared first. -/
  low : UInt64 := alg.toUInt64

/-- The steps of the program return what the summary says. -/
def Summary.Right (s : Summary M) (P : Machine.Program) : Prop :=
  ∀ {F : Filling M.toSorts} {K : Knowledge M.toSorts}, F.Knows K → ∀ {vs : List (Value M)} {v : Value M}, s.answer K vs = .ok v →
    ∀ (H : HostOps M) (cx : List Ref) (ag : Ref) (σ : M.Store), EndsIn P H cx ag σ s.alg (vs.map F.val) fun w τ => w = F.val v ∧ Adds σ τ

variable {F : Filling M.toSorts} {K : Knowledge M.toSorts}

/-- When the steps end with a value and the store as it was, and that is the value of the summary. -/
theorem ends_right {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ : M.Store} {a : AlgId} {vs : List (Value M)} {u v : Value M}
    (h : EndsIn P H cx ag σ a vs fun w τ => w = u ∧ τ = σ) (hv : F.val v = u) : EndsIn P H cx ag σ a vs fun w τ => w = F.val v ∧ Adds σ τ :=
  h.imp fun _ _ ⟨e, e'⟩ => ⟨e.trans hv.symm, e' ▸ .none⟩

/-! ## Numbers -/

/-- Whether an operation on two Numbers gives the same for them in either order. -/
def Op.commutes : Op → Bool
  | .sum | .product | .bits .and | .bits .xor | .bits .or => true
  | _ => false

/-- The arguments of an operation on two Numbers. Where their order doesn't matter it is always the same one, so that `1 + n` and `n + 1` are one term. -/
def Op.args (op : Op) (v w : Value M) : List (Value M) :=
  match op.commutes with
  | true => inOrder v w
  | false => [v, w]

theorem Op.value_args (op : Op) {v w : Value M} {x y : M.Number} (hv : F.val v = .num x) (hw : F.val w = .num y) :
    op.value ((op.args v w).map F.val) = op.value [.num x, .num y] := by
  unfold Op.args
  split
  · next hc =>
    rcases inOrder_or v w with e | e <;> rw [e, List.map_cons, List.map_cons, List.map_nil, hv, hw]
    have land : Nat.land (bits32 y) (bits32 x) = Nat.land (bits32 x) (bits32 y) := Nat.and_comm ..
    have lxor : Nat.xor (bits32 y) (bits32 x) = Nat.xor (bits32 x) (bits32 y) := Nat.xor_comm ..
    have lor : Nat.lor (bits32 y) (bits32 x) = Nat.lor (bits32 x) (bits32 y) := Nat.or_comm ..
    cases op with
    | sum => simp only [Op.value, numAdd_comm y x]
    | product => simp only [Op.value, numMul_comm y x]
    | bits k => cases k <;> first
      | (cases hc; done)
      | simp only [Op.value, Bits.value, land, lxor, lor]
    | _ => cases hc
  · rw [List.map_cons, List.map_cons, List.map_nil, hv, hw]

/-- An operation on two Numbers that gives a Number, when one of them is unknown. -/
def Summary.ofTwo (alg : AlgId) (op : Op) : Summary M where
  alg
  answer K vs := match vs with
    | [v, w] => match K.clear v && K.clear w, K.isNumber v && K.isNumber w with
      | false, true => K.valueOf op (op.args v w)
      | _, _ => .error none
    | _ => .error none

theorem Summary.ofTwo_right {P : Machine.Program} {alg : AlgId} {op : Op} {f : M.Number → M.Number → M.Number} (hv : ∀ x y, op.value [.num x, .num y] = some (.num (f x y)))
    (steps : ∀ {H : HostOps M} {cx : List Ref} {ag : Ref} {σ : M.Store} (x y : M.Number), EndsIn P H cx ag σ alg [.num x, .num y] fun v σ' => v = .num (f x y) ∧ σ' = σ) :
    (Summary.ofTwo (M := M) alg op).Right P := by
  intro F K hF vs v h H cx ag σ
  simp only [Summary.ofTwo] at h
  split at h
  · next a b =>
    split at h
    · next hn =>
      rw [Bool.and_eq_true] at hn
      obtain ⟨x, hx⟩ := isNumber_sound hF hn.1
      obtain ⟨y, hy⟩ := isNumber_sound hF hn.2
      rw [List.map_cons, List.map_cons, List.map_nil, hx, hy]
      exact ends_right (steps x y) (hF.valueOf h ((op.value_args hx hy).trans (hv x y)))
    · cases h
  · cases h

/-- An operation on an unknown Number that gives a Number. -/
def Summary.ofOne (alg : AlgId) (op : Op) : Summary M where
  alg
  answer K vs := match vs with
    | [v] => match K.clear v, K.isNumber v with
      | false, true => K.valueOf op [v]
      | _, _ => .error none
    | _ => .error none

theorem Summary.ofOne_right {P : Machine.Program} {alg : AlgId} {op : Op} {f : M.Number → M.Number} (hv : ∀ x, op.value [.num x] = some (.num (f x)))
    (steps : ∀ {H : HostOps M} {cx : List Ref} {ag : Ref} {σ : M.Store} (x : M.Number), EndsIn P H cx ag σ alg [.num x] fun v σ' => v = .num (f x) ∧ σ' = σ) :
    (Summary.ofOne (M := M) alg op).Right P := by
  intro F K hF vs v h H cx ag σ
  simp only [Summary.ofOne] at h
  split at h
  · next a =>
    split at h
    · next hn =>
      obtain ⟨x, hx⟩ := isNumber_sound hF hn
      rw [List.map_cons, List.map_nil, hx]
      exact ends_right (steps x) (hF.valueOf h (by rw [List.map_cons, List.map_nil, hx]; exact hv x))
    · cases h
  · cases h

/-- A function of Math with one parameter (§21.3.2), for an unknown Number. What it is called with comes after the *this* value and NewTarget. -/
def Summary.ofMath (alg : AlgId) (op : Op) : Summary M where
  alg
  answer K vs := match vs with
    | [_, _, v] => match K.clear v, K.isNumber v with
      | false, true => (K.valueOf op [v]).map Val.normal
      | _, _ => .error none
    | _ => .error none

theorem Summary.ofMath_right {P : Machine.Program} {alg : AlgId} {op : Op} {f : M.Number → M.Number} (hv : ∀ x, op.value [.num x] = some (.num (f x)))
    (steps : ∀ {H : HostOps M} {cx : List Ref} {ag : Ref} {σ : M.Store} (this new : Value M) (x : M.Number),
      EndsIn P H cx ag σ alg [this, new, .num x] fun v σ' => v = .normal (.num (f x)) ∧ σ' = σ) : (Summary.ofMath (M := M) alg op).Right P := by
  intro F K hF vs v h H cx ag σ
  simp only [Summary.ofMath] at h
  split at h
  · next a b c =>
    split at h
    · next hn =>
      obtain ⟨x, hx⟩ := isNumber_sound hF hn
      obtain ⟨t, ht, rfl⟩ := map_ok h
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, hx]
      refine ends_right (steps _ _ x) ?_
      show Val.normal (F.val t) = _
      rw [hF.valueOf ht (by rw [List.map_cons, List.map_nil, hx]; exact hv x)]
    · cases h
  · cases h

/-- ToString (§7.1.17) of an unknown Number. -/
def Summary.text : Summary M where
  alg := n%"ToString"
  answer K vs := match vs with
    | [.sym r] => match K.isNumber (.sym r) with
      | true => (K.valueOf .text [.sym r]).map Val.normal
      | false => .error none
    | _ => .error none

theorem Summary.text_right {P : Machine.Program} (has : HasNumbers P) (room : 100 ≤ M.limits.stringLength) : (Summary.text (M := M)).Right P := by
  intro F K hF vs v h H cx ag σ
  simp only [Summary.text] at h
  split at h
  · next r =>
    split at h
    · next hr =>
      obtain ⟨t, ht, rfl⟩ := map_ok h
      obtain ⟨x, hx⟩ := isNumber_sound hF hr
      have made := hF.valueOf ht (w := .str (M.strOfUnits (numberUnits x))) (by rw [List.map_cons, List.map_nil, hx]; rfl)
      rw [List.map_cons, List.map_nil, hx]
      refine (string_of_number has.keys room x).imp fun w τ ⟨e, adds⟩ => ⟨?_, adds⟩
      rw [e]
      show _ = Val.normal (F.val t)
      rw [made]
    · cases h
  · cases h

/-- Number::toString (§6.1.6.1.20) of an unknown Number with the radix 10, for whoever calls it without ToString. -/
def Summary.numberText : Summary M where
  alg := n%"Number::toString"
  answer K vs := match vs with
    | [.sym r, .math (.int (.ofNat 10))] => match K.isNumber (.sym r) with
      | true => K.valueOf .text [.sym r]
      | false => .error none
    | _ => .error none

theorem Summary.numberText_right {P : Machine.Program} (has : HasNumbers P) (room : 100 ≤ M.limits.stringLength) : (Summary.numberText (M := M)).Right P := by
  intro F K hF vs v h H cx ag σ
  simp only [Summary.numberText] at h
  split at h
  · next r =>
    split at h
    · next hr =>
      obtain ⟨x, hx⟩ := isNumber_sound hF hr
      have made := hF.valueOf h (w := .str (M.strOfUnits (numberUnits x))) (by rw [List.map_cons, List.map_nil, hx]; rfl)
      rw [List.map_cons, List.map_cons, List.map_nil, hx, made]
      exact number_text has.keys room x
    · cases h
  · cases h

/-! ## Comparisons -/

/-- Whether a Number is less than another one, or a String comes before another one, when not both are known. Of *NaN* it is *undefined*. -/
def Knowledge.less (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts (Value M) :=
  match K.clear v && K.clear w, K.isNumber v && K.isNumber w, K.isText v && K.isText w with
  | false, true, _ => match K.isNaN v, K.isNaN w with
    | .ok true, _ | _, .ok true => .ok .undefined
    | .error e, _ | _, .error e => .error e
    | .ok false, .ok false => (K.isLess v w).map .bool
  | false, false, true => (K.answer .less [v, w]).map .bool
  | _, _, _ => .error none

/-- What the steps return, for the values that two Numbers or two Strings have. -/
inductive IsLess (F : Filling M.toSorts) (v w u : Value M) : Prop where
  | numbers {x y : M.Number} (hv : F.val v = .num x) (hw : F.val w = .num y) (hu : F.val u = numbersLess x y)
  | strings {s t : M.Str} (hv : F.val v = .str s) (hw : F.val w = .str t) (hu : F.val u = .bool (unitsLess (M.strUnits s) (M.strUnits t)))

theorem less_sound (hF : F.Knows K) {v w u : Value M} (h : K.less v w = .ok u) : IsLess F v w u := by
  have answers {u : Value M} (h : (K.answer .less [v, w]).map .bool = .ok u) {b : Bool} (hb : Op.less.value [F.val v, F.val w] = some (.bool b)) : F.val u = .bool b := by
    obtain ⟨c, hc, rfl⟩ := map_ok h
    rw [hF.answer hc hb]; rfl
  unfold Knowledge.less at h
  split at h
  · next hn =>
    rw [Bool.and_eq_true] at hn
    obtain ⟨x, ex⟩ := isNumber_sound hF hn.1
    obtain ⟨y, ey⟩ := isNumber_sound hF hn.2
    refine .numbers ex ey ?_
    rw [ex, ey] at answers
    have nan {v : Value M} {x : M.Number} {b : Bool} (e : F.val v = .num x) (h : K.isNaN v = .ok b) : M.numIs x M.numNaN = b := by
      have := isNaN_sound hF h; rw [e] at this; exact this
    unfold numbersLess
    split at h
    · next hn => cases h; rw [nan ex hn]; rfl
    · next hn _ => cases h; rw [nan ey hn, Bool.or_true]; rfl
    · cases h
    · cases h
    · next hv hw =>
      rw [nan ex hv, nan ey hw]
      obtain ⟨c, hc, rfl⟩ := map_ok h
      rw [isLess_sound hF ex ey hc]; rfl
  · next _ hn =>
    rw [Bool.and_eq_true] at hn
    obtain ⟨s, ex⟩ := isText_sound hF hn.1
    obtain ⟨t, ey⟩ := isText_sound hF hn.2
    rw [ex, ey] at answers
    exact .strings ex ey (answers h rfl)
  · cases h

/-- IsLessThan (§7.2.12) of two Numbers or of two Strings. -/
def Summary.less : Summary M where
  alg := n%"IsLessThan"
  answer K vs := match vs with
    | [v, w, .bool _] => (K.less v w).map Val.normal
    | _ => .error none

theorem Summary.less_right {P : Machine.Program} (has : HasNumbers P) : (Summary.less (M := M)).Right P := by
  intro F K hF vs v h H cx ag σ
  simp only [Summary.less] at h
  split at h
  · next a b first =>
    obtain ⟨u, hu, rfl⟩ := map_ok h
    have normal (u : Value M) : F.val (.normal u) = .normal (F.val u) := rfl
    rcases less_sound hF hu with ⟨ha, hb, hu⟩ | ⟨ha, hb, hu⟩ <;> simp only [List.map_cons, List.map_nil, ha, hb]
    · exact ends_right (EcmaEngine.ShortcutCorrect.Numbers.is_less has _ _ first) (by rw [normal, hu])
    · exact ends_right (strings_less has _ _ first) (by rw [normal, hu])
  · cases h

/-- Number::lessThan (§6.1.6.1.12), for whoever calls it without IsLessThan. -/
def Summary.lessThan : Summary M where
  alg := n%"Number::lessThan"
  answer K vs := match vs with
    | [v, w] => match K.isNumber v with
      | true => K.less v w
      | false => .error none
    | _ => .error none

theorem Summary.lessThan_right {P : Machine.Program} (has : HasNumbers P) : (Summary.lessThan (M := M)).Right P := by
  intro F K hF vs v h H cx ag σ
  simp only [Summary.lessThan] at h
  split at h
  · next a b =>
    split at h
    · next hn =>
      rcases less_sound hF h with ⟨ha, hb, hu⟩ | ⟨ha, _, _⟩
      · simp only [List.map_cons, List.map_nil, ha, hb]
        exact ends_right (EcmaEngine.ShortcutCorrect.Numbers.less_than has _ _) hu
      · obtain ⟨x, hx⟩ := isNumber_sound hF hn
        rw [ha] at hx; cases hx
    · cases h
  · cases h

/-- Whether a Number or a String is taken for *true* (§7.1.2), when that is known: whether it is none of 0, *-0* and *NaN*, or whether it isn't empty. -/
def Knowledge.truth (K : Knowledge M.toSorts) (v : Value M) : Told M.toSorts Bool :=
  match K.isNumber v, K.isText v with
  | true, _ => otherwise ((K.ofIntegers v (.math (.int 0)) (K.isEqual v (.math (.int 0)))).map not) (K.answer .truth [v])
  | false, true => (K.isEmpty v).map not
  | false, false => .error none

theorem truth_sound (hF : F.Knows K) {v : Value M} {b : Bool} (h : K.truth v = .ok b) :
    (∃ x, F.val v = .num x ∧ (!(isZero x || M.numIs x M.numNaN)) = b) ∨ ∃ s, F.val v = .str s ∧ (!(M.strUnits s).isEmpty) = b := by
  unfold Knowledge.truth at h
  split at h
  · next hn =>
    obtain ⟨x, hx⟩ := isNumber_sound hF hn
    refine .inl ⟨x, hx, ?_⟩
    rcases otherwise_ok h with h | h
    · obtain ⟨c, hc, rfl⟩ := map_ok h
      obtain ⟨hc, n, m, hn, hm⟩ := ofIntegers_ok hF hc
      cases hm
      rw [← isEqual_sound hF hn (m := 0) rfl hc]
      rw [hx] at hn
      rw [isZero_integer (wholeOf_iff.1 hn), numIs_nan (wholeOf_iff.1 hn), Bool.or_false]
    · exact hF.answer h (by rw [List.map_cons, List.map_nil, hx]; rfl)
  · next ht =>
    obtain ⟨s, hs⟩ := isText_sound hF ht
    refine .inr ⟨s, hs, ?_⟩
    obtain ⟨c, hc, rfl⟩ := map_ok h
    rw [← isEmpty_sound hF hs hc]
    cases M.strUnits s <;> rfl
  · cases h

/-- ToBoolean (§7.1.2) of an unknown Number or String. -/
def Summary.truth : Summary M where
  alg := n%"ToBoolean"
  answer K vs := match vs with
    | [.sym r] => (K.truth (.sym r)).map .bool
    | _ => .error none

theorem Summary.truth_right {P : Machine.Program} (has : HasSteps P) : (Summary.truth (M := M)).Right P := by
  intro F K hF vs v h H cx ag σ
  simp only [Summary.truth] at h
  split at h
  · next r =>
    obtain ⟨b, hb, rfl⟩ := map_ok h
    rw [List.map_cons, List.map_nil]
    rcases truth_sound hF hb with ⟨x, hx, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [hx]; exact ends_right (truth_of_number has x) rfl
    · rw [hs]; exact ends_right (truth_of_string has s) rfl
  · cases h

/-! ## Integers -/

/-- ToIntegerOrInfinity (§7.1.5) of an unknown Number that is an integer: that integer. Its steps ask whether the Number is 0, but what they return is the same then. -/
def Summary.toInteger : Summary M where
  alg := n%"ToIntegerOrInfinity"
  answer K vs := match vs with
    | [v] => match K.clear v, K.isNumber v, K.limits v with
      | false, true, some _ => (K.asMath v).map Val.normal
      | _, _, _ => .error none
    | _ => .error none

/-- The steps return it. -/
theorem integer_of {P : Machine.Program} (has : HasSteps P) {H : HostOps M} {cx : List Ref} {ag : Ref} {σ : M.Store} {x : M.Number} {n : Int} (hx : M.numView x = .real n) :
    EndsIn P H cx ag σ n%"ToIntegerOrInfinity" [.num x] fun v σ' => v = .normal (.math (.int n)) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"ToIntegerOrInfinity") (by decide)
  have whole := numMath_whole hx
  refine ⟨_, has.others n%"ToIntegerOrInfinity" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (EcmaEngine.ShortcutCorrect.Numbers.number has.numbers) fun v σ' ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl ?_
  have zeros : isAmong (.num x : Value M) [.num M.numNaN, .num (M.numOf (.int 0)), .num M.numNegZero] = decide (n = 0) := by
    rw [← isZero_integer hx]
    show (match M.numIs x M.numNaN with | true => true | false => match M.numIs x (M.numOf (.int 0)) with | true => true | false => match M.numIs x M.numNegZero with | true => true | false => false) = _
    rw [numIs_nan hx]
    unfold isZero
    cases M.numIs x (M.numOf (.int 0)) <;> cases M.numIs x M.numNegZero <;> rfl
  have finite (m : Math) (hm : M.numView (M.numOf m) ≠ .real n) : isSame (.num x : Value M) (.num (M.numOf m)) = false := by
    show M.numIs x (M.numOf m) = false
    rw [Bool.eq_false_iff]; intro h
    exact hm (((M.laws.numIs_iff _ _).1 h).symm.trans hx)
  refine .branch (at_ 2) (b := decide (n = 0)) (fun E _ => ?_) (fun h => .ret (at_ 3) (v := .normal (.math (.int 0))) (fun E _ => rfl) ⟨by rw [of_decide_eq_true h], rfl⟩) fun _ => ?_
  · show Res.ok (isAmong (.num x : Value M) [.num M.numNaN, .num (M.numOf (.int 0)), .num M.numNegZero]) σ' = _
    rw [zeros]
  refine .no (at_ 4) (fun E _ => (test_is (v := .num x) (w := .num (M.numOf .posInf)) rfl rfl).trans (congrArg (Res.ok · σ') (finite _ (by rw [M.laws.numView_of_inf.1]; exact nofun)))) ?_
  refine .no (at_ 6) (fun E _ => (test_is (v := .num x) (w := .num (M.numOf .negInf)) rfl rfl).trans (congrArg (Res.ok · σ') (finite _ (by rw [M.laws.numView_of_inf.2]; exact nofun)))) ?_
  refine .ret (at_ 8) (v := .normal (.math (.int n))) (fun E _ => ?_) ⟨rfl, rfl⟩
  have cut {L : Locals M} (hL : local? L 1 = .num x) : eval E L (.asCompletion (.prim .truncate [.prim .toMath [.var 1]])) σ' = .ok (.normal (.math (.int n))) σ' := by
    have real : eval E L (.prim .toMath [.var 1]) σ' = .ok (.math (.int n)) σ' := by
      rw [eval_prim (vs := [.num x]) (evalArgs_one (eval_var hL nofun) rfl)]
      simp only [Prim.run, Prim.toMath, whole]; rfl
    show toCompletion (eval E L (.prim .truncate [.prim .toMath [.var 1]]) σ') = _
    rw [eval_prim (vs := [.math (.int n)]) (evalArgs_one real rfl)]; rfl
  exact cut rfl

theorem Summary.toInteger_right {P : Machine.Program} (has : HasSteps P) : (Summary.toInteger (M := M)).Right P := by
  intro F K hF vs v h H cx ag σ
  simp only [Summary.toInteger] at h
  split at h
  · next a =>
    split at h
    · next b hc hn hl =>
      obtain ⟨t, ht, rfl⟩ := map_ok h
      obtain ⟨x, hx⟩ := isNumber_sound hF hn
      obtain ⟨n, hn, _⟩ := limits_sound hF (l := b.1) (m := b.2) hl
      rw [hx] at hn
      have view := wholeOf_iff.1 hn
      obtain ⟨m, hm, e⟩ := asMath_sound hF hx ht
      rw [numMath_whole view] at hm; cases hm
      rw [List.map_cons, List.map_nil, hx]
      exact ends_right (integer_of has view) (by show Val.normal (F.val t) = _; rw [e])
    · cases h
  · cases h

/-! ## All of them -/

/-- All summaries. -/
def Summary.all : List (Summary M) :=
  [.ofTwo n%"Number::add" .sum, .text, .numberText, .less, .lessThan, .truth, .ofOne n%"Number::unaryMinus" .minus, .ofTwo n%"Number::multiply" .product, .ofTwo n%"Number::divide" .quotient,
    .ofTwo n%"Number::remainder" .remainder, .ofOne n%"Number::bitwiseNOT" .bitNot, .ofTwo n%"Number::bitwiseAND" (.bits .and), .ofTwo n%"Number::bitwiseXOR" (.bits .xor),
    .ofTwo n%"Number::bitwiseOR" (.bits .or), .ofTwo n%"Number::leftShift" (.bits .left), .ofTwo n%"Number::signedRightShift" (.bits .right),
    .ofTwo n%"Number::unsignedRightShift" (.bits .rightZero), .ofMath n%"%Math.ceil%" (.rounded .ceil), .ofMath n%"%Math.floor%" (.rounded .floor),
    .ofMath n%"%Math.round%" (.rounded .round), .ofMath n%"%Math.trunc%" (.rounded .trunc), .ofMath n%"%Math.abs%" .magnitude, .ofMath n%"%Math.sqrt%" .root, .toInteger]

/-- spec 025 FR5: they are right about every program with these steps, where a String has room for the text of a Number, and a BigInt for 64 bits, which is what a power
of 2 is asked for. -/
theorem Summary.all_right {P : Machine.Program} (has : HasSteps P) (room : 100 ≤ M.limits.stringLength) (bits : 64 ≤ M.limits.bigIntBits) : ∀ s ∈ Summary.all (M := M), s.Right P := by
  intro s hs
  simp only [Summary.all, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Summary.ofTwo_right (fun _ _ => rfl) (EcmaEngine.ShortcutCorrect.Numbers.sum has.numbers)
  · exact Summary.text_right has.numbers room
  · exact Summary.numberText_right has.numbers room
  · exact Summary.less_right has.numbers
  · exact Summary.lessThan_right has.numbers
  · exact Summary.truth_right has
  · exact Summary.ofOne_right (fun _ => rfl) (minus has)
  · exact Summary.ofTwo_right (fun _ _ => rfl) (product has)
  · exact Summary.ofTwo_right (fun _ _ => rfl) (quotient has)
  · exact Summary.ofTwo_right (fun _ _ => rfl) (remainder has)
  · exact Summary.ofOne_right (fun _ => rfl) (bit_not has bits)
  · exact Summary.ofTwo_right (fun _ _ => rfl) (bit_and has bits)
  · exact Summary.ofTwo_right (fun _ _ => rfl) (bit_xor has bits)
  · exact Summary.ofTwo_right (fun _ _ => rfl) (bit_or has bits)
  · exact Summary.ofTwo_right (fun _ _ => rfl) (shift_left has bits)
  · exact Summary.ofTwo_right (fun _ _ => rfl) (shift_right has bits)
  · exact Summary.ofTwo_right (fun _ _ => rfl) (shift_right_zero has bits)
  · exact Summary.ofMath_right (fun _ => rfl) (ceil_steps has)
  · exact Summary.ofMath_right (fun _ => rfl) (floor_steps has)
  · exact Summary.ofMath_right (fun _ => rfl) (round_steps has)
  · exact Summary.ofMath_right (fun _ => rfl) (trunc_steps has)
  · exact Summary.ofMath_right (fun _ => rfl) (abs_steps has)
  · exact Summary.ofMath_right (fun _ => rfl) (sqrt_steps has)
  · exact Summary.toInteger_right has

/-- What a list of summaries says, or what would have to be known. -/
def told (ss : List (Summary M)) (K : Knowledge M.toSorts) (a : AlgId) (vs : List (Value M)) : Told M.toSorts (Value M) :=
  match ss with
  | [] => .error none
  | s :: ss => match Nat.beq s.alg a with
    | true => s.answer K vs
    | false => told ss K a vs

/-- What they say, when that is known. -/
def summarized (ss : List (Summary M)) (K : Knowledge M.toSorts) (a : AlgId) (vs : List (Value M)) : Option (Value M) := (told ss K a vs).toOption

/-- Whether a call can have a summary. That of an algorithm with a name is known before its arguments are, and nearly all calls have none. -/
def mayHave (ss : List (Summary M)) : Callee → Bool
  | .alg a => let low := a.toUInt64; ss.any fun s => s.low == low && Nat.beq s.alg a
  | _ => true

theorem told_right {P : Machine.Program} : ∀ {ss : List (Summary M)}, (∀ s ∈ ss, s.Right P) → ∀ {F : Filling M.toSorts} {K : Knowledge M.toSorts}, F.Knows K →
    ∀ {a : AlgId} {vs : List (Value M)} {v : Value M}, told ss K a vs = .ok v → ∀ (H : HostOps M) (cx : List Ref) (ag : Ref) (σ : M.Store),
      EndsIn P H cx ag σ a (vs.map F.val) fun w τ => w = F.val v ∧ Adds σ τ
  | [], _, _, _, _, _, _, _, h, _, _, _, _ => by cases h
  | s :: ss, hs, F, K, hF, a, vs, v, h, H, cx, ag, σ => by
    unfold told at h
    split at h
    · next e => obtain rfl := Nat.eq_of_beq_eq_true e; exact hs s List.mem_cons_self hF h H cx ag σ
    · exact told_right (fun s hm => hs s (List.mem_cons_of_mem _ hm)) hF h H cx ag σ

theorem summarized_right {P : Machine.Program} {ss : List (Summary M)} (hss : ∀ s ∈ ss, s.Right P) {F : Filling M.toSorts} {K : Knowledge M.toSorts} (hF : F.Knows K)
    {a : AlgId} {vs : List (Value M)} {v : Value M} (h : summarized ss K a vs = some v) (H : HostOps M) (cx : List Ref) (ag : Ref) (σ : M.Store) :
    EndsIn P H cx ag σ a (vs.map F.val) fun w τ => w = F.val v ∧ Adds σ τ := by
  refine told_right hss hF ?_ H cx ag σ
  unfold summarized at h
  cases ht : told ss K a vs with
  | error => rw [ht] at h; cases h
  | ok w => rw [ht] at h; cases h; rfl

end Facts
