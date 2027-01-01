import Facts.Digits
import Facts.Grows

/-!
# What the steps return when a Number becomes text

Number::toString (§6.1.6.1.20) and ToString (§7.1.17) of any Number: the steps return the String of `numberUnits`, in every model whose Strings have room for 100 code
units, with every host, and for every program that has these steps of ES2026. All that they leave in the store are new Lists, which nobody has (spec 025 FR5). lean-web
says this of zeros and of whole numbers above 0 that have no more than 21 digits (`EcmaEngine.ShortcutCorrect.Keys.number_text`).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect
open EcmaEngine.StringCorrect (Part Parts)
open EcmaEngine.ShortcutCorrect.Keys (HasKeys isAmong_zeros digitUnits_lt eval_index)
open EcmaEngine.ShortcutCorrect.Dates (test_is test_compare test_or test_and eval_var evalArgs_one evalArgs_two eval_prim eval_sub eval_neg eval_abs)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref}

/-! ## Lists of code units -/

/-- New Lists leave everything that was there as it was. -/
theorem Adds.keeps {τ : M.Store} (h : Adds σ τ) : Keeps σ τ := by
  induction h with
  | none => exact .refl σ
  | @more τ _ vs _ _ made ih =>
    obtain ⟨_, _, made', makes⟩ := newList_makes τ vs
    cases made.symm.trans made'
    exact ih.trans (.list makes)
  | record _ kind fields ih => exact ih.trans (.alloc _ kind fields)

/-- A new List is where nothing was. -/
theorem newList_new (σ : M.Store) (vs : List (Value M)) : ∃ r σ', Prim.newList vs σ = .ok (.list r) σ' ∧ EcmaEngine.ListCorrect.MakesList σ σ' r vs ∧ New σ r :=
  ⟨_, _, rfl, EcmaEngine.ListCorrect.makesList_of (M.laws.setElems_eq _ _ vs), σ, _, _, .none, rfl⟩

section
variable {L : Locals M} {e i : Exp} {es : List Exp} {us us' : List Nat} {n u : Nat}

/-- An expression that is a natural number, whatever is in the store. -/
def IsNat (L : Locals M) (e : Exp) (n : Nat) : Prop := ∀ (E : Env M) (σ : M.Store), eval E L e σ = .ok (Prim.nat n) σ

/-- An expression that is an integer, when that isn't below 0. -/
theorem IsNat.of_int {a : Int} (h : ∀ (E : Env M) (σ : M.Store), eval E L e σ = .ok (Prim.int a) σ) (ha : 0 ≤ a) : IsNat L e a.toNat := fun E σ => by
  rw [h E σ, show Prim.nat (M := M) a.toNat = Prim.int (a.toNat : Int) from rfl, Int.toNat_of_nonneg ha]

/-- An expression that makes a List of code units, and nothing else but Lists on the way. -/
def Makes (L : Locals M) (e : Exp) (us : List Nat) : Prop :=
  ∀ σ : M.Store, ∃ r τ, (∀ E : Env M, eval E L e σ = .ok (.list r) τ) ∧ IsList τ r (us.map Prim.nat) ∧ Adds σ τ

theorem Makes.new (h : ∀ (E : Env M) (σ : M.Store), eval E L e σ = Prim.newList (us.map Prim.nat) σ) : Makes L e us := fun σ => by
  obtain ⟨r, τ, made, makes⟩ := newList_makes σ (us.map (Prim.nat (M := M)))
  exact ⟨r, τ, fun E => (h E σ).trans made, .of makes, .one made⟩

/-- The digits of a natural number. -/
theorem Makes.digits (he : IsNat L e n) (hi : IsNat L i 10) : Makes L (.prim .digits [e, i]) (Prim.digitUnits 10 n) :=
  .new fun E σ => eval_prim (evalArgs_two (he E σ) (hi E σ))

/-- "`n` occurrences of the code unit `u`" -/
theorem Makes.replicate (he : IsNat L e n) (hn : n ≤ intervalLimit) : Makes L (.prim .replicate [.lit (.codeUnit u), e]) (List.replicate n u) := .new fun E σ => by
  rw [eval_prim (evalArgs_two (v := Prim.nat u) rfl (he E σ)), List.map_replicate]
  show (match Nat.ble n intervalLimit with | true => _ | false => _) = _
  rw [Nat.ble_eq.mpr hn]

/-- What a primitive makes of a List of code units and a natural number. -/
theorem Makes.part {p : Notation.Prim} {f : List Nat → Nat → List Nat} (h : Makes L e us) (hi : IsNat L i n)
    (hp : ∀ (E : Env M) (σ : M.Store) (r : Ref), M.elems σ r = us.map Prim.nat → Prim.run p E [.list r, Prim.nat n] σ = Prim.newList ((f us n).map Prim.nat) σ) :
    Makes L (.prim p [e, i]) (f us n) := fun σ => by
  obtain ⟨r, τ, he, list, adds⟩ := h σ
  obtain ⟨r', υ, made, makes⟩ := newList_makes τ ((f us n).map (Prim.nat (M := M)))
  refine ⟨r', υ, fun E => ?_, .of makes, .more adds made⟩
  show runPrim p E (evalArgs E L [e, i] σ) = _
  rw [evalArgs_one (he E) (evalArgs_one (hi E τ) rfl)]
  exact (hp E τ r list.2).trans made

theorem Makes.take (h : Makes L e us) (hi : IsNat L i n) : Makes L (.prim .take [e, i]) (us.take n) :=
  h.part (f := fun us n => us.take n) hi fun E σ r hr => by
    show Prim.newList ((M.elems σ r).take n) σ = _
    rw [hr, List.map_take]

theorem Makes.drop (h : Makes L e us) (hi : IsNat L i n) : Makes L (.prim .drop [e, i]) (us.drop n) :=
  h.part (f := fun us n => us.drop n) hi fun E σ r hr => by
    show Prim.newList ((M.elems σ r).drop n) σ = _
    rw [hr, List.map_drop]

/-- Expressions that give the parts of a text with these code units. -/
def Writes (L : Locals M) (es : List Exp) (us : List Nat) : Prop :=
  ∀ σ : M.Store, ∃ vs τ, (∀ E : Env M, evalArgs E L es σ = .ok vs τ) ∧ Parts τ vs us ∧ Adds σ τ

theorem Writes.nil : Writes L [] [] := fun σ => ⟨[], σ, fun _ => rfl, .nil, .none⟩

theorem Writes.unit (h : IsNat L e u) (hu : u < 65536) (hs : Writes L es us) : Writes L (e :: es) (u :: us) := fun σ => by
  obtain ⟨vs, τ, he, parts, adds⟩ := hs σ
  exact ⟨Prim.nat u :: vs, τ, fun E => evalArgs_one (h E σ) (he E), .cons (.unit hu) parts, adds⟩

theorem Writes.list (h : Makes L e us) (hu : ∀ u ∈ us, u < 65536) (hs : Writes L es us') : Writes L (e :: es) (us ++ us') := fun σ => by
  obtain ⟨r, τ, he, list, adds⟩ := h σ
  obtain ⟨vs, υ, hes, parts, adds'⟩ := hs τ
  exact ⟨.list r :: vs, υ, fun E => evalArgs_one (he E) (hes E), .cons (.list (list.keeps adds'.keeps).2 hu) parts, adds.trans adds'⟩

/-- A String is the one of its code units. -/
theorem str_of_units {s : M.Str} (h : M.strUnits s = us) : s = M.strOfUnits us :=
  M.laws.strUnits_inj _ _ (h.trans (M.laws.strUnits_of us fun u hu => M.laws.strUnits_lt s u (by rw [h]; exact hu)).symm)

/-- The string-concatenation of some parts, when there is room for it. -/
theorem concat_parts {E : Env M} {vs : List (Value M)} (h : Parts σ vs us) (room : us.length ≤ M.limits.stringLength) :
    Prim.run .stringConcat E vs σ = .ok (.str (M.strOfUnits us)) σ := by
  obtain ⟨s, hs, hu⟩ := (StringCorrect.concatenates σ vs us h E).1 room
  rw [hs, str_of_units hu]

/-- A step that returns the text that the parts have together. -/
theorem Writes.returns {K : List (Frame M.toSorts) → Prop} {a : AlgId} {pc : Nat} {p : Notation.StepPath} (h : Writes L es us) (same : us = us')
    (room : us'.length ≤ M.limits.stringLength) (hf : fetch P a pc = some ⟨p, .ret (.prim .stringConcat es)⟩) {τ : M.Store} (adds : Adds σ τ) :
    Ends P H cx ag K τ a pc L fun v σ' => v = .str (M.strOfUnits us') ∧ Adds σ σ' := by
  subst same
  obtain ⟨vs, υ, he, parts, adds'⟩ := h τ
  refine .ret hf (fun E _ => ?_) ⟨rfl, adds.trans adds'⟩
  show runPrim .stringConcat E (evalArgs E L es τ) = _
  rw [he E]
  exact concat_parts (E := E) parts room
end

/-! ## Number::toString -/

/-- Step 1 asks whether the Number is *NaN*, and step 2 whether it is a zero. -/
theorem test_nan {E : Env M} {L : Locals M} {x : M.Number} {b : Bool} (h : local? L 0 = .num x) (hb : M.numIs x M.numNaN = b) :
    test E L (.is (.var 0) (.lit (.number .nan))) σ = .ok b σ :=
  (test_is (w := .num M.numNaN) (eval_var h nofun) rfl).trans (congrArg (Res.ok · σ) hb)

theorem test_zero {E : Env M} {L : Locals M} {x : M.Number} {b : Bool} (h : local? L 0 = .num x) (hb : isZero x = b) :
    test E L (.isOneOf (.var 0) [.lit (.number (.rational (.ofNat 0) 1)), .lit (.number .negativeZero)]) σ = .ok b σ := by
  show aboutAll firstIsAmong (andThen (evalAll E L [.lit (.number (.rational (.ofNat 0) 1)), .lit (.number .negativeZero)]) (readLocal (local? L 0) σ)) = _
  rw [h]
  exact congrArg (Res.ok · σ) ((isAmong_zeros x).trans hb)

/-- What the steps have in their locals, once they know the digits of a finite Number above 0. -/
structure HasDigits (L : Locals M) (n : Int) (k s : Nat) : Prop where
  radix : local? L 1 = Prim.nat 10
  n : local? L 2 = Prim.int n
  k : local? L 3 = Prim.nat k
  s : local? L 4 = Prim.nat s

/-- Another local gets a value. -/
theorem HasDigits.set {L : Locals M} {n : Int} {k s : Nat} (h : HasDigits L n k s) (v : Value M) : HasDigits (setLocal L 5 v) n k s :=
  ⟨(local?_apart v (by decide)).trans h.radix, (local?_apart v (by decide)).trans h.n, (local?_apart v (by decide)).trans h.k, (local?_apart v (by decide)).trans h.s⟩

theorem zeros_lt (m : Nat) : ∀ u ∈ List.replicate m 48, u < 65536 := fun u h => by rw [List.eq_of_mem_replicate h]; decide

section
variable (has : HasKeys P) {L : Locals M} {n : Int} {k s : Nat} {K : List (Frame M.toSorts) → Prop} {τ : M.Store}
include has

/-- Steps 11 and 12: the text with an exponent, whose sign is in a local. -/
theorem exponent_text (h : HasDigits L n k s) {sign : Nat} (h5 : local? L 5 = Prim.nat sign) (hsign : sign < 65536) (adds : Adds σ τ) {us : List Nat}
    (hus : (match Nat.beq k 1 with
      | true => Prim.digitUnits 10 s ++ [101, sign] ++ Prim.digitUnits 10 (n - 1).natAbs
      | false => (Prim.digitUnits 10 s).take 1 ++ [46] ++ (Prim.digitUnits 10 s).drop 1 ++ [101, sign] ++ Prim.digitUnits 10 (n - 1).natAbs) = us)
    (room : us.length ≤ M.limits.stringLength) : Ends P H cx ag K τ n%"Number::toString" 25 L fun v σ' => v = .str (M.strOfUnits us) ∧ Adds σ σ' := by
  have at_ := has.fetch (a := n%"Number::toString") (by decide)
  have ten : IsNat L (.lit (.math (.ofNat 10) 1)) 10 := fun _ _ => rfl
  have one : IsNat L (.lit (.math (.ofNat 1) 1)) 1 := fun _ _ => rfl
  have digits := Makes.digits (e := .var 4) (fun _ _ => eval_var h.s nofun) ten
  have last := Writes.unit (u := 101) (e := .lit (.codeUnit 101)) (fun _ _ => rfl) (by decide) (.unit (e := .var 5) (fun _ _ => eval_var h5 nofun) hsign
    (.list (Makes.digits (e := .prim .abs [.prim .sub [.var 2, .lit (.math (.ofNat 1) 1)]]) (fun _ _ => eval_abs (eval_sub (eval_var h.n nofun) rfl)) ten) (digitUnits_lt _) .nil))
  refine .branch (at_ 25) (b := Nat.beq k 1) (fun E _ => (test_compare .eq (a := k) (b := 1) (eval_var h.k nofun) rfl).trans ?_) (fun hk => ?_) fun hk => ?_
  · congr 1; rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.beq_eq]; omega
  · rw [hk] at hus
    exact (Writes.list digits (digitUnits_lt _) last).returns (.trans (by simp) hus) room (at_ 26) adds
  · rw [hk] at hus
    exact (Writes.list (digits.take one) (fun u hu => digitUnits_lt _ u (List.mem_of_mem_take hu)) (.unit (u := 46) (fun _ _ => rfl) (by decide)
      (.list (digits.drop one) (fun u hu => digitUnits_lt _ u (List.mem_of_mem_drop hu)) last))).returns (.trans (by simp) hus) room (at_ 27) adds

/-- Steps 6 to 12: the text of the digits. -/
theorem digits_text (h : HasDigits L n k s) (size : L.size = 7) (adds : Adds σ τ) (room : (digitsText (n, k, s)).length ≤ M.limits.stringLength) :
    Ends P H cx ag K τ n%"Number::toString" 13 L fun v σ' => v = .str (M.strOfUnits (digitsText (n, k, s))) ∧ Adds σ σ' := by
  have at_ := has.fetch (a := n%"Number::toString") (by decide)
  have digits := Makes.digits (L := L) (e := .var 4) (i := .var 1) (fun _ _ => eval_var h.s nofun) (fun _ _ => eval_var h.radix nofun)
  have hn (E : Env M) (σ : M.Store) : eval E L (.var 2) σ = .ok (Prim.int n) σ := eval_var h.n nofun
  generalize hus : digitsText (n, k, s) = us at room ⊢
  unfold digitsText at hus
  simp only at hus
  refine .branch (at_ 13) (b := decide (-5 ≤ n) && decide (n ≤ 21)) (fun E _ => ?_) (fun near => ?_) fun far => ?_
  · exact test_or (b := false) (test_compare .ne (a := 10) (b := 10) (eval_var h.radix nofun) rfl)
      (test_and (test_compare .le (a := -5) (eval_neg rfl) (hn E τ)) (fun _ => test_compare .le (hn E τ) (b := 21) rfl) fun _ => rfl)
  · rw [near] at hus
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at near
    simp only at hus
    refine .branch (at_ 14) (b := decide ((k : Int) ≤ n)) (fun E _ => test_compare .ge (hn E τ) (eval_var h.k nofun)) (fun whole => ?_) fun whole => ?_
    · rw [whole] at hus
      rw [decide_eq_true_eq] at whole
      exact (Writes.list digits (digitUnits_lt _) (.list (.replicate (.of_int (fun _ _ => eval_sub (b := (k : Int)) (hn _ _) (eval_var h.k nofun)) (Int.sub_nonneg_of_le whole))
        (by show _ ≤ 4194304; omega)) (zeros_lt _) .nil)).returns (.trans (by simp) hus) room (at_ 15) adds
    · rw [whole] at hus
      refine .branch (at_ 16) (b := decide (0 < n)) (fun E _ => test_compare .gt (hn E τ) (b := 0) rfl) (fun above => ?_) fun above => ?_
      · rw [above] at hus
        rw [decide_eq_true_eq] at above
        have hn := IsNat.of_int hn (Int.le_of_lt above)
        exact (Writes.list (digits.take hn) (fun u hu => digitUnits_lt _ u (List.mem_of_mem_take hu)) (.unit (u := 46) (fun _ _ => rfl) (by decide)
          (.list (digits.drop hn) (fun u hu => digitUnits_lt _ u (List.mem_of_mem_drop hu)) .nil))).returns (.trans (by simp) hus) room (at_ 17) adds
      · rw [above] at hus
        rw [decide_eq_false_iff_not] at above
        refine .assert (at_ 18) (fun E _ => (test_compare .le (hn E τ) (b := 0) rfl).trans (congrArg (Res.ok · τ) (decide_eq_true (by omega)))) ?_
        exact (Writes.unit (u := 48) (fun _ _ => rfl) (by decide) (.unit (u := 46) (fun _ _ => rfl) (by decide)
          (.list (.replicate (.of_int (fun _ _ => eval_neg (hn _ _)) (by omega)) (by show _ ≤ 4194304; omega)) (zeros_lt _) (.list digits (digitUnits_lt _) .nil)))).returns
          (.trans (by simp) hus) room (at_ 19) adds
  · rw [far] at hus
    simp only at hus
    refine .assert (at_ 20) (fun E _ => test_is (eval_var h.radix nofun) (w := Prim.nat 10) rfl) ?_
    refine .branch (at_ 21) (b := decide (n < 0)) (fun E _ => test_compare .lt (hn E τ) (b := 0) rfl) (fun below => ?_) fun below => ?_
    · rw [decide_eq_true_eq] at below
      rw [ite_eq_left below] at hus
      exact .eval (at_ 22) (v := Prim.nat 45) (σ' := τ) (fun _ _ => rfl) (.jump (at_ 23) (exponent_text has (h.set _) (local?_same _ (by omega)) (by decide) adds hus room))
    · rw [decide_eq_false_iff_not] at below
      rw [ite_eq_right below] at hus
      exact .eval (at_ 24) (v := Prim.nat 43) (σ' := τ) (fun _ _ => rfl) (exponent_text has (h.set _) (local?_same _ (by omega)) (by decide) adds hus room)

/-- Number::toString of a Number above 0. -/
theorem above_text {x : M.Number} (h : IsAbove x) (room : 100 ≤ M.limits.stringLength) :
    EndsIn P H cx ag σ n%"Number::toString" [.num x, Prim.nat 10] fun v σ' => v = .str (M.strOfUnits (aboveUnits x)) ∧ Adds σ σ' := by
  have at_ := has.fetch (a := n%"Number::toString") (by decide)
  obtain ⟨nan, zero, less⟩ := h.asks
  have short := Nat.le_trans (aboveUnits_short h).1 (Nat.le_trans (by decide) room)
  refine ⟨_, has.steps n%"Number::toString" (by decide), rfl, rfl, .no (at_ 0) (fun _ _ => test_nan rfl nan) (.no (at_ 2) (fun _ _ => test_zero rfl zero)
    (.no (at_ 4) (fun _ _ => congrArg (Res.ok · σ) less) (.branch (at_ 7) (b := M.numIs x (M.numOf .posInf)) (fun _ _ => test_is (v := .num x) (w := .num (M.numOf .posInf)) rfl rfl)
      (fun inf => ?_) fun inf => ?_)))⟩
  · unfold aboveUnits
    rw [inf]
    exact .ret (at_ 8) (v := .str (M.strLit u%"Infinity")) (fun _ _ => rfl) ⟨congrArg Val.str (str_of_units (M.laws.strUnits_lit _)), .none⟩
  · rcases hd : M.numDigits x 10 with ⟨n, k, s⟩
    unfold aboveUnits at short ⊢
    rw [inf, hd] at short ⊢
    obtain ⟨r, σ₁, made, makes⟩ := newList_makes σ [Prim.int n, Prim.nat k, Prim.nat s]
    have list := IsList.of makes
    refine .eval (at_ 9) (v := .list r) (σ' := σ₁) (fun E _ => ?_) ?_
    · show (match M.numDigits x 10 with | (n, k, s) => Prim.newList [Prim.int n, Prim.nat k, Prim.nat s] σ) = _
      rw [hd]; exact made
    refine .eval (at_ 10) (v := Prim.int n) (σ' := σ₁) (fun E _ => eval_index (k := 0) rfl rfl list rfl) ?_
    refine .eval (at_ 11) (v := Prim.nat k) (σ' := σ₁) (fun E _ => eval_index (k := 1) rfl rfl list rfl) ?_
    refine .eval (at_ 12) (v := Prim.nat s) (σ' := σ₁) (fun E _ => eval_index (k := 2) rfl rfl list rfl) ?_
    exact digits_text has ⟨rfl, rfl, rfl, rfl⟩ rfl (.one made) short

/-- spec 025 FR5 (§6.1.6.1.20): Number::toString of any Number, with the radix 10, returns the String that `numberUnits` says, and leaves nothing behind but new Lists. -/
theorem number_text (room : 100 ≤ M.limits.stringLength) (x : M.Number) :
    EndsIn P H cx ag σ n%"Number::toString" [.num x, Prim.nat 10] fun v σ' => v = .str (M.strOfUnits (numberUnits x)) ∧ Adds σ σ' := by
  have at_ := has.fetch (a := n%"Number::toString") (by decide)
  rw [numberUnits_eq]
  split
  · next nan =>
    exact ⟨_, has.steps n%"Number::toString" (by decide), rfl, rfl, .yes (at_ 0) (fun _ _ => test_nan rfl nan)
      (.ret (at_ 1) (v := .str (M.strLit u%"NaN")) (fun _ _ => rfl) ⟨congrArg Val.str (str_of_units (M.laws.strUnits_lit _)), .none⟩)⟩
  · next nan zero =>
    exact ⟨_, has.steps n%"Number::toString" (by decide), rfl, rfl, .no (at_ 0) (fun _ _ => test_nan rfl nan) (.yes (at_ 2) (fun _ _ => test_zero rfl zero)
      (.ret (at_ 3) (v := .str (M.strLit u%"0")) (fun _ _ => rfl) ⟨congrArg Val.str (str_of_units (M.laws.strUnits_lit _)), .none⟩))⟩
  · next nan zero below =>
    rcases above_or_below nan zero with h | ⟨_, h⟩
    · rw [h.asks.2.2] at below; cases below
    have short := aboveUnits_short h
    refine ⟨_, has.steps n%"Number::toString" (by decide), rfl, rfl, .no (at_ 0) (fun _ _ => test_nan rfl nan) (.no (at_ 2) (fun _ _ => test_zero rfl zero)
      (.yes (at_ 4) (fun _ _ => congrArg (Res.ok · σ) below) (.gives (at_ 5) (vs := [.num (M.numNeg x), Prim.nat 10]) (fun _ _ => rfl) (above_text has h room) fun v σ₁ ⟨e, adds⟩ => ?_)))⟩
    subst e
    have parts : Parts σ₁ [.str (M.strLit u%"-"), .str (M.strOfUnits (aboveUnits (M.numNeg x)))] _ := .cons (.string _) (.cons (.string _) .nil)
    rw [M.laws.strUnits_lit, M.laws.strUnits_of _ short.2, List.append_nil] at parts
    exact .ret (at_ 6) (σ' := σ₁) (fun E _ => concat_parts (E := E) parts (Nat.le_trans (Nat.succ_le_succ short.1) (Nat.le_trans (by decide) room))) ⟨rfl, adds⟩
  · next nan zero above =>
    rcases above_or_below nan zero with h | ⟨h, _⟩
    · exact above_text has h room
    · rw [h] at above; cases above

/-- spec 025 FR5 (§7.1.17): ToString of any Number returns that String in a normal completion. -/
theorem string_of_number (room : 100 ≤ M.limits.stringLength) (x : M.Number) :
    EndsIn P H cx ag σ n%"ToString" [.num x] fun v σ' => v = .normal (.str (M.strOfUnits (numberUnits x))) ∧ Adds σ σ' := by
  have at_ := has.fetch (a := n%"ToString") (by decide)
  refine ⟨_, has.steps n%"ToString" (by decide), rfl, rfl, .no (at_ 0) (fun _ _ => rfl) (.no (at_ 2) (fun _ _ => rfl) (.no (at_ 4) (fun _ _ => rfl) (.no (at_ 6) (fun _ _ => rfl)
    (.no (at_ 8) (fun _ _ => rfl) (.no (at_ 10) (fun _ _ => rfl) (.yes (at_ 12) (fun _ _ => rfl) (.gives (at_ 13) (vs := [.num x, Prim.nat 10]) (fun _ _ => rfl) (number_text has room x)
      fun v σ₁ ⟨e, adds⟩ => ?_)))))))⟩
  subst e
  exact .ret (at_ 14) (fun _ _ => rfl) ⟨rfl, adds⟩
end

end Facts
