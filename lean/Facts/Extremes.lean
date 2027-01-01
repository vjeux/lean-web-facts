import Facts.Rounding

/-!
# What Math.max and Math.min return

`Math.max` (§21.3.2.26) and `Math.min` (§21.3.2.27) make a List of the Numbers of their arguments, and then look for the greatest or the least. Here is what they return for
any number of Numbers, in every model, with every host, and for every program that has these steps of ES2026. What was in the store is there still (spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect
open EcmaEngine.ShortcutCorrect.Dates (test_is test_and eval_var evalArgs_two evalAll_two)
open EcmaEngine.ShortcutCorrect.Numbers
open EcmaEngine.ListCorrect (MakesList)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref}

/-- The greatest of some Numbers, as Math.max has it (§21.3.2.26): *NaN* when one of them is, and *+0* is greater than *-0*. -/
def greatest : List M.Number → (highest : M.Number) → M.Number
  | [], highest => highest
  | x :: xs, highest => match M.numIs x M.numNaN with
    | true => M.numNaN
    | false => greatest xs <| match M.numLt highest x || (M.numIs x (M.numOf (.int 0)) && M.numIs highest M.numNegZero) with
      | true => x
      | false => highest

/-- The least of some Numbers, as Math.min has it (§21.3.2.27): *NaN* when one of them is, and *-0* is less than *+0*. -/
def least : List M.Number → (lowest : M.Number) → M.Number
  | [], lowest => lowest
  | x :: xs, lowest => match M.numIs x M.numNaN with
    | true => M.numNaN
    | false => least xs <| match M.numLt x lowest || (M.numIs x M.numNegZero && M.numIs lowest (M.numOf (.int 0))) with
      | true => x
      | false => lowest

/-! ## What the steps ask -/

theorem fetch_max (own : P.def? n%"%Math.max%" = (Es2026.def? n%"%Math.max%").map Def.plain) (pc : Nat) :
    fetch P n%"%Math.max%" pc = fetch Es2026 n%"%Math.max%" pc :=
  fetch_same own pc

theorem fetch_min (own : P.def? n%"%Math.min%" = (Es2026.def? n%"%Math.min%").map Def.plain) (pc : Nat) :
    fetch P n%"%Math.min%" pc = fetch Es2026 n%"%Math.min%" pc :=
  fetch_same own pc

theorem eval_empty {E : Env M} {L : Locals M} {r : Ref} {σ' : M.Store} (made : Prim.newList ([] : List (Value M)) σ = .ok (.list r) σ') :
    eval E L (.list []) σ = .ok (.list r) σ' := by
  show makeList (evalAll E L [] σ) = _
  exact made

theorem eval_elements {E : Env M} {L : Locals M} {i : Nat} {r : Ref} (hi : local? L i = .list r) :
    eval E L (Exp.elements (.var i)) σ = .ok (.rest (M.elems σ r)) σ := by
  show elementsOf (eval E L (.var i) σ) = _
  rw [eval_var hi nofun]; rfl

theorem eval_as_num {E : Env M} {L : Locals M} {e : Exp} {x : M.Number} (he : eval E L e σ = .ok (.num x) σ) :
    eval E L e.asCompletion σ = .ok (.normal (.num x)) σ := by
  show toCompletion (eval E L e σ) = _
  rw [he]; rfl

theorem test_is_nan {E : Env M} {L : Locals M} {i : Nat} {x : M.Number} (hi : local? L i = .num x) :
    test E L (.is (.var i) (.lit (.number .nan))) σ = .ok (M.numIs x M.numNaN) σ :=
  test_is (eval_var hi nofun) (w := .num M.numNaN) rfl

theorem test_plus0 {E : Env M} {L : Locals M} {i : Nat} {x : M.Number} (hi : local? L i = .num x) :
    test E L (.is (.var i) (.lit (.number (.rational 0 1)))) σ = .ok (M.numIs x (M.numOf (.int 0))) σ :=
  test_is (eval_var hi nofun) (w := .num (M.numOf (.int 0))) rfl

theorem test_minus0 {E : Env M} {L : Locals M} {i : Nat} {x : M.Number} (hi : local? L i = .num x) :
    test E L (.is (.var i) (.lit (.number .negativeZero))) σ = .ok (M.numIs x M.numNegZero) σ :=
  test_is (eval_var hi nofun) (w := .num M.numNegZero) rfl

theorem test_gt {E : Env M} {L : Locals M} {i j : Nat} {x y : M.Number} (hi : local? L i = .num x) (hj : local? L j = .num y) :
    test E L (.compare .gt (.var i) (.var j)) σ = .ok (M.numLt y x) σ := by
  show aboutAll (compareTwo .gt) (evalAll E L [.var i, .var j] σ) = _
  rw [evalAll_two (eval_var hi nofun) (eval_var hj nofun)]; rfl

theorem test_lt {E : Env M} {L : Locals M} {i j : Nat} {x y : M.Number} (hi : local? L i = .num x) (hj : local? L j = .num y) :
    test E L (.compare .lt (.var i) (.var j)) σ = .ok (M.numLt x y) σ := by
  show aboutAll (compareTwo .lt) (evalAll E L [.var i, .var j] σ) = _
  rw [evalAll_two (eval_var hi nofun) (eval_var hj nofun)]; rfl

/-- A Number that is *+0* is the Number of 0. -/
theorem eq_plus0 {x : M.Number} (h : M.numIs x (M.numOf (.int 0)) = true) : x = M.numOf (.int 0) :=
  eq_of_view (((M.laws.numIs_iff _ _).1 h).trans (view_zero (M := M))) (view_zero (M := M))

/-- A Number that is *-0* is that Number. -/
theorem eq_minus0 {x : M.Number} (h : M.numIs x M.numNegZero = true) : x = M.numNegZero :=
  eq_of_view (((M.laws.numIs_iff _ _).1 h).trans (M.laws.numView_negZero (O := M.toOps))) (M.laws.numView_negZero (O := M.toOps))

theorem nan_plus0 : M.numIs (M.numOf (.int 0)) M.numNaN = false := by
  rw [numIs_of_view view_zero M.laws.numView_nan]; rfl

theorem same_plus0 : M.numIs (M.numOf (.int 0)) (M.numOf (.int 0)) = true := by
  rw [numIs_of_view view_zero view_zero]; rfl

theorem nan_minus0 : M.numIs M.numNegZero M.numNaN = false := by
  rw [numIs_of_view M.laws.numView_negZero M.laws.numView_nan]; rfl

theorem same_minus0 : M.numIs M.numNegZero M.numNegZero = true := by
  rw [numIs_of_view M.laws.numView_negZero M.laws.numView_negZero]; rfl

theorem not_lt_plus0 : M.numLt (M.numOf (.int 0)) (M.numOf (.int 0)) = false :=
  numLt_of_view view_zero view_zero (b := false) <| by
    constructor
    · intro h; exact absurd ((less_iff (Or.inl ⟨0, rfl⟩) (Or.inl ⟨0, rfl⟩)).1 h) (by decide)
    · intro h; cases h

theorem not_lt_minus0 : M.numLt M.numNegZero M.numNegZero = false :=
  numLt_of_view M.laws.numView_negZero M.laws.numView_negZero (b := false) <| by
    constructor
    · intro h; exact absurd ((less_iff (Or.inr rfl) (Or.inr rfl)).1 h) (by decide)
    · intro h; cases h

/-- Where something is, it has a kind. -/
theorem kind_of_there {r : Ref} (h : There σ r) : M.kind σ r ≠ none :=
  fun hk => h (by
    have : (M.contents σ r).kind = none := hk
    -- contents.kind is the kind
    exact M.laws.contents_none σ r hk ▸ rfl)

theorem there_of_kind {r : Ref} (h : M.kind σ r ≠ none) : There σ r :=
  fun e => h (congrArg Contents.kind e)

/-- A List that was made after `σ₀` can grow, and what was in `σ₀` is there still. -/
theorem keeps_push {σ₀ σ : M.Store} {c : Ref} {v : Value M} (hk : Keeps σ₀ σ) (fresh : M.contents σ₀ c = .none M.toSorts)
    (kind : M.kind σ c ≠ none) : Keeps σ₀ (M.push σ c v) := by
  intro r hr
  have ne : r ≠ c := by rintro rfl; exact hr fresh
  rw [M.laws.push_eq σ c v kind r, ite_eq_right ne]
  exact hk r hr

theorem isList_push {c : Ref} {vs : List (Value M)} {v : Value M} (h : IsList σ c vs) :
    IsList (M.push σ c v) c (vs ++ [v]) := by
  have kind := kind_of_there h.1
  have at_c : M.contents (M.push σ c v) c = { M.contents σ c with elems := M.elems σ c ++ [v] } := by
    rw [M.laws.push_eq σ c v kind c, ite_eq_left rfl]
  refine ⟨?_, (congrArg Contents.elems at_c).trans (congrArg (· ++ [v]) h.2)⟩
  intro e
  have : M.kind (M.push σ c v) c = none := congrArg Contents.kind e
  rw [show M.kind (M.push σ c v) c = M.kind σ c from congrArg Contents.kind at_c] at this
  exact kind this

theorem kind_of_made {c : Ref} {vs : List (Value M)} {σ' : M.Store} (h : MakesList σ σ' c vs) : M.kind σ' c ≠ none := by
  have := congrArg Contents.kind (h.2 c)
  rw [ite_eq_left rfl] at this
  rw [show M.kind σ' c = _ from this]
  exact nofun

/-- The elements of another address stay when a new List is made. -/
theorem elems_made {c r : Ref} {σ' : M.Store} (h : MakesList σ σ' c []) (xs : List M.Number)
    (are : M.elems σ r = xs.map .num) : M.elems σ' r = xs.map .num := by
  have ch := h.2 r
  by_cases hr : r = c
  · subst hr
    have empty : M.elems σ r = [] := congrArg Contents.elems h.1
    have xs0 : xs = [] := List.map_eq_nil_iff.1 (are.symm.trans empty)
    subst xs0
    exact (congrArg Contents.elems ch).trans (by rw [ite_eq_left rfl]; rfl)
  · exact (congrArg Contents.elems ch).trans (by rw [ite_eq_right hr]; exact are)

/-! ## Math.max -/

/-- The second loop of Math.max: the coerced Numbers are looked at, one after the other. -/
theorem max_loop (own : P.def? n%"%Math.max%" = (Es2026.def? n%"%Math.max%").map Def.plain) {σ₀ : M.Store} :
    ∀ (ys : List M.Number) {σ : M.Store} {L : Locals M} {highest : M.Number},
      L.size = 10 → local? L 6 = .num highest → local? L 8 = .rest (ys.map .num) → Keeps σ₀ σ →
      Ends P H cx ag anywhere σ n%"%Math.max%" 9 L fun v σ' =>
        v = .normal (.num (greatest ys highest)) ∧ Keeps σ₀ σ'
  | [], _, L, highest, _, h6, h8, hk => by
    have hf : fetch P n%"%Math.max%" 9 = some ⟨4, .next 7 8 7⟩ := (fetch_max own 9).trans rfl
    refine .past hf (by rw [h8]; rfl) ?_
    have hf17 : fetch P n%"%Math.max%" 17 = some ⟨5, .ret (Exp.asCompletion (.var 6))⟩ := (fetch_max own 17).trans rfl
    exact .ret hf17 (fun E _ => eval_as_num (eval_var h6 nofun)) ⟨rfl, hk⟩
  | y :: ys, σ, L, highest, hs, h6, h8, hk => by
    have hf : fetch P n%"%Math.max%" 9 = some ⟨4, .next 7 8 7⟩ := (fetch_max own 9).trans rfl
    refine .next hf (v := .num y) (w := .rest (ys.map .num)) (by rw [h8]; rfl) ?_
    let L₁ := setLocal (setLocal L 8 (.rest (ys.map .num))) 7 (.num y)
    have hs₁ : L₁.size = 10 := by simp only [L₁, size_setLocal, hs]
    have h6₁ : local? L₁ 6 = .num highest := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h6)
    have h7₁ : local? L₁ 7 = .num y := local?_same _ (by simp only [size_setLocal, hs]; decide)
    have h8₁ : local? L₁ 8 = .rest (ys.map .num) := (local?_apart _ (by decide)).trans (local?_same _ (by rw [hs]; decide))
    have hf10 : fetch P n%"%Math.max%" 10 = some ⟨1025, .branch (.is (.var 7) (.lit (.number .nan))) 1⟩ := (fetch_max own 10).trans rfl
    refine .branch hf10 (b := M.numIs y M.numNaN) (fun E _ => test_is_nan h7₁) (fun hnan => ?_) fun hnan => ?_
    · have hf11 : fetch P n%"%Math.max%" 11 = some ⟨262400, .ret (Exp.asCompletion (.lit (.number .nan)))⟩ := (fetch_max own 11).trans rfl
      refine .ret hf11 (fun E _ => rfl) ⟨?_, hk⟩
      simp [greatest, hnan]
    · have hnan0 : M.numIs y M.numNaN = false := hnan
      have hf12 : fetch P n%"%Math.max%" 12 =
          some ⟨1026, .branch (.and [.is (.var 7) (.lit (.number (.rational 0 1))), .is (.var 6) (.lit (.number .negativeZero))]) 1⟩ :=
        (fetch_max own 12).trans rfl
      refine .branch hf12 (b := M.numIs y (M.numOf (.int 0)) && M.numIs highest M.numNegZero)
        (fun E _ => test_and (test_plus0 h7₁) (fun _ => test_minus0 h6₁) fun _ => rfl) (fun hz => ?_) fun hz => ?_
      · have hf13 : fetch P n%"%Math.max%" 13 = some ⟨262656, .eval 6 (.lit (.number (.rational 0 1)))⟩ := (fetch_max own 13).trans rfl
        refine .eval hf13 (v := .num (M.numOf (.int 0))) (σ' := σ) (fun E _ => rfl) ?_
        let L₂ := setLocal L₁ 6 (.num (M.numOf (.int 0)))
        have hs₂ : L₂.size = 10 := by simp only [L₂, size_setLocal, hs₁]
        have h6₂ : local? L₂ 6 = .num (M.numOf (.int 0)) := local?_same _ (by rw [hs₁]; decide)
        have h7₂ : local? L₂ 7 = .num y := (local?_apart _ (by decide)).trans h7₁
        have h8₂ : local? L₂ 8 = .rest (ys.map .num) := (local?_apart _ (by decide)).trans h8₁
        have hf14 : fetch P n%"%Math.max%" 14 = some ⟨1027, .branch (.compare .gt (.var 7) (.var 6)) 1⟩ := (fetch_max own 14).trans rfl
        refine .branch hf14 (b := M.numLt (M.numOf (.int 0)) y) (fun E _ => test_gt h7₂ h6₂) (fun hgt => ?_) fun hgt => ?_
        · have hf15 : fetch P n%"%Math.max%" 15 = some ⟨262912, .eval 6 (.var 7)⟩ := (fetch_max own 15).trans rfl
          refine .eval hf15 (v := .num y) (σ' := σ) (fun E _ => eval_var h7₂ nofun) ?_
          have hf16 : fetch P n%"%Math.max%" 16 = some ⟨4, .loop 7⟩ := (fetch_max own 16).trans rfl
          refine .loop hf16 ?_
          refine (max_loop own ys (L := setLocal L₂ 6 (.num y)) (by simp only [size_setLocal, hs₂])
            (local?_same _ (by rw [hs₂]; decide)) ((local?_apart _ (by decide)).trans h8₂) hk).imp
            fun v σ' ⟨e, k⟩ => ⟨?_, k⟩
          have hy : y = M.numOf (.int 0) := eq_plus0 (Bool.and_eq_true_iff.1 hz).1
          have : M.numLt (M.numOf (.int 0)) y = false := by rw [hy, not_lt_plus0]
          rw [this] at hgt; cases hgt
        · have hf16 : fetch P n%"%Math.max%" 16 = some ⟨4, .loop 7⟩ := (fetch_max own 16).trans rfl
          refine .loop hf16 ?_
          refine (max_loop own ys hs₂ h6₂ h8₂ hk).imp fun v σ' ⟨e, k⟩ => ⟨?_, k⟩
          have hy : y = M.numOf (.int 0) := eq_plus0 (Bool.and_eq_true_iff.1 hz).1
          have hh : M.numIs highest M.numNegZero = true := (Bool.and_eq_true_iff.1 hz).2
          rw [e, hy]
          simp [greatest, nan_plus0, same_plus0, hh]
      · have hf14 : fetch P n%"%Math.max%" 14 = some ⟨1027, .branch (.compare .gt (.var 7) (.var 6)) 1⟩ := (fetch_max own 14).trans rfl
        refine .branch hf14 (b := M.numLt highest y) (fun E _ => test_gt h7₁ h6₁) (fun hgt => ?_) fun hgt => ?_
        · have hf15 : fetch P n%"%Math.max%" 15 = some ⟨262912, .eval 6 (.var 7)⟩ := (fetch_max own 15).trans rfl
          refine .eval hf15 (v := .num y) (σ' := σ) (fun E _ => eval_var h7₁ nofun) ?_
          have hf16 : fetch P n%"%Math.max%" 16 = some ⟨4, .loop 7⟩ := (fetch_max own 16).trans rfl
          refine .loop hf16 ?_
          refine (max_loop own ys (L := setLocal L₁ 6 (.num y)) (by simp only [size_setLocal, hs₁])
            (local?_same _ (by rw [hs₁]; decide)) ((local?_apart _ (by decide)).trans h8₁) hk).imp
            fun v σ' ⟨e, k⟩ => ⟨?_, k⟩
          have hz0 : (M.numIs y (M.numOf (.int 0)) && M.numIs highest M.numNegZero) = false := hz
          simp [greatest, hnan0, hz0, hgt, e]
        · have hf16 : fetch P n%"%Math.max%" 16 = some ⟨4, .loop 7⟩ := (fetch_max own 16).trans rfl
          refine .loop hf16 ?_
          refine (max_loop own ys hs₁ h6₁ h8₁ hk).imp fun v σ' ⟨e, k⟩ => ⟨?_, k⟩
          have hz0 : (M.numIs y (M.numOf (.int 0)) && M.numIs highest M.numNegZero) = false := hz
          have hgt0 : M.numLt highest y = false := hgt
          simp [greatest, hnan0, hz0, hgt0, e]

/-- After the Numbers are in the List `c`, Math.max looks for the greatest. -/
theorem max_from7 (own : P.def? n%"%Math.max%" = (Es2026.def? n%"%Math.max%").map Def.plain) {σ₀ σ : M.Store} {L : Locals M} {c : Ref}
    {xs : List M.Number} (hs : L.size = 10) (h3 : local? L 3 = .list c) (hc : M.elems σ c = xs.map .num) (hk : Keeps σ₀ σ) :
    Ends P H cx ag anywhere σ n%"%Math.max%" 7 L fun v σ' => v = .normal (.num (greatest xs (M.numOf .negInf))) ∧ Keeps σ₀ σ' := by
  have hf7 : fetch P n%"%Math.max%" 7 = some ⟨3, .eval 6 (.lit (.number (.infinity true)))⟩ := (fetch_max own 7).trans rfl
  refine .eval hf7 (v := .num (M.numOf .negInf)) (σ' := σ) (fun E _ => rfl) ?_
  have hf8 : fetch P n%"%Math.max%" 8 = some ⟨4, .eval 8 (Exp.elements (.var 3))⟩ := (fetch_max own 8).trans rfl
  refine .eval hf8 (v := .rest (xs.map .num)) (σ' := σ)
    (fun E _ => (eval_elements (i := 3) ((local?_apart _ (by decide)).trans h3)).trans
      ((congrArg (Res.ok (M := M) · σ) (congrArg Val.rest hc)))) ?_
  refine max_loop own xs (by simp only [size_setLocal, hs]) (local?_apart _ (by decide) |>.trans (local?_same _ (by rw [hs]; decide)))
    (local?_same _ (by simp only [size_setLocal, hs]; decide)) hk

/-- The first loop of Math.max: every argument is a Number, and they are appended to the List `c`. -/
theorem max_coerce (has : HasSteps P) (own : P.def? n%"%Math.max%" = (Es2026.def? n%"%Math.max%").map Def.plain)
    {σ₀ : M.Store} {c : Ref} (fresh : M.contents σ₀ c = .none M.toSorts) :
    ∀ (ys : List M.Number) {σ : M.Store} {L : Locals M} {done : List M.Number},
      L.size = 10 → local? L 3 = .list c → local? L 8 = .rest (ys.map .num) →
      IsList σ c (done.map .num) → Keeps σ₀ σ →
      Ends P H cx ag anywhere σ n%"%Math.max%" 2 L fun v σ' =>
        v = .normal (.num (greatest (done ++ ys) (M.numOf .negInf))) ∧ Keeps σ₀ σ'
  | [], _, L, done, hs, h3, h8, list, hk => by
    have hf : fetch P n%"%Math.max%" 2 = some ⟨2, .next 4 8 4⟩ := (fetch_max own 2).trans rfl
    refine .past hf (by rw [h8]; rfl) ?_
    simpa using max_from7 (xs := done) own hs h3 list.2 hk
  | y :: ys, σ, L, done, hs, h3, h8, list, hk => by
    have hf : fetch P n%"%Math.max%" 2 = some ⟨2, .next 4 8 4⟩ := (fetch_max own 2).trans rfl
    refine .next hf (v := .num y) (w := .rest (ys.map .num)) (by rw [h8]; rfl) ?_
    let L₁ := setLocal (setLocal L 8 (.rest (ys.map .num))) 4 (.num y)
    have hs₁ : L₁.size = 10 := by simp only [L₁, size_setLocal, hs]
    have h3₁ : local? L₁ 3 = .list c := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h3)
    have h4₁ : local? L₁ 4 = .num y := local?_same _ (by simp only [size_setLocal, hs]; decide)
    have h8₁ : local? L₁ 8 = .rest (ys.map .num) := (local?_apart _ (by decide)).trans (local?_same _ (by rw [hs]; decide))
    have hf3 : fetch P n%"%Math.max%" 3 = some ⟨513, .call 9 (.alg n%"ToNumber") [.var 4]⟩ := (fetch_max own 3).trans rfl
    refine .gives hf3 (vs := [.num y]) (fun E _ => by
      show prependTo (local? L₁ 4) (.ok [] σ) = _
      rw [h4₁]; rfl) (number has.numbers) fun v σ₁ ⟨e, kσ⟩ => ?_
    subst e
    cases kσ
    have hf4 : fetch P n%"%Math.max%" 4 = some ⟨513, .returnIfAbrupt 5 (.var 9)⟩ := (fetch_max own 4).trans rfl
    refine .unwrap hf4 (v := .num y) (local?_same _ (by rw [hs₁]; decide)) ?_
    let L₂ := setLocal (setLocal L₁ 9 (.normal (.num y))) 5 (.num y)
    have hs₂ : L₂.size = 10 := by simp only [L₂, size_setLocal, hs₁]
    have h3₂ : local? L₂ 3 = .list c := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h3₁)
    have h5₂ : local? L₂ 5 = .num y := local?_same _ (by simp only [size_setLocal, hs₁]; decide)
    have hf5 : fetch P n%"%Math.max%" 5 = some ⟨514, .act .append [.var 5, .var 3]⟩ := (fetch_max own 5).trans rfl
    refine .act hf5 (vs := [.num y, .list c]) (σ' := M.push σ c (.num y))
      (fun E _ => evalArgs_two (eval_var h5₂ nofun) (eval_var h3₂ nofun)) (fun E _ => rfl) ?_
    have hf6 : fetch P n%"%Math.max%" 6 = some ⟨2, .loop 4⟩ := (fetch_max own 6).trans rfl
    refine .loop hf6 ?_
    have list' : IsList (M.push σ c (.num y)) c ((done ++ [y]).map .num) := by
      rw [List.map_append]; exact isList_push list
    have h8' : local? L₂ 8 = .rest (ys.map .num) :=
      (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h8₁)
    refine (max_coerce has own fresh ys hs₂ h3₂ h8' list' (keeps_push hk fresh (kind_of_there list.1))).imp fun v σ' ⟨e, k⟩ => ⟨?_, k⟩
    rw [e, List.append_assoc]; rfl

/-- Math.max (§21.3.2.26) for a List of Numbers. -/
theorem max_steps (has : HasSteps P) (own : P.def? n%"%Math.max%" = (Es2026.def? n%"%Math.max%").map Def.plain) (this new : Value M) (r : Ref)
    (xs : List M.Number) (are : M.elems σ r = xs.map .num) :
    ∃ q, P.def? n%"%Math.max%" = some (.proc q) ∧ q.shortcut = none ∧
      Ends P H cx ag anywhere σ q.id 0 (initialLocals [this, new, .list r] q.size) fun v σ' =>
        v = .normal (.num (greatest xs (M.numOf .negInf))) ∧ Keeps σ σ' := by
  obtain ⟨q₀, hq₀⟩ : ∃ q, Es2026.def? n%"%Math.max%" = some (.proc q) := ⟨_, rfl⟩
  let q := { q₀ with shortcut := none }
  have hd : P.def? n%"%Math.max%" = some (.proc q) := by rw [own, hq₀]; rfl
  obtain ⟨c, σ₁, made, makes⟩ := newList_makes σ ([] : List (Value M))
  refine ⟨q, hd, rfl, ?_⟩
  have hid : q.id = n%"%Math.max%" := by cases hq₀; rfl
  have hsize : q.size = 10 := by cases hq₀; rfl
  have hf0 : fetch P q.id 0 = some ⟨1, .eval 3 (.list [])⟩ := by rw [hid]; exact (fetch_max own 0).trans rfl
  refine .eval hf0 (v := .list c) (σ' := σ₁) (fun E _ => eval_empty made) ?_
  have h2 : local? (setLocal (initialLocals (M := M) [this, new, .list r] q.size) 3 (.list c)) 2 = .list r := by
    rw [local?_apart _ (by decide), local?_start]; rfl
  have hf1 : fetch P q.id 1 = some ⟨2, .eval 8 (Exp.elements (.var 2))⟩ := by rw [hid]; exact (fetch_max own 1).trans rfl
  have elems := elems_made makes xs are
  refine .eval hf1 (v := .rest (xs.map .num)) (σ' := σ₁)
    (fun E _ => (eval_elements h2).trans (congrArg (Res.ok (M := M) · σ₁) (congrArg Val.rest elems))) ?_
  have hsL : (setLocal (setLocal (initialLocals (M := M) [this, new, .list r] q.size) 3 (.list c)) 8 (.rest (xs.map .num))).size = 10 := by
    simp only [size_setLocal, hsize]; rfl
  have h3 : local? (setLocal (setLocal (initialLocals (M := M) [this, new, .list r] q.size) 3 (.list c)) 8 (.rest (xs.map .num))) 3 = .list c :=
    (local?_apart _ (by decide)).trans (local?_same _ (by
      have : (initialLocals (M := M) [this, new, .list r] q.size).size = 10 := by rw [hsize]; rfl
      rw [this]; decide))
  have h8 : local? (setLocal (setLocal (initialLocals (M := M) [this, new, .list r] q.size) 3 (.list c)) 8 (.rest (xs.map .num))) 8 =
      .rest (xs.map .num) := local?_same _ (by
        have : (setLocal (initialLocals (M := M) [this, new, .list r] q.size) 3 (.list c)).size = 10 := by
          simp only [size_setLocal]; rw [hsize]; rfl
        rw [this]; decide)
  have list : IsList σ₁ c (([] : List M.Number).map .num) := by simpa using IsList.of makes
  rw [hid]
  simpa using max_coerce has own makes.1 xs hsL h3 h8 list (Keeps.list makes)

/-! ## Math.min -/

/-- The second loop of Math.min: the coerced Numbers are looked at, one after the other. -/
theorem min_loop (own : P.def? n%"%Math.min%" = (Es2026.def? n%"%Math.min%").map Def.plain) {σ₀ : M.Store} :
    ∀ (ys : List M.Number) {σ : M.Store} {L : Locals M} {lowest : M.Number},
      L.size = 10 → local? L 6 = .num lowest → local? L 8 = .rest (ys.map .num) → Keeps σ₀ σ →
      Ends P H cx ag anywhere σ n%"%Math.min%" 9 L fun v σ' =>
        v = .normal (.num (least ys lowest)) ∧ Keeps σ₀ σ'
  | [], _, L, lowest, _, h6, h8, hk => by
    have hf : fetch P n%"%Math.min%" 9 = some ⟨4, .next 7 8 7⟩ := (fetch_min own 9).trans rfl
    refine .past hf (by rw [h8]; rfl) ?_
    have hf17 : fetch P n%"%Math.min%" 17 = some ⟨5, .ret (Exp.asCompletion (.var 6))⟩ := (fetch_min own 17).trans rfl
    exact .ret hf17 (fun E _ => eval_as_num (eval_var h6 nofun)) ⟨rfl, hk⟩
  | y :: ys, σ, L, lowest, hs, h6, h8, hk => by
    have hf : fetch P n%"%Math.min%" 9 = some ⟨4, .next 7 8 7⟩ := (fetch_min own 9).trans rfl
    refine .next hf (v := .num y) (w := .rest (ys.map .num)) (by rw [h8]; rfl) ?_
    let L₁ := setLocal (setLocal L 8 (.rest (ys.map .num))) 7 (.num y)
    have hs₁ : L₁.size = 10 := by simp only [L₁, size_setLocal, hs]
    have h6₁ : local? L₁ 6 = .num lowest := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h6)
    have h7₁ : local? L₁ 7 = .num y := local?_same _ (by simp only [size_setLocal, hs]; decide)
    have h8₁ : local? L₁ 8 = .rest (ys.map .num) := (local?_apart _ (by decide)).trans (local?_same _ (by rw [hs]; decide))
    have hf10 : fetch P n%"%Math.min%" 10 = some ⟨1025, .branch (.is (.var 7) (.lit (.number .nan))) 1⟩ := (fetch_min own 10).trans rfl
    refine .branch hf10 (b := M.numIs y M.numNaN) (fun E _ => test_is_nan h7₁) (fun hnan => ?_) fun hnan => ?_
    · have hf11 : fetch P n%"%Math.min%" 11 = some ⟨262400, .ret (Exp.asCompletion (.lit (.number .nan)))⟩ := (fetch_min own 11).trans rfl
      refine .ret hf11 (fun E _ => rfl) ⟨?_, hk⟩
      simp [least, hnan]
    · have hnan0 : M.numIs y M.numNaN = false := hnan
      have hf12 : fetch P n%"%Math.min%" 12 =
          some ⟨1026, .branch (.and [.is (.var 7) (.lit (.number .negativeZero)), .is (.var 6) (.lit (.number (.rational 0 1)))]) 1⟩ :=
        (fetch_min own 12).trans rfl
      refine .branch hf12 (b := M.numIs y M.numNegZero && M.numIs lowest (M.numOf (.int 0)))
        (fun E _ => test_and (test_minus0 h7₁) (fun _ => test_plus0 h6₁) fun _ => rfl) (fun hz => ?_) fun hz => ?_
      · have hf13 : fetch P n%"%Math.min%" 13 = some ⟨262656, .eval 6 (.lit (.number .negativeZero))⟩ := (fetch_min own 13).trans rfl
        refine .eval hf13 (v := .num M.numNegZero) (σ' := σ) (fun E _ => rfl) ?_
        let L₂ := setLocal L₁ 6 (.num M.numNegZero)
        have hs₂ : L₂.size = 10 := by simp only [L₂, size_setLocal, hs₁]
        have h6₂ : local? L₂ 6 = .num M.numNegZero := local?_same _ (by rw [hs₁]; decide)
        have h7₂ : local? L₂ 7 = .num y := (local?_apart _ (by decide)).trans h7₁
        have h8₂ : local? L₂ 8 = .rest (ys.map .num) := (local?_apart _ (by decide)).trans h8₁
        have hf14 : fetch P n%"%Math.min%" 14 = some ⟨1027, .branch (.compare .lt (.var 7) (.var 6)) 1⟩ := (fetch_min own 14).trans rfl
        refine .branch hf14 (b := M.numLt y M.numNegZero) (fun E _ => test_lt h7₂ h6₂) (fun hlt => ?_) fun hlt => ?_
        · have hf15 : fetch P n%"%Math.min%" 15 = some ⟨262912, .eval 6 (.var 7)⟩ := (fetch_min own 15).trans rfl
          refine .eval hf15 (v := .num y) (σ' := σ) (fun E _ => eval_var h7₂ nofun) ?_
          have hf16 : fetch P n%"%Math.min%" 16 = some ⟨4, .loop 7⟩ := (fetch_min own 16).trans rfl
          refine .loop hf16 ?_
          refine (min_loop own ys (L := setLocal L₂ 6 (.num y)) (by simp only [size_setLocal, hs₂])
            (local?_same _ (by rw [hs₂]; decide)) ((local?_apart _ (by decide)).trans h8₂) hk).imp
            fun v σ' ⟨e, k⟩ => ⟨?_, k⟩
          have hy : y = M.numNegZero := eq_minus0 (Bool.and_eq_true_iff.1 hz).1
          have : M.numLt y M.numNegZero = false := by rw [hy, not_lt_minus0]
          rw [this] at hlt; cases hlt
        · have hf16 : fetch P n%"%Math.min%" 16 = some ⟨4, .loop 7⟩ := (fetch_min own 16).trans rfl
          refine .loop hf16 ?_
          refine (min_loop own ys hs₂ h6₂ h8₂ hk).imp fun v σ' ⟨e, k⟩ => ⟨?_, k⟩
          have hy : y = M.numNegZero := eq_minus0 (Bool.and_eq_true_iff.1 hz).1
          have hl0 : M.numIs lowest (M.numOf (.int 0)) = true := (Bool.and_eq_true_iff.1 hz).2
          rw [e, hy]
          simp [least, nan_minus0, same_minus0, hl0]
      · have hf14 : fetch P n%"%Math.min%" 14 = some ⟨1027, .branch (.compare .lt (.var 7) (.var 6)) 1⟩ := (fetch_min own 14).trans rfl
        refine .branch hf14 (b := M.numLt y lowest) (fun E _ => test_lt h7₁ h6₁) (fun hlt => ?_) fun hlt => ?_
        · have hf15 : fetch P n%"%Math.min%" 15 = some ⟨262912, .eval 6 (.var 7)⟩ := (fetch_min own 15).trans rfl
          refine .eval hf15 (v := .num y) (σ' := σ) (fun E _ => eval_var h7₁ nofun) ?_
          have hf16 : fetch P n%"%Math.min%" 16 = some ⟨4, .loop 7⟩ := (fetch_min own 16).trans rfl
          refine .loop hf16 ?_
          refine (min_loop own ys (L := setLocal L₁ 6 (.num y)) (by simp only [size_setLocal, hs₁])
            (local?_same _ (by rw [hs₁]; decide)) ((local?_apart _ (by decide)).trans h8₁) hk).imp
            fun v σ' ⟨e, k⟩ => ⟨?_, k⟩
          have hz0 : (M.numIs y M.numNegZero && M.numIs lowest (M.numOf (.int 0))) = false := hz
          simp [least, hnan0, hz0, hlt, e]
        · have hf16 : fetch P n%"%Math.min%" 16 = some ⟨4, .loop 7⟩ := (fetch_min own 16).trans rfl
          refine .loop hf16 ?_
          refine (min_loop own ys hs₁ h6₁ h8₁ hk).imp fun v σ' ⟨e, k⟩ => ⟨?_, k⟩
          have hz0 : (M.numIs y M.numNegZero && M.numIs lowest (M.numOf (.int 0))) = false := hz
          have hlt0 : M.numLt y lowest = false := hlt
          simp [least, hnan0, hz0, hlt0, e]

/-- After the Numbers are in the List `c`, Math.min looks for the least. -/
theorem min_from7 (own : P.def? n%"%Math.min%" = (Es2026.def? n%"%Math.min%").map Def.plain) {σ₀ σ : M.Store} {L : Locals M} {c : Ref}
    {xs : List M.Number} (hs : L.size = 10) (h3 : local? L 3 = .list c) (hc : M.elems σ c = xs.map .num) (hk : Keeps σ₀ σ) :
    Ends P H cx ag anywhere σ n%"%Math.min%" 7 L fun v σ' => v = .normal (.num (least xs (M.numOf .posInf))) ∧ Keeps σ₀ σ' := by
  have hf7 : fetch P n%"%Math.min%" 7 = some ⟨3, .eval 6 (.lit (.number (.infinity false)))⟩ := (fetch_min own 7).trans rfl
  refine .eval hf7 (v := .num (M.numOf .posInf)) (σ' := σ) (fun E _ => rfl) ?_
  have hf8 : fetch P n%"%Math.min%" 8 = some ⟨4, .eval 8 (Exp.elements (.var 3))⟩ := (fetch_min own 8).trans rfl
  refine .eval hf8 (v := .rest (xs.map .num)) (σ' := σ)
    (fun E _ => (eval_elements (i := 3) ((local?_apart _ (by decide)).trans h3)).trans
      (congrArg (Res.ok (M := M) · σ) (congrArg Val.rest hc))) ?_
  refine min_loop own xs (by simp only [size_setLocal, hs])
    ((local?_apart _ (by decide)).trans (local?_same _ (by rw [hs]; decide)))
    (local?_same _ (by simp only [size_setLocal, hs]; decide)) hk

/-- The first loop of Math.min: every argument is a Number, and they are appended to the List `c`. -/
theorem min_coerce (has : HasSteps P) (own : P.def? n%"%Math.min%" = (Es2026.def? n%"%Math.min%").map Def.plain)
    {σ₀ : M.Store} {c : Ref} (fresh : M.contents σ₀ c = .none M.toSorts) :
    ∀ (ys : List M.Number) {σ : M.Store} {L : Locals M} {done : List M.Number},
      L.size = 10 → local? L 3 = .list c → local? L 8 = .rest (ys.map .num) →
      IsList σ c (done.map .num) → Keeps σ₀ σ →
      Ends P H cx ag anywhere σ n%"%Math.min%" 2 L fun v σ' =>
        v = .normal (.num (least (done ++ ys) (M.numOf .posInf))) ∧ Keeps σ₀ σ'
  | [], _, L, done, hs, h3, h8, list, hk => by
    have hf : fetch P n%"%Math.min%" 2 = some ⟨2, .next 4 8 4⟩ := (fetch_min own 2).trans rfl
    refine .past hf (by rw [h8]; rfl) ?_
    simpa using min_from7 (xs := done) own hs h3 list.2 hk
  | y :: ys, σ, L, done, hs, h3, h8, list, hk => by
    have hf : fetch P n%"%Math.min%" 2 = some ⟨2, .next 4 8 4⟩ := (fetch_min own 2).trans rfl
    refine .next hf (v := .num y) (w := .rest (ys.map .num)) (by rw [h8]; rfl) ?_
    let L₁ := setLocal (setLocal L 8 (.rest (ys.map .num))) 4 (.num y)
    have hs₁ : L₁.size = 10 := by simp only [L₁, size_setLocal, hs]
    have h3₁ : local? L₁ 3 = .list c := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h3)
    have h4₁ : local? L₁ 4 = .num y := local?_same _ (by simp only [size_setLocal, hs]; decide)
    have h8₁ : local? L₁ 8 = .rest (ys.map .num) := (local?_apart _ (by decide)).trans (local?_same _ (by rw [hs]; decide))
    have hf3 : fetch P n%"%Math.min%" 3 = some ⟨513, .call 9 (.alg n%"ToNumber") [.var 4]⟩ := (fetch_min own 3).trans rfl
    refine .gives hf3 (vs := [.num y]) (fun E _ => by
      show prependTo (local? L₁ 4) (.ok [] σ) = _
      rw [h4₁]; rfl) (number has.numbers) fun v σ₁ ⟨e, kσ⟩ => ?_
    subst e
    cases kσ
    have hf4 : fetch P n%"%Math.min%" 4 = some ⟨513, .returnIfAbrupt 5 (.var 9)⟩ := (fetch_min own 4).trans rfl
    refine .unwrap hf4 (v := .num y) (local?_same _ (by rw [hs₁]; decide)) ?_
    let L₂ := setLocal (setLocal L₁ 9 (.normal (.num y))) 5 (.num y)
    have hs₂ : L₂.size = 10 := by simp only [L₂, size_setLocal, hs₁]
    have h3₂ : local? L₂ 3 = .list c := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h3₁)
    have h5₂ : local? L₂ 5 = .num y := local?_same _ (by simp only [size_setLocal, hs₁]; decide)
    have hf5 : fetch P n%"%Math.min%" 5 = some ⟨514, .act .append [.var 5, .var 3]⟩ := (fetch_min own 5).trans rfl
    refine .act hf5 (vs := [.num y, .list c]) (σ' := M.push σ c (.num y))
      (fun E _ => evalArgs_two (eval_var h5₂ nofun) (eval_var h3₂ nofun)) (fun E _ => rfl) ?_
    have hf6 : fetch P n%"%Math.min%" 6 = some ⟨2, .loop 4⟩ := (fetch_min own 6).trans rfl
    refine .loop hf6 ?_
    have list' : IsList (M.push σ c (.num y)) c ((done ++ [y]).map .num) := by
      rw [List.map_append]; exact isList_push list
    have h8' : local? L₂ 8 = .rest (ys.map .num) :=
      (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h8₁)
    refine (min_coerce has own fresh ys hs₂ h3₂ h8' list' (keeps_push hk fresh (kind_of_there list.1))).imp fun v σ' ⟨e, k⟩ => ⟨?_, k⟩
    rw [e, List.append_assoc]; rfl

/-- Math.min (§21.3.2.27) for a List of Numbers. -/
theorem min_steps (has : HasSteps P) (own : P.def? n%"%Math.min%" = (Es2026.def? n%"%Math.min%").map Def.plain) (this new : Value M) (r : Ref)
    (xs : List M.Number) (are : M.elems σ r = xs.map .num) :
    ∃ q, P.def? n%"%Math.min%" = some (.proc q) ∧ q.shortcut = none ∧
      Ends P H cx ag anywhere σ q.id 0 (initialLocals [this, new, .list r] q.size) fun v σ' =>
        v = .normal (.num (least xs (M.numOf .posInf))) ∧ Keeps σ σ' := by
  obtain ⟨q₀, hq₀⟩ : ∃ q, Es2026.def? n%"%Math.min%" = some (.proc q) := ⟨_, rfl⟩
  let q := { q₀ with shortcut := none }
  have hd : P.def? n%"%Math.min%" = some (.proc q) := by rw [own, hq₀]; rfl
  obtain ⟨c, σ₁, made, makes⟩ := newList_makes σ ([] : List (Value M))
  refine ⟨q, hd, rfl, ?_⟩
  have hid : q.id = n%"%Math.min%" := by cases hq₀; rfl
  have hsize : q.size = 10 := by cases hq₀; rfl
  have hf0 : fetch P q.id 0 = some ⟨1, .eval 3 (.list [])⟩ := by rw [hid]; exact (fetch_min own 0).trans rfl
  refine .eval hf0 (v := .list c) (σ' := σ₁) (fun E _ => eval_empty made) ?_
  have h2 : local? (setLocal (initialLocals (M := M) [this, new, .list r] q.size) 3 (.list c)) 2 = .list r := by
    rw [local?_apart _ (by decide), local?_start]; rfl
  have hf1 : fetch P q.id 1 = some ⟨2, .eval 8 (Exp.elements (.var 2))⟩ := by rw [hid]; exact (fetch_min own 1).trans rfl
  have elems := elems_made makes xs are
  refine .eval hf1 (v := .rest (xs.map .num)) (σ' := σ₁)
    (fun E _ => (eval_elements h2).trans (congrArg (Res.ok (M := M) · σ₁) (congrArg Val.rest elems))) ?_
  have hsL : (setLocal (setLocal (initialLocals (M := M) [this, new, .list r] q.size) 3 (.list c)) 8 (.rest (xs.map .num))).size = 10 := by
    simp only [size_setLocal, hsize]; rfl
  have h3 : local? (setLocal (setLocal (initialLocals (M := M) [this, new, .list r] q.size) 3 (.list c)) 8 (.rest (xs.map .num))) 3 = .list c :=
    (local?_apart _ (by decide)).trans (local?_same _ (by
      have : (initialLocals (M := M) [this, new, .list r] q.size).size = 10 := by rw [hsize]; rfl
      rw [this]; decide))
  have h8 : local? (setLocal (setLocal (initialLocals (M := M) [this, new, .list r] q.size) 3 (.list c)) 8 (.rest (xs.map .num))) 8 =
      .rest (xs.map .num) := local?_same _ (by
        have : (setLocal (initialLocals (M := M) [this, new, .list r] q.size) 3 (.list c)).size = 10 := by
          simp only [size_setLocal]; rw [hsize]; rfl
        rw [this]; decide)
  have list : IsList σ₁ c (([] : List M.Number).map .num) := by simpa using IsList.of makes
  rw [hid]
  simpa using min_coerce has own makes.1 xs hsL h3 h8 list (Keeps.list makes)

end Facts
