import Facts.Rounding

/-!
# What Math.sign returns

`Math.sign` (§21.3.2.30) asks whether a Number is *NaN*, a zero, or below *-0*, and then returns that Number, *-1* or *1*. Here is what it returns for every Number, in
every model, with every host, and for every program that has these steps of ES2026 (spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect
open EcmaEngine.ShortcutCorrect.Dates (eval_var)
open EcmaEngine.ShortcutCorrect.Numbers

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref}

/-- The sign of a Number (§21.3.2.30): 1 or -1, and a zero and *NaN* as they are. -/
def signOf (x : M.Number) : M.Number :=
  match M.numView x with
  | .posInf => M.numOf (.int 1)
  | .negInf => M.numOf (.int (-1))
  | .real q => if q = 0 then x else M.numOf (.int (if q < 0 then -1 else 1))
  | _ => x

/-- "_x_ is *NaN*, *+0* or *-0*" -/
theorem test_same_as_zero {E : Env M} {L : Locals M} {i : Nat} {x : M.Number} {v : NumberView} (hi : local? L i = .num x) (hx : M.numView x = v) :
    test E L (.isOneOf (.var i) [.lit (.number .nan), .lit (.number (.rational 0 1)), .lit (.number .negativeZero)]) σ =
      .ok (decide (v = .nan) || v.isZero) σ := by
  show aboutAll firstIsAmong (andThen (evalAll E L [.lit (.number .nan), .lit (.number (.rational 0 1)), .lit (.number .negativeZero)]) (readLocal (local? L i) σ)) = _
  rw [hi]
  show Res.ok (isAmong (Val.num x) [.num M.numNaN, .num (M.numOf (.int 0)), .num M.numNegZero]) σ = _
  have same (y : M.Number) : isSame (.num x : Value M) (.num y) = M.numIs x y := rfl
  simp only [isAmong, same, numIs_of_view hx M.laws.numView_nan, numIs_of_view hx view_zero, numIs_of_view hx M.laws.numView_negZero]
  congr 1
  cases v <;> simp [NumberView.isZero] <;> split <;> simp_all

/-- Math.sign (§21.3.2.30) -/
theorem sign_steps (has : HasSteps P) (own : P.def? n%"%Math.sign%" = (Es2026.def? n%"%Math.sign%").map Def.plain) (this new : Value M) (x : M.Number) :
    EndsIn P H cx ag σ n%"%Math.sign%" [this, new, .num x] fun v σ' => v = .normal (.num (signOf x)) ∧ σ' = σ := by
  have at_ := fetch_same own
  refine ⟨_, own, rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (number has.numbers) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl ?_
  generalize hx : M.numView x = v
  have itself (h : signOf x = x) : (.normal (.num x) : Value M) = .normal (.num (signOf x)) := by rw [h]
  refine .branch (at_ 2) (b := decide (v = .nan) || v.isZero) (fun E _ => test_same_as_zero rfl hx)
    (fun h => .ret (at_ 3) (v := .normal (.num x)) (fun E _ => rfl) ⟨itself ?_, rfl⟩) fun h₀ => ?_
  · unfold signOf; rw [hx]
    cases v with
    | nan | negZero => rfl
    | real q =>
      obtain rfl : q = 0 := by simpa [NumberView.isZero] using h
      rfl
    | _ => first | rfl | cases h
  refine .branch (at_ 4) (fun E _ => test_below rfl hx) (fun h => .ret (at_ 5) (v := .normal (.num (M.numOf (.int (-1))))) (fun E _ => rfl) ⟨?_, rfl⟩)
    fun h₁ => .ret (at_ 6) (v := .normal (.num (M.numOf (.int 1)))) (fun E _ => rfl) ⟨?_, rfl⟩
  · unfold signOf; rw [hx]
    cases v with
    | negInf => rfl
    | real q =>
      have below : q < 0 := of_decide_eq_true h
      have ne : q ≠ 0 := by rintro rfl; cases h₀
      simp [below, ne]
    | _ => cases h
  · unfold signOf; rw [hx]
    cases v with
    | posInf => rfl
    | real q =>
      have notBelow : ¬q < 0 := of_decide_eq_false h₁
      have ne : q ≠ 0 := by rintro rfl; cases h₀
      simp [notBelow, ne]
    | nan | negZero => cases h₀
    | negInf => cases h₁

end Facts
