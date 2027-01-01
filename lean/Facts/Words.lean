import Facts.Rounding

/-!
# What Math.clz32 and Math.imul return

`Math.clz32` (§21.3.2.11) and `Math.imul` (§21.3.2.19) make 32 bits of their arguments first. Here is what they return for every Number, in every model, with every host, and for
every program that has these steps of ES2026. A BigInt has room for 64 bits, as ToUint32 asks (spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect
open EcmaEngine.ShortcutCorrect.Dates (eval_var evalArgs_one evalArgs_two eval_prim eval_sub eval_modulo eval_mul test_compare)
open EcmaEngine.ShortcutCorrect.Numbers

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref}

/-- How many of the 32 bits of a Number are 0 before the first 1 (§21.3.2.11). -/
def leadingZerosOf (x : M.Number) : Nat := if bits32 x = 0 then 32 else 31 - (bits32 x).log2

theorem bits32_lt (x : M.Number) : bits32 x < 4294967296 := by
  have := bits32_eq (M := M) x
  omega

/-- The leading zeros of a Number that ToUint32 has returned. -/
theorem eval_leading {E : Env M} {L : Locals M} {i : Nat} {x : M.Number} (hi : local? L i = .num (M.numOf (.int (bits32 x)))) :
    eval E L (.prim .leadingZeros [.var i]) σ = .ok (Prim.nat (leadingZerosOf x)) σ := by
  rw [eval_prim (evalArgs_one (eval_var hi nofun) rfl)]
  show (match M.numMath (M.numOf (.int (bits32 x))) with
    | some (.int 0) => Prim.pure (Prim.nat 32) σ
    | some (.int (.ofNat n)) => match Nat.blt n 4294967296 with
      | true => Prim.pure (Prim.nat (31 - log2 n)) σ
      | false => Prim.badArgs σ
    | _ => Prim.badArgs σ) = _
  have hm : M.numMath (M.numOf (.int (bits32 x))) = some (.int (bits32 x)) := Dates.math_int (bits32_small x)
  rw [hm]
  unfold leadingZerosOf
  cases hn : bits32 x with
  | zero => rfl
  | succ k =>
    have of : ((k.succ : Nat) : Int) = .ofNat k.succ := rfl
    have small : Nat.blt k.succ 4294967296 = true := (Nat.blt_eq).mpr (by have := bits32_lt (M := M) x; omega)
    rw [ite_eq_right (Nat.succ_ne_zero k), of]
    change (match Nat.blt k.succ 4294967296 with
      | true => Prim.pure (Prim.nat (31 - log2 k.succ)) σ
      | false => Prim.badArgs σ) = _
    rw [small, log2_eq]
    rfl

/-- A Number that an algorithm returns in a Completion Record, from a mathematical integer. -/
theorem eval_from_int {E : Env M} {L : Locals M} {e : Exp} {n : Int} (he : eval E L e σ = .ok (Dates.int n) σ) :
    eval E L (.asCompletion (.prim .toNumber [e])) σ = .ok (.normal (.num (M.numOf (.int n)))) σ := by
  show toCompletion (eval E L (.prim .toNumber [e]) σ) = _
  rw [eval_result he]; rfl

/-- Math.clz32 (§21.3.2.11) -/
theorem clz32_steps (has : HasSteps P) (bits : 64 ≤ M.limits.bigIntBits) (own : P.def? n%"%Math.clz32%" = (Es2026.def? n%"%Math.clz32%").map Def.plain)
    (this new : Value M) (x : M.Number) :
    EndsIn P H cx ag σ n%"%Math.clz32%" [this, new, .num x] fun v σ' => v = .normal (.num (M.numOf (.int (leadingZerosOf x)))) ∧ σ' = σ := by
  have at_ := fetch_same own
  refine ⟨_, own, rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (to_uint32 has bits x) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl ?_
  refine .eval (at_ 2) (v := Prim.nat (leadingZerosOf x)) (fun E _ => eval_leading rfl) ?_
  exact .ret (at_ 3) (fun E _ => eval_from_int (eval_var rfl nofun)) ⟨rfl, rfl⟩

/-- The low 32 bits of the product of two Numbers. -/
theorem product_mod (x y : M.Number) : ((bits32 x : Int) * bits32 y) % 4294967296 = (((bits32 x * bits32 y) % 4294967296 : Nat) : Int) := by
  have hx := bits32_lt (M := M) x
  have hy := bits32_lt (M := M) y
  have : bits32 x * bits32 y % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  omega

theorem signed32_product (x y : M.Number) :
    Prim.signed32 ((bits32 x : Int) * bits32 y) =
      if 2147483648 ≤ (bits32 x * bits32 y) % 4294967296 then
        (((bits32 x * bits32 y) % 4294967296 : Nat) : Int) - 4294967296
      else (((bits32 x * bits32 y) % 4294967296 : Nat) : Int) := by
  rw [signed32_eq]
  have := product_mod (M := M) x y
  split <;> omega

/-- Math.imul (§21.3.2.19) -/
theorem imul_steps (has : HasSteps P) (own : P.def? n%"%Math.imul%" = (Es2026.def? n%"%Math.imul%").map Def.plain) (bits : 64 ≤ M.limits.bigIntBits) (this new : Value M)
    (x y : M.Number) : EndsIn P H cx ag σ n%"%Math.imul%" [this, new, .num x, .num y] fun v σ' =>
      v = .normal (.num (M.numOf (.int (Prim.signed32 (bits32 x * bits32 y))))) ∧ σ' = σ := by
  have at_ := fetch_same own
  refine ⟨_, own, rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (to_uint32 has bits x) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl ?_
  refine .eval (at_ 2) (v := Dates.int (bits32 x)) (σ' := σ₁) (fun E _ => eval_whole (i := 7) rfl (bits32_small x)) ?_
  refine .gives (at_ 3) (vs := [.num y]) (fun E _ => rfl) (to_uint32 has bits y) fun v σ₂ ⟨e, k⟩ => ?_
  subst e; subst k
  refine .unwrap (at_ 4) rfl ?_
  refine .eval (at_ 5) (v := Dates.int (bits32 y)) (σ' := σ₂) (fun E _ => eval_whole (i := 7) rfl (bits32_small y)) ?_
  refine .eval (at_ 6) (v := Dates.int (((bits32 x * bits32 y) % 4294967296 : Nat) : Int)) (σ' := σ₂) (fun E _ => ?_) ?_
  · exact (eval_modulo (by decide)
      (eval_mul (eval_var rfl nofun) (eval_var rfl nofun))
      (eval_power (n := 32) (by decide) bits)).trans
      (congrArg (Res.ok · σ₂) (congrArg Dates.int (product_mod x y)))
  refine .branch (at_ 7) (fun E _ => test_compare .ge (a := ((bits32 x * bits32 y) % 4294967296 : Nat))
      (b := 2147483648) (eval_var rfl nofun) (eval_power (n := 31) (by decide) bits))
    (fun h => .ret (at_ 8) (fun E _ => eval_from_int (eval_sub (a := (((bits32 x * bits32 y) % 4294967296 : Nat) : Int)) (b := 4294967296)
      (eval_var rfl nofun) (eval_power (n := 32) (by decide) bits))) ⟨?_, rfl⟩)
    fun h => .ret (at_ 9) (fun E _ => eval_from_int (eval_var rfl nofun)) ⟨?_, rfl⟩
  · have ge : 2147483648 ≤ (bits32 x * bits32 y) % 4294967296 := by
      have := of_decide_eq_true h; omega
    rw [signed32_product, ite_eq_left ge]
  · have ge : ¬2147483648 ≤ (bits32 x * bits32 y) % 4294967296 := by
      have := of_decide_eq_false h; omega
    rw [signed32_product, ite_eq_right ge]

end Facts
