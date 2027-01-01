import EcmaEngine.KernelProgram
import Facts.Sign

/-!
What `Math.sign` returns, on lean-web's machine: the Number that `Facts.signOf` says, for a negative one, a zero, *NaN* and an infinity. A statement that `Math.sign` of *-2* is *2*
could not be proved (spec 025 FR5).
-/

namespace Example.Sign

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := model .v8

/-- What `%Math.sign%` returns of a Number. -/
def signed (x : Js.Number) : Option (Value Js) :=
  match activate (M := Js) es2026 n%"%Math.sign%" [.undefined, .undefined, .num x] Js.empty with
  | .ok (frame, σ) => go 50 ⟨[frame], [], 0, σ, (), 0⟩
  | .error _ => none
where
  go : Nat → Config Js host → Option (Value Js)
    | 0, _ => none
    | n + 1, c => match Machine.step es2026 host c with
      | .next c => go n c
      | .done v _ => some v
      | _ => none

/-- The Number that the statement says. -/
def wanted (x : Js.Number) : Value Js := .normal (.num (signOf x))

#guard signed (Js.numOf (.int (-2))) == some (wanted (Js.numOf (.int (-2))))
#guard signed (Js.numOf (.int 3)) == some (wanted (Js.numOf (.int 3)))
#guard signed (Js.numOf (.int 0)) == some (wanted (Js.numOf (.int 0)))
#guard signed Js.numNegZero == some (wanted Js.numNegZero)
#guard signed Js.numNaN == some (wanted Js.numNaN)
#guard signed (Js.numOf .posInf) == some (wanted (Js.numOf .posInf))
#guard signed (Js.numOf .negInf) == some (wanted (Js.numOf .negInf))

-- A wrong statement: the sign of -2 is not 2, and not the absolute value.
#guard signed (Js.numOf (.int (-2))) != some (.normal (.num (Js.numOf (.int 2))))
#guard signed (Js.numOf (.int (-2))) != some (.normal (.num (magnitudeOf (Js.numOf (.int (-2))))))

end Example.Sign
