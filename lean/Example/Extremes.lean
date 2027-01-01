import EcmaEngine.KernelProgram
import Facts.Extremes

/-!
What `Math.max` and `Math.min` return, on lean-web's machine: the Number that `Facts.greatest` and `Facts.least` say, for no argument, for *NaN*, and for *+0* and *-0*. A
statement that `Math.max` of *1* and *2* is *1*, or that `Math.max` of nothing is *0*, could not be proved (spec 025 FR5).
-/

namespace Example.Extremes

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := model .v8

/-- What `%Math.max%` or `%Math.min%` returns of some Numbers. The rest parameter makes the List of them. -/
def run (a : AlgId) (xs : List Js.Number) : Option (Value Js) :=
  match activate (M := Js) es2026 a ([.undefined, .undefined] ++ xs.map .num) Js.empty with
  | .ok (frame, σ) => go 200 ⟨[frame], [], 0, σ, (), 0⟩
  | .error _ => none
where
  go : Nat → Config Js host → Option (Value Js)
    | 0, _ => none
    | n + 1, c => match Machine.step es2026 host c with
      | .next c => go n c
      | .done v _ => some v
      | _ => none

/-- What `%Math.max%` returns of some Numbers. -/
def max (xs : List Js.Number) : Option (Value Js) := run n%"%Math.max%" xs

/-- What `%Math.min%` returns of some Numbers. -/
def min (xs : List Js.Number) : Option (Value Js) := run n%"%Math.min%" xs

/-- The Number that `Math.max` says. -/
def wantedMax (xs : List Js.Number) : Value Js := .normal (.num (greatest xs (Js.numOf .negInf)))

/-- The Number that `Math.min` says. -/
def wantedMin (xs : List Js.Number) : Value Js := .normal (.num (least xs (Js.numOf .posInf)))

#guard max [] == some (wantedMax [])
#guard max [Js.numOf (.int 1), Js.numOf (.int 2)] == some (wantedMax [Js.numOf (.int 1), Js.numOf (.int 2)])
#guard max [Js.numOf (.int 2), Js.numNaN, Js.numOf (.int 1)] == some (wantedMax [Js.numOf (.int 2), Js.numNaN, Js.numOf (.int 1)])
#guard max [Js.numNegZero, Js.numOf (.int 0)] == some (wantedMax [Js.numNegZero, Js.numOf (.int 0)])
#guard max [Js.numOf (.int 0), Js.numNegZero] == some (wantedMax [Js.numOf (.int 0), Js.numNegZero])
#guard min [] == some (wantedMin [])
#guard min [Js.numOf (.int 1), Js.numOf (.int 2)] == some (wantedMin [Js.numOf (.int 1), Js.numOf (.int 2)])
#guard min [Js.numOf (.int 0), Js.numNegZero] == some (wantedMin [Js.numOf (.int 0), Js.numNegZero])
#guard min [Js.numNegZero, Js.numOf (.int 0)] == some (wantedMin [Js.numNegZero, Js.numOf (.int 0)])

-- A wrong statement: the greatest of 1 and 2 is 2, and of nothing is -∞.
#guard max [Js.numOf (.int 1), Js.numOf (.int 2)] != some (.normal (.num (Js.numOf (.int 1))))
#guard max [] != some (.normal (.num (Js.numOf (.int 0))))
#guard min [Js.numOf (.int 1), Js.numOf (.int 2)] != some (.normal (.num (Js.numOf (.int 2))))
#guard min [] != some (.normal (.num (Js.numOf (.int 0))))

end Example.Extremes
