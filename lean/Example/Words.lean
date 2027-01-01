import EcmaEngine.KernelProgram
import Facts.Words

/-!
What `Math.clz32` and `Math.imul` return, on lean-web's machine: the Number that `Facts.leadingZerosOf` and the low 32 bits of the product say. A statement that `Math.clz32` of
*0* is *0*, or that `Math.imul` of *-1* and *2* is *4294967294*, could not be proved (spec 025 FR5).
-/

namespace Example.Words

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := model .v8

/-- What an algorithm of Math returns of one or two Numbers. -/
def run (a : AlgId) (vs : List (Value Js)) : Option (Value Js) :=
  match activate (M := Js) es2026 a vs Js.empty with
  | .ok (frame, σ) => go 80 ⟨[frame], [], 0, σ, (), 0⟩
  | .error _ => none
where
  go : Nat → Config Js host → Option (Value Js)
    | 0, _ => none
    | n + 1, c => match Machine.step es2026 host c with
      | .next c => go n c
      | .done v _ => some v
      | _ => none

/-- What `%Math.clz32%` returns of a Number. -/
def clz32 (x : Js.Number) : Option (Value Js) :=
  run n%"%Math.clz32%" [.undefined, .undefined, .num x]

/-- What `%Math.imul%` returns of two Numbers. -/
def imul (x y : Js.Number) : Option (Value Js) :=
  run n%"%Math.imul%" [.undefined, .undefined, .num x, .num y]

/-- The Number that `Math.clz32` says. -/
def wantedClz (x : Js.Number) : Value Js := .normal (.num (Js.numOf (.int (leadingZerosOf x))))

/-- The Number that `Math.imul` says. -/
def wantedImul (x y : Js.Number) : Value Js := .normal (.num (Js.numOf (.int (Prim.signed32 (bits32 x * bits32 y)))))

#guard clz32 (Js.numOf (.int 0)) == some (wantedClz (Js.numOf (.int 0)))
#guard clz32 (Js.numOf (.int 1)) == some (wantedClz (Js.numOf (.int 1)))
#guard clz32 (Js.numOf (.int 1000)) == some (wantedClz (Js.numOf (.int 1000)))
#guard clz32 Js.numNaN == some (wantedClz Js.numNaN)
#guard clz32 (Js.numOf .posInf) == some (wantedClz (Js.numOf .posInf))
#guard imul (Js.numOf (.int 3)) (Js.numOf (.int 7)) == some (wantedImul (Js.numOf (.int 3)) (Js.numOf (.int 7)))
#guard imul (Js.numOf (.int (-1))) (Js.numOf (.int 2)) == some (wantedImul (Js.numOf (.int (-1))) (Js.numOf (.int 2)))
#guard imul (Js.numOf (.int 65535)) (Js.numOf (.int 65535)) == some (wantedImul (Js.numOf (.int 65535)) (Js.numOf (.int 65535)))

-- A wrong statement: `Math.clz32` of 0 is 32, and `Math.imul` of -1 and 2 is -2.
#guard clz32 (Js.numOf (.int 0)) != some (.normal (.num (Js.numOf (.int 0))))
#guard imul (Js.numOf (.int (-1))) (Js.numOf (.int 2)) != some (.normal (.num (Js.numOf (.int 4294967294))))

end Example.Words
