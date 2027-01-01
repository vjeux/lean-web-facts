import EcmaEngine.KernelProgram
import Facts.Radix

/-!
What Number::toString returns with a radix other than 10, on lean-web's machine: the String that `Facts.unitsIn` says, for *NaN*, zeros, infinities, a negative Number, and a few
whole Numbers in radixes 2 and 16. A statement that 255 with the radix 16 is *"255"*, or that 8 with the radix 2 is *"8"*, could not be proved (spec 025 FR5).
-/

namespace Example.Radix

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := model .v8

/-- What Number::toString returns of a Number and a radix. -/
def texted (x : Js.Number) (radix : Nat) : Option (Value Js) :=
  match activate (M := Js) es2026 n%"Number::toString" [.num x, Prim.nat radix] Js.empty with
  | .ok (frame, σ) => go 80 ⟨[frame], [], 0, σ, (), 0⟩
  | .error _ => none
where
  go : Nat → Config Js host → Option (Value Js)
    | 0, _ => none
    | n + 1, c => match Machine.step es2026 host c with
      | .next c => go n c
      | .done v _ => some v
      | _ => none

/-- The String that the statement says. -/
def wanted (x : Js.Number) (radix : Nat) : Value Js := .str (Js.strOfUnits (unitsIn radix x))

#guard texted Js.numNaN 16 == some (wanted Js.numNaN 16)
#guard texted (Js.numOf (.int 0)) 16 == some (wanted (Js.numOf (.int 0)) 16)
#guard texted Js.numNegZero 2 == some (wanted Js.numNegZero 2)
#guard texted (Js.numOf .posInf) 16 == some (wanted (Js.numOf .posInf) 16)
#guard texted (Js.numOf .negInf) 2 == some (wanted (Js.numOf .negInf) 2)
#guard texted (Js.numOf (.int 255)) 16 == some (wanted (Js.numOf (.int 255)) 16)
#guard texted (Js.numOf (.int 8)) 2 == some (wanted (Js.numOf (.int 8)) 2)
#guard texted (Js.numOf (.int (-1))) 16 == some (wanted (Js.numOf (.int (-1))) 16)
#guard texted (Js.numOf (.ofRat (1 / 2))) 2 == some (wanted (Js.numOf (.ofRat (1 / 2))) 2)

-- A wrong statement: 255 with the radix 16 is "ff", and 8 with the radix 2 is "1000".
#guard texted (Js.numOf (.int 255)) 16 != some (.str (Js.strLit u%"255"))
#guard texted (Js.numOf (.int 8)) 2 != some (.str (Js.strLit u%"8"))

end Example.Radix
