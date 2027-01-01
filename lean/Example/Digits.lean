import EcmaEngine.KernelProgram
import Facts.Text

/-!
What Number::toString returns of a whole Number below 2^53, on lean-web's machine: the String of its decimal digits. A statement that 10 is written *"1"*, or that 0 is written
with no digits, could not be proved (spec 025 FR5).
-/

namespace Example.Digits

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := model .v8

/-- What Number::toString returns of a Number, with the radix 10. -/
def texted (x : Js.Number) : Option (Value Js) :=
  match activate (M := Js) es2026 n%"Number::toString" [.num x, Prim.nat 10] Js.empty with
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
def wanted (n : Nat) : Value Js := .str (Js.strOfUnits (Prim.digitUnits 10 n))

#guard texted (Js.numOf (.int 0)) == some (wanted 0)
#guard texted (Js.numOf (.int 1)) == some (wanted 1)
#guard texted (Js.numOf (.int 10)) == some (wanted 10)
#guard texted (Js.numOf (.int 9007199254740991)) == some (wanted 9007199254740991)
#guard numberUnits (M := Js) (Js.numOf (.int 10)) == Prim.digitUnits 10 10

-- A wrong statement: 10 is written "1", and 0 is written with no digits.
#guard texted (Js.numOf (.int 10)) != some (.str (Js.strLit u%"1"))
#guard texted (Js.numOf (.int 0)) != some (.str (Js.strOfUnits []))

end Example.Digits
