import EcmaEngine.KernelProgram
import Facts.Finding

/-!
What StringIndexOf returns, on lean-web's machine: the place that `Facts.placeOf` says, for an empty search, a place in the middle, and a search that is not there. A statement that
`"abc".indexOf("b")` is *0* could not be proved (spec 025 FR5).
-/

namespace Example.Finding

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := model .v8

/-- What StringIndexOf returns of two Strings and a place. -/
def found (s t : Utf16) (i : Nat) : Option (Value Js) :=
  match activate (M := Js) es2026 n%"StringIndexOf" [.str (Js.strLit s), .str (Js.strLit t), Prim.nat i] Js.empty with
  | .ok (frame, σ) => go 80 ⟨[frame], [], 0, σ, (), 0⟩
  | .error _ => none
where
  go : Nat → Config Js host → Option (Value Js)
    | 0, _ => none
    | n + 1, c => match Machine.step es2026 host c with
      | .next c => go n c
      | .done v _ => some v
      | _ => none

/-- The value that the statement says. -/
def wanted (s t : Utf16) (i : Nat) : Value Js :=
  match placeOf (Js.strUnits (Js.strLit s)) (Js.strUnits (Js.strLit t)) i (Js.strLength (Js.strLit s) + 1 - i - Js.strLength (Js.strLit t)) with
  | some j => Prim.nat j
  | none => .enum n%"not-found"

#guard found u%"abc" u%"b" 0 == some (wanted u%"abc" u%"b" 0)
#guard found u%"abc" u%"" 0 == some (wanted u%"abc" u%"" 0)
#guard found u%"abc" u%"bc" 1 == some (wanted u%"abc" u%"bc" 1)
#guard found u%"abc" u%"d" 0 == some (wanted u%"abc" u%"d" 0)
#guard found u%"abc" u%"a" 2 == some (wanted u%"abc" u%"a" 2)
#guard found u%"" u%"" 0 == some (wanted u%"" u%"" 0)

-- A wrong statement: "b" is at 1 in "abc", and not at 0.
#guard found u%"abc" u%"b" 0 != some (Prim.nat 0)

end Example.Finding
