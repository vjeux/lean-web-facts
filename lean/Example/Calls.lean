import EcmaEngine.KernelProgram
import Facts.Calls

/-!
A sort calls its comparison many times. Each call leaves garbage, and changes nothing of what was there. So it is run once, alone, and that says what every later call gives
(`Facts.Exact.later_call`, spec 025 FR5). Here two operations of ES2026 are run so: one that only looks at an object and makes a Record, and one that changes the object, which is refused.
-/

namespace Example.Calls

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine, whose implementation answers nothing of its own. -/
def answers : Answers := fun _ _ _ => none
abbrev Js : Model := withAnswers .v8 answers

/-- An object with one property. -/
def object : Ref × Js.Store :=
  let (o, σ) := Js.alloc Js.empty n%"Object" []
  (o, Js.setProp σ o (.str (Js.strLit u%"count")) (.data ⟨.bool true, rfl⟩ true true true))

/-- Whether a call ends that is run alone, and leaves what was there as it was. -/
def endsAlone (alg : AlgId) (args : List (Value Js)) : Bool :=
  match activate (M := Js) es2026 alg args object.2 with
  | .ok (frame, σ) => (Exact.endsQuietly (p := .v8) (answers := answers) .nothing [] es2026 100 [frame] [] 0 σ).isSome
  | .error _ => false

/-- The name of the property. -/
def count : Value Js := .str (Js.strLit u%"count")

#guard endsAlone n%"OrdinaryGetOwnProperty" [.obj object.1, count]
#guard endsAlone n%"SameValue" [.obj object.1, count]
#guard !endsAlone n%"OrdinaryDelete" [.obj object.1, count]

end Example.Calls
