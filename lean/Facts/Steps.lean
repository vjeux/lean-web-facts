import EcmaEngine.NumberCorrect

/-!
# The steps that the summaries speak of

A summary says what the steps of an algorithm return, in any program that has these steps as ES2026 has them. lean-web says this of Numbers (`HasNumbers`), and here are the other
algorithms that are looked at (spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine.KernelTest
open EcmaEngine.ShortcutCorrect (fetch_same)
open EcmaEngine.ShortcutCorrect.Numbers (HasNumbers)

/-- The algorithms whose steps are looked at here, beside those of `HasNumbers`. -/
def alsoRead : List AlgId :=
  [n%"ToBoolean", n%"Number::unaryMinus", n%"Number::subtract", n%"Number::multiply", n%"Number::divide", n%"Number::remainder", n%"ToInt32", n%"ToUint32", n%"NumberBitwiseOp",
    n%"Number::bitwiseNOT", n%"Number::bitwiseAND", n%"Number::bitwiseXOR", n%"Number::bitwiseOR", n%"Number::leftShift", n%"Number::signedRightShift",
    n%"Number::unsignedRightShift", n%"ToIntegerOrInfinity", n%"%Math.ceil%", n%"%Math.floor%", n%"%Math.round%", n%"%Math.trunc%", n%"%Math.abs%", n%"%Math.sqrt%"]

/-- A program has the steps of ES2026 for all of them. -/
structure HasSteps (P : Machine.Program) : Prop where
  numbers : HasNumbers P
  others : ∀ a ∈ alsoRead, P.def? a = (Es2026.def? a).map Def.plain

theorem HasSteps.fetch {P : Machine.Program} (has : HasSteps P) {a : AlgId} (ha : a ∈ alsoRead) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc :=
  fetch_same (has.others a ha) pc

end Facts
