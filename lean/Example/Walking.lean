import Ecma.Meta.Decide
import Facts.Walking

/-!
# A long run, in parts that the kernel looks at one by one

A realm of ES2026 is made in the engine of V8, and a script begins to be read. The kernel looks at the first 1,000 steps of that in two parts (`run_part`). Who says where a part ends isn't trusted: one
step less is another place.
-/

namespace Example.Walking

open Ecma Ecma.Machine EcmaEngine Facts Facts.Pieces.Loaded

def script : String := "function add(a, b) { return a + b; }"

literal_program Steps := lower Ecma.Gen.Es2026.program parser for used script "add" []

/-- What a run has used and made so far, as far as this example looks at it: how many steps it has taken, and how many cells there are. -/
def sizes (c : Config Js host) : Nat × Nat := (c.steps, c.store.size)

/-- A run of so many steps, when it isn't over then. -/
noncomputable def part (n : Nat) (c : Config Js host) : Option (Config Js host) := match runWalking n Steps host c [] with
  | .outOfSteps c _ => some c
  | _ => none

/-- Where a part ends, the run goes on. -/
theorem part_goes {n m : Nat} {c d : Config Js host} (h : part n c = some d) : run (n + m) Steps host c [] = run m Steps host d [] := by
  unfold part at h
  split at h
  · next hr =>
    cases h
    obtain rfl := run_none ((run_walks n c []).trans hr)
    exact run_part hr
  · cases h

/-- Where the script begins to be read, in a new realm. -/
noncomputable def begins : Option (Config Js host) := match realm Steps with
  | some c => match activate Steps n%"ParseScript" [.text (str script), realmOf c, .undefined] c.store with
    | .ok (f, σ) => some { c with frames := [f], store := σ }
    | .error _ => none
  | none => none

set_option maxRecDepth 1000000

theorem begins_at : begins.map sizes = some (2498, 1253) := by kernel_computes
/-- The first 500 steps of reading are one part. -/
theorem first_part : ((begins.bind (part 500)).map sizes) = some (2998, 1262) := by kernel_computes
/-- And the next 500 another one. -/
theorem second_part : (((begins.bind (part 500)).bind (part 500)).map sizes) = some (3498, 1266) := by kernel_computes

/-- A part with one step less doesn't end there. -/
theorem other_part : ((begins.bind (part 499)).map sizes) ≠ some (2998, 1262) := by
  have h : ((begins.bind (part 499)).map sizes) = some (2997, 1262) := by kernel_computes
  rw [h]; decide

/-- So the run has come as far as 1,000 steps in one. -/
theorem both {c d e : Config Js host} {m : Nat} (h : part 500 c = some d) (h' : part 500 d = some e) : run (1000 + m) Steps host c [] = run m Steps host e [] := by
  rw [show 1000 + m = 500 + (500 + m) by omega, part_goes h, part_goes h']

end Example.Walking
