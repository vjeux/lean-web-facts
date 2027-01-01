import Facts.Pages.ClickSteps
import Facts.Pages.Html

/-!
# A page from its HTML text has the steps of the standard

The same as `DomSteps.lean` says of the page with a DOM: the kernel looks at the program that this page runs, with the texts of the web in it, as it is linked and lowered (spec 025 FR5).
-/

namespace Facts.Html

open Ecma EcmaEngine EcmaEngine.KernelTest

/-- What `HasSteps` asks of the page's program, if it can be linked, whatever parses its scripts, and whether the two algorithms that a page starts with are there. -/
def linkedParts (es : Notation.Program) (parser : ParserOps) :=
  (linked es).map fun P => let P := lower P parser; (Click.partsOf P, (P.def? n%"Html.Open").isSome, (P.def? n%"Html.Visit").isSome)

-- The kernel goes deeper here than it does by itself: there are 4,000 algorithms to link.
set_option maxRecDepth 100000 in
theorem linked_utc (parser : ParserOps) : linkedParts Ecma.Gen.Es2026.AnnexB.program parser = some (Click.partsOf Es2026, true, true) := by kernel_computes

set_option maxRecDepth 100000 in
/-- The same where the engine has more time zones than UTC. -/
theorem linked_with_zones (parser : ParserOps) : linkedParts (Intl.Zones.withZones Ecma.Gen.Es2026.AnnexB.program) parser = some (Click.partsOf Es2026, true, true) := by
  kernel_computes

theorem parts (p : EcmaEngine.Profile) :
    linkedParts (Run.Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program) EcmaParse.Es2026.AnnexB.edition.ops = some (Click.partsOf Es2026, true, true) := by
  cases p.timeZones with
  | utc => exact linked_utc _
  | _ => exact linked_with_zones _

/-- spec 025 FR5: in every engine the page has the steps of ES2026 that the summaries speak of. -/
theorem has_steps (p : EcmaEngine.Profile) : HasSteps (program p) := by
  have parts := parts p
  unfold linkedParts at parts
  unfold program whole Dom.programOf
  split
  · next P hp => rw [hp] at parts; exact Click.has_steps_of (congrArg Prod.fst (Option.some.inj parts))
  · next hp => rw [hp] at parts; cases parts

/-- The texts can be linked, and the algorithms that a page starts with are there. Without them nothing would run, and every page would be refused. -/
theorem is_there (p : EcmaEngine.Profile) : ((program p).def? n%"Html.Open").isSome = true ∧ ((program p).def? n%"Html.Visit").isSome = true := by
  have parts := parts p
  unfold linkedParts at parts
  unfold program whole Dom.programOf
  split
  · next P hp =>
    rw [hp] at parts
    rw [ShortcutCorrect.def?_plain, ShortcutCorrect.def?_plain, Option.isSome_map, Option.isSome_map]
    exact ⟨congrArg (·.2.1) (Option.some.inj parts), congrArg (·.2.2) (Option.some.inj parts)⟩
  · next hp => rw [hp] at parts; cases parts

end Facts.Html
