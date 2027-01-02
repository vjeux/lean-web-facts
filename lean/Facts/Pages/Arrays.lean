import Facts.ArrayCells
import Facts.Pages.Own

/-!
# An Array on a page

The kernel looks at the page with an answer, and finds in it the algorithms that the theorems about Arrays of any length ask for (`Facts.ArrayReading`, `Facts.ArrayWriting`), as
`Facts.Pages.Own` does for objects with any properties. Its parser is the one of which `Facts.IndexText` speaks.
-/

namespace Facts.Elements

open Ecma EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect

/-- The page's own algorithms of Arrays. -/
def linkedArrays (es host : Notation.Program) (parser : ParserOps) :=
  (Run.Test262.withHost (Page.asFarAsKnown (es.leave Page.ofTheVisitor)) parser host).toOption.map fun P => arraying.map P.def?

theorem linked (parser : ParserOps) : linkedArrays Ecma.Gen.Es2026.AnnexB.program Answers.host parser = some (arraying.map Es2026.def?) := by kernel_computes

theorem linked_with_zones (parser : ParserOps) : linkedArrays (Intl.Zones.withZones Ecma.Gen.Es2026.AnnexB.program) Answers.host parser = some (arraying.map Es2026.def?) := by kernel_computes

/-- The parser of a program that is linked is the one that it was given. -/
theorem parser_of {es host : Notation.Program} {parser : ParserOps} {P : Machine.Program} (h : Run.Test262.withHost es parser host = .ok P) : P.parser = parser := by
  unfold Run.Test262.withHost at h
  split at h
  · cases h; rfl
  · cases h
  · cases h

/-- spec 031 FR10: in every engine the page with an answer has the algorithms of Arrays as ES2026 has them. -/
theorem answers_arrays (p : EcmaEngine.Profile) : HasArrays (Answers.program p).plain := by
  have steps : ∀ a ∈ arraying, (Answers.program p).plain.def? a = (Es2026.def? a).map Machine.Def.plain := by
    have parts : linkedArrays (Run.Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program) Answers.host EcmaParse.Es2026.AnnexB.edition.ops = some (arraying.map Es2026.def?) := by
      cases p.timeZones with
      | utc => exact linked _
      | _ => exact linked_with_zones _
    unfold linkedArrays at parts
    unfold Answers.program
    dsimp only
    split
    · next P hp =>
      rw [hp] at parts
      have same := List.map_inj_left.1 (show arraying.map P.def? = arraying.map Es2026.def? from Option.some.inj parts)
      exact fun a ha => by rw [def?_plain, same a ha]
    · next hp => rw [hp] at parts; cases parts
  refine ⟨steps, (Own.answers_usual p).1.writing, (Answers.has_steps p).numbers.keys, ?_⟩
  show (Answers.program p).parser = _
  unfold Answers.program
  dsimp only
  split
  · next hp => exact parser_of hp
  · rfl

end Facts.Elements
