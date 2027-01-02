import Ecma.Meta.Decide
import Facts.Entries
import Facts.Pages.AnswerMatch
import Facts.Setting

/-!
# Built-ins on a page

Each page that `Facts.Pages` has is a program of its own, which changes some algorithms of the standard. Here the kernel looks at the page with an answer, and finds in it the algorithms that the theorems about
`hasOwnProperty` (`Facts.Own`), about a write of a property (`Facts.Setting`) and about a Map (`Facts.Entries`) ask for.
-/

namespace Facts.Own

open Ecma EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties

/-- All the algorithms that are asked for as ES2026 has them. -/
def wanting : List AlgId := Setting.writing ++ asking ++ Entries.mapping

/-- What is asked of a program. -/
def partsOf (P : Machine.Program) : List (Option Machine.Def) × Option (List (Name × AlgId)) × Bool := (wanting.map P.def?, P.objects.find? n%"ordinary object", isGuarded P.plain)

/-- What a page has to have. -/
noncomputable def wanted := (wanting.map Es2026.def?, Es2026.objects.find? n%"ordinary object", true)

/-- A program with which the theorems can be used. -/
structure IsUsual (P : Machine.Program) : Prop where
  writing : Setting.HasWriting P
  asking : ∀ a ∈ asking, P.def? a = (Es2026.def? a).map Machine.Def.plain
  mapping : Entries.HasMapping P

theorem parts_say {P : Machine.Program} (h : partsOf P = wanted) : IsUsual P.plain ∧ isGuarded P.plain = true := by
  have steps := List.map_inj_left.1 (show wanting.map P.def? = wanting.map Es2026.def? from congrArg Prod.fst h)
  have plain {a : AlgId} (ha : a ∈ wanting) : P.plain.def? a = (Es2026.def? a).map Machine.Def.plain := by rw [def?_plain, steps a ha]
  exact ⟨⟨⟨fun a ha => plain (List.mem_append_left _ (List.mem_append_left _ ha)), congrArg (·.2.1) h⟩, fun a ha => plain (List.mem_append_left _ (List.mem_append_right _ ha)),
    fun a ha => plain (List.mem_append_right _ ha)⟩, congrArg (·.2.2) h⟩

/-- The parts of a page's program, if it can be linked, whatever parses its scripts. -/
def linkedParts (es host : Notation.Program) (parser : ParserOps) := (Run.Test262.withHost (Page.asFarAsKnown (es.leave Page.ofTheVisitor)) parser host).toOption.map partsOf

theorem linked (parser : ParserOps) : linkedParts Ecma.Gen.Es2026.AnnexB.program Answers.host parser = some wanted := by kernel_computes

theorem linked_with_zones (parser : ParserOps) : linkedParts (Intl.Zones.withZones Ecma.Gen.Es2026.AnnexB.program) Answers.host parser = some wanted := by kernel_computes

/-- spec 025 FR5: in every engine the page with an answer has the algorithms that the theorems ask for, and asks an object for its own property as `asks_guarded` needs it. -/
theorem answers_usual (p : EcmaEngine.Profile) : IsUsual (Answers.program p).plain ∧ isGuarded (Answers.program p).plain = true := by
  have parts : linkedParts (Run.Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program) Answers.host EcmaParse.Es2026.AnnexB.edition.ops = some wanted := by
    cases p.timeZones with
    | utc => exact linked _
    | _ => exact linked_with_zones _
  unfold linkedParts at parts
  unfold Answers.program
  dsimp only
  split
  · next P hp => rw [hp] at parts; exact parts_say (Option.some.inj parts)
  · next hp => rw [hp] at parts; cases parts

/-- spec 025 FR5: on the page with an answer, `hasOwnProperty.call(o, k)` returns whether `o` has a property with the key `k`, for every String and Symbol `k`, when `o` is no function and no error (`IsCommon`). -/
theorem answers_own (p : EcmaEngine.Profile) {M : Model} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ : M.Store} {o : Ref} {k : Key M.toSorts} {new : Value M} (there : There σ o)
    (common : IsCommon (Answers.program p).plain σ o) :
    EndsIn (Answers.program p).plain H cx ag σ n%"%Object.prototype.hasOwnProperty%" [.obj o, new, k.val] fun v σ' => v = .normal (.bool (M.prop σ o k).isSome) ∧ Adds σ σ' :=
  let ⟨usual, guarded⟩ := answers_usual p
  hasOwnProperty (asks_guarded usual.writing.owning usual.asking guarded there common)

end Facts.Own
