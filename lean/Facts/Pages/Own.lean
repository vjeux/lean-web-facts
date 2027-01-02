import Ecma.Meta.Decide
import Facts.Entries
import Facts.Making
import Facts.Pages.AnswerMatch
import Facts.PlainObjects

/-!
# Built-ins on a page

Each page that `Facts.Pages` has is a program of its own, which changes some algorithms of the standard. Here the kernel looks at the page with an answer, and finds in it the algorithms that the theorems about
`hasOwnProperty` (`Facts.Own`), about a property that is read or written (`Facts.Setting`, `Facts.Looking`, `Facts.Referring`), about a new object (`Facts.Making`) and about a Map (`Facts.Entries`) ask for.
-/

namespace Facts.Own

open Ecma EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties

/-- All the algorithms that are asked for as ES2026 has them. -/
def wanting : List AlgId := Setting.writing ++ asking ++ Entries.mapping ++ Looking.looking ++ Referring.referring ++ Making.making

/-- The lines of GetValue and of PutValue that `o[k]` comes by. -/
abbrev Parts := Option (AlgId × Nat × List Notation.ParamMode × List Machine.Line × Option Machine.Instr × List Machine.Line)

/-- What is asked of a program. A page has three lines more in GetValue and PutValue, before a ReferenceError. -/
def partsOf (P : Machine.Program) : List (Option Machine.Def) × Option (List (Name × AlgId)) × Bool × Parts × Parts :=
  (wanting.map P.def?, P.objects.find? n%"ordinary object", isGuarded P.plain, Referring.movedOf P n%"GetValue" 8, Referring.movedOf P n%"PutValue" 13)

/-- The same lines of ES2026, with a longer way past what is there on a page. -/
noncomputable def longer (a : AlgId) (x m skip : Nat) : Parts :=
  (Referring.movedOf Es2026 a m).map fun (id, size, params, first, _, rest) => (id, size, params, first, some (.branch (.is (.var x) (.lit (.bool true))) skip), rest)

/-- What a page has to have. -/
noncomputable def wanted := (wanting.map Es2026.def?, Es2026.objects.find? n%"ordinary object", true, longer n%"GetValue" 3 5 4, longer n%"PutValue" 6 10 9)

/-- A program with which the theorems can be used. -/
structure IsUsual (P : Machine.Program) : Prop where
  writing : Setting.HasWriting P
  asking : ∀ a ∈ asking, P.def? a = (Es2026.def? a).map Machine.Def.plain
  mapping : Entries.HasMapping P
  referring : Referring.HasReferring P
  making : Making.HasMaking P

/-- The way past what is there on a page is the only difference. -/
theorem moved_longer {P : Machine.Program} {a : AlgId} {x m n skip : Nat} (h : Referring.movedOf P a n = longer a x m skip) (there : ((Referring.movedOf Es2026 a m).map (·.1)) = some a) (hn : 3 + 1 + skip = n) :
    Referring.Moved P.plain a x m n := by
  unfold longer at h
  cases hm : Referring.movedOf Es2026 a m with
  | none => rw [hm] at there; cases there
  | some r =>
    obtain ⟨id, size, params, first, b, rest⟩ := r
    rw [hm] at h there
    obtain rfl : id = a := Option.some.inj there
    exact Referring.moved_of h (by rw [hm]; rfl) hn

theorem parts_say {P : Machine.Program} (h : partsOf P = wanted) : IsUsual P.plain ∧ isGuarded P.plain = true := by
  have steps := List.map_inj_left.1 (show wanting.map P.def? = wanting.map Es2026.def? from congrArg Prod.fst h)
  have plain {a : AlgId} (ha : a ∈ wanting) : P.plain.def? a = (Es2026.def? a).map Machine.Def.plain := by rw [def?_plain, steps a ha]
  have writing : Setting.HasWriting P.plain := ⟨fun a ha => plain (by simp only [wanting, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl ha))))), congrArg (·.2.1) h⟩
  have steps (a : AlgId) (ha : a ∈ asking ++ Entries.mapping ++ Looking.looking ++ Referring.referring ++ Making.making) : P.plain.def? a = (Es2026.def? a).map Machine.Def.plain := plain (by
    simp only [wanting, List.mem_append] at ha ⊢
    rcases ha with (((ha | ha) | ha) | ha) | ha
    · exact .inl (.inl (.inl (.inl (.inr ha))))
    · exact .inl (.inl (.inl (.inr ha)))
    · exact .inl (.inl (.inr ha))
    · exact .inl (.inr ha)
    · exact .inr ha)
  exact ⟨⟨writing, fun a ha => steps a (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl ha)))), fun a ha => steps a (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inr ha)))),
    ⟨⟨fun a ha => steps a (by simp only [List.mem_append]; exact .inl (.inl (.inr ha))), writing⟩, fun a ha => steps a (by simp only [List.mem_append]; exact .inl (.inr ha)),
      ⟨8, moved_longer (congrArg (·.2.2.2.1) h) (by decide +kernel) rfl⟩, ⟨13, moved_longer (congrArg (·.2.2.2.2) h) (by decide +kernel) rfl⟩⟩, ⟨fun a ha => steps a (by simp only [List.mem_append]; exact .inr ha), writing⟩⟩, congrArg (·.2.2.1) h⟩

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

/-- spec 025 FR5: the same for an object by its cell, with any names and values: whether the name is among them. -/
theorem answers_hasOwn (p : EcmaEngine.Profile) {answers : Answers} {H : HostOps (withAnswers p answers)} {cx : List Ref} {ag : Ref} {σ : (withAnswers p answers).Store} {o proto : Ref}
    {ps : List (Text × Json.Lang)} (h : PlainObjects.IsPlainAt σ o proto ps) {s : Text} {new : Value (withAnswers p answers)} :
    EndsIn (Answers.program p).plain H cx ag σ n%"%Object.prototype.hasOwnProperty%" [.obj o, new, .str s] fun v τ => v = .normal (.bool (PlainObjects.valueIn s ps).isSome) ∧ Adds σ τ :=
  let ⟨usual, guarded⟩ := answers_usual p
  PlainObjects.hasOwn h (asks_guarded usual.writing.owning usual.asking guarded h.there (h.common (by
    rw [show (Answers.program p).plain.objects.find? n%"ordinary object" = _ from usual.writing.objects]; decide +kernel)))

end Facts.Own
