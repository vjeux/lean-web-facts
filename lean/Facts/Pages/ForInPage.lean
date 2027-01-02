import Facts.Pages.ForIn
import Facts.Pages.Own

/-!
# `for (k in o)` on the page with an answer

The kernel looks at the program of the page, and finds in it the algorithms that `Facts.ForIn` speaks of, each as it is there. So what is proved of a loop over an object with any names holds on this page, in every
engine (spec 025 FR5).
-/

namespace Facts.ForIn

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect Facts.Json Facts.Making Facts.Walking Facts.PlainObjects

/-- What is asked of a program: the algorithms of the iterator, the slots that it has, and that a Proxy has an internal method of its own. -/
def partsOf (P : Machine.Program) := (walking.map P.def?, P.slots.find? n%"For-In Iterator", (P.objects.find? n%"Proxy exotic object").bind (find? n%"GetPrototypeOf"))

noncomputable def wanted := (walking.map Walking.Steps.def?, some [n%"Object", n%"ObjectWasVisited", n%"VisitedKeys", n%"RemainingKeys"], some n%"Proxy exotic object.[[GetPrototypeOf]]")

/-- The parts of a page's program, if it can be linked, whatever parses its scripts. -/
def linkedParts (es host : Notation.Program) (parser : ParserOps) := (Run.Test262.withHost (Page.asFarAsKnown (es.leave Page.ofTheVisitor)) parser host).toOption.map partsOf

theorem linked (parser : ParserOps) : linkedParts Ecma.Gen.Es2026.AnnexB.program Answers.host parser = some wanted := by kernel_computes

theorem linked_with_zones (parser : ParserOps) : linkedParts (Intl.Zones.withZones Ecma.Gen.Es2026.AnnexB.program) Answers.host parser = some wanted := by kernel_computes

/-- spec 025 FR5: in every engine the page with an answer has the algorithms of a `for-in` loop that the theorems speak of. -/
theorem answers_walks (p : EcmaEngine.Profile) : HasWalking (Answers.program p).plain := by
  have parts : linkedParts (Run.Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program) Answers.host EcmaParse.Es2026.AnnexB.edition.ops = some wanted := by
    cases p.timeZones with
    | utc => exact linked _
    | _ => exact linked_with_zones _
  have usual := (Own.answers_usual p).1
  revert usual
  unfold linkedParts at parts
  unfold Answers.program
  dsimp only
  split
  · next P hp =>
    rw [hp] at parts
    intro usual
    have h : partsOf P = wanted := Option.some.inj parts
    have steps := List.map_inj_left.1 (show walking.map P.def? = walking.map Walking.Steps.def? from congrArg Prod.fst h)
    exact ⟨fun a ha => by rw [def?_plain, steps a ha], usual.making, congrArg (·.2.1) h, congrArg (·.2.2) h⟩
  · next hp => rw [hp] at parts; cases parts

variable (p : EcmaEngine.Profile) {answers : Answers} {H : HostOps (withAnswers p answers)} {cx : List Ref} {ag : Ref} {σ : (withAnswers p answers).Store}

/-- spec 025 FR5: **on the page with an answer, `for (k in o)` gets an iterator that gives the names of `o`,** those that are array indices first, by size, and then the others in the order in which they were made. -/
theorem answers_enumerates {o : Ref} {above : List Ref} {ps : List (Text × Lang)} {proto : Value (withAnswers p answers)} (h : Loops σ o above ps)
    (intrinsic : IsIntrinsic (M := withAnswers p answers) σ cx n%"ForInIteratorPrototype" proto) :
    EndsIn (Answers.program p).plain H cx ag σ n%"EnumerateObjectProperties" [.obj o] fun v τ => ∃ w : Walk (withAnswers p answers), v = .obj w.it ∧
      Begins (M := withAnswers p answers) σ τ w o above proto ((inOrder (namesOf ps)).map .str) :=
  enumerates (answers_walks p) h intrinsic

/-- spec 025 FR5: **and there each call of its `next` gives the next name, or says that it's at the end.** -/
theorem answers_nexts {w : Walk (withAnswers p answers)} {ss : List Text} {object : Ref} {target : Value (withAnswers p answers)} (h : Gives σ w ss) (returns : Returns (M := withAnswers p answers) σ cx w.own (.obj object)) :
    EndsIn (Answers.program p).plain H cx ag σ n%"%ForInIteratorPrototype.next%" [.obj w.it, target] fun v τ => Touches (M := withAnswers p answers) w.own σ τ ∧
      ∃ r : Ref, v = .normal (.obj r) ∧ (withAnswers p answers).contents σ r = .none sorts ∧ match ss with
        | [] => IsPlainAt τ r object [(valueText, ⟨.undefined, rfl⟩), (doneText, ⟨.bool true, rfl⟩)]
        | s :: rest => IsPlainAt τ r object [(valueText, ⟨.str s, rfl⟩), (doneText, ⟨.bool false, rfl⟩)] ∧ Gives τ w rest :=
  nexts (answers_walks p) h returns

end Facts.ForIn
