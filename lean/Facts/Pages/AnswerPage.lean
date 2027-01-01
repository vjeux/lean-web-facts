import Facts.Matching
import Facts.Pages.ClickSteps

/-!
# A page that gets an answer

The page that prints, with one function more: `answer()` returns the text that a server sends. Nobody knows that text, so it is a choice of the run, and what is said for
every list of choices is said for every answer (spec 027 FR5, FR6). It stands here until the page is lean-web's, with `fetch` (spec 027 FR1).

An answer is a sequence of bytes, and its text is what they are in UTF-8. A browser puts U+FFFD where bytes are none, and so each text that it can give a script is that
of bytes that are.
-/

namespace Facts.Answers

open Ecma Ecma.Machine Ecma.Notation

def v (x : Name) : Expr := .var x

/-- What the host is asked: for the next answer. -/
def awaitAnswer : Alg := Host.Test.atomic n%"Answers.AwaitAnswer" []

def answer : Alg := Host.Test.function n%"Answers.Answer" [] [
  .let_ 1 n%"text" (.call n%"Answers.AwaitAnswer" []),
  .return_ 2 (v n%"text")]

/-- `Answers.Main ( _sourceText_ )`: as `Page.Main`, and the global object has `answer`. -/
def mainAlg : Alg := Host.Test.operation n%"Answers.Main" [n%"sourceText"] ([
  .let_ 1 n%"context" (.mustBeNormal (.call n%"TestHost.NewRealm" [])),
  .let_ 2 n%"realm" (.field (v n%"context") n%"Realm"),
  .let_ 3 n%"global" (.field (v n%"realm") n%"GlobalObject"),
  .act 4 .pushContext [v n%"context"],
  .perform 5 (.mustBeNormal (.internalMethod (v n%"global") n%"Delete" [.lit (.string u%"$262")])),
  Click.defineOn 6 n%"global" u%"answer" (Click.function answer u%"answer"),
  .act 7 .removeContext [v n%"context"]] ++
  BuiltIns.setMethods 8 (v n%"global") Page.globalMethods ++ [
  .perform 9 (.call n%"BuiltIns.Guard" [v n%"realm"]),
  Page.startsTheList 10,
  .let_ 11 n%"result" (.call n%"TestHost.RunScript" [v n%"context", v n%"sourceText", .lit .undefined]),
  .if_ 12 (.isA (v n%"result") (.kind .list)) [Page.stop 0x0C01] [
    .if_ 0x0C02 (.isA (v n%"result") (.completion .abrupt .any)) [
      Page.reports 0x0C0201 (.field (v n%"result") n%"Value")] []],
  .perform 13 (.call n%"TestHost.RunTasks" []),
  Page.notifies 14,
  .return_ 15 (.lit (.enum n%"unused"))])

def host : Notation.Program :=
  { Page.host with algs := .ofEntries (Page.host.algs.toList ++ [mainAlg, answer, awaitAnswer].map fun a => (a.id, a)) }

def program (p : EcmaEngine.Profile) : Machine.Program :=
  let es := Page.asFarAsKnown ((Run.Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program).leave Page.ofTheVisitor)
  match Run.Test262.withHost es EcmaParse.Es2026.AnnexB.edition.ops host with
  | .ok P => P
  | .error _ => { parser := EcmaParse.Es2026.AnnexB.edition.ops }

/-- An answer is no longer than that. An engine's longest String has some hundred million characters, and where a page puts a few more to such a text it gets a
RangeError. So whoever says something of every answer has to say of which length. -/
def mostText : Nat := 16777216

/-- How many code units an answer has at most in an engine. `JSON.parse` puts three more around it. -/
def mostUnits (M : Model) : Nat := min mostText (M.limits.stringLength - 3)

/-- The text of an answer, in code units, if a choice is one. -/
def textOf? (M : Model) : Host.Choice → Option (List Nat)
  | .response _ (.response r) => match String.fromUTF8? r.body with
    | some t => match Nat.ble (Source.ofString t).length (mostUnits M) with
      | true => some (Source.ofString t)
      | false => none
    | none => none
  | _ => none

/-- The choice that gives a text. -/
def sends (text : String) : Host.Choice := .response 0 (.response { status := 200, body := text.toUTF8 })

/-- The page's host: lean-web's test host, and the answers. -/
@[reducible] def hostOps (M : Model) : HostOps M where
  State := Host.Test.State M
  Choice := Host.Choice
  op alg args step σ s := match Nat.beq alg n%"Answers.AwaitAnswer" with
    | true => .choose fun ch => (textOf? M ch).map fun t => (.str (M.strOfUnits t), σ, s)
    | false => (Host.Test.environment M).toOps.op alg args step σ s

def start (p : EcmaEngine.Profile) (P : Machine.Program) (src : Source) : Config (Page.M p) (hostOps (Page.M p)) :=
  match Machine.start P (hostOps (Page.M p)) n%"Answers.Main" [.text ((Page.M p).strOfUnits src)] {} with
  | .ok c => c
  | .error _ => ⟨[], [], 0, (Page.M p).empty, {}, 0⟩

/-- The page as a script run. It takes every step of the text (`Program.plain`). -/
def page (p : EcmaEngine.Profile) (P : Machine.Program := (program p).plain) : ScriptRun (Page.M p) where
  P := P
  H := hostOps (Page.M p)
  start := start p P
  observe c := Host.Observation.ofLedger c.host.ledger "" .completed

/-! ## The steps of the standard -/

open EcmaEngine EcmaEngine.KernelTest

def linkedParts (es : Notation.Program) (parser : ParserOps) :=
  (Run.Test262.withHost (Page.asFarAsKnown (es.leave Page.ofTheVisitor)) parser host).toOption.map fun P =>
    (Click.partsOf P, (P.def? n%"Answers.Main").isSome, Matching.matching.map P.def?)

/-- What the program has of the standard, as the standard has it. -/
noncomputable def wanted := (Click.partsOf Es2026, true, Matching.matching.map Matching.Steps.def?)

theorem linked (parser : ParserOps) : linkedParts Ecma.Gen.Es2026.AnnexB.program parser = some wanted := by kernel_computes

theorem linked_with_zones (parser : ParserOps) : linkedParts (Intl.Zones.withZones Ecma.Gen.Es2026.AnnexB.program) parser = some wanted := by kernel_computes

theorem parts (p : EcmaEngine.Profile) :
    linkedParts (Run.Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program) EcmaParse.Es2026.AnnexB.edition.ops = some wanted := by
  cases p.timeZones with
  | utc => exact linked _
  | _ => exact linked_with_zones _

/-- spec 025 FR5: in every engine the page has the steps of ES2026 that the summaries speak of. -/
theorem has_steps (p : EcmaEngine.Profile) : HasSteps (program p).plain := by
  have parts := parts p
  unfold linkedParts at parts
  unfold program
  dsimp only
  split
  · next P hp => rw [hp] at parts; exact Click.has_steps_of (congrArg Prod.fst (Option.some.inj parts))
  · next hp => rw [hp] at parts; cases parts

/-- spec 028 FR3: and those that look for a character of a set. -/
theorem has_matching (p : EcmaEngine.Profile) : Matching.HasMatching (program p).plain := by
  have parts := parts p
  unfold linkedParts at parts
  unfold program
  dsimp only
  split
  · next P hp =>
    rw [hp] at parts
    intro a ha
    rw [ShortcutCorrect.def?_plain, List.map_inj_left.1 (congrArg (·.2.2) (Option.some.inj parts)) a ha]
  · next hp => rw [hp] at parts; cases parts

end Facts.Answers
