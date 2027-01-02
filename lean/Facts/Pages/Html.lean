import Facts.Pages.Dom

/-!
# A page from its HTML text

The page that a browser makes of a file. lean-web's parser reads the text and makes the tree, and it runs each script where the script stands (HTML §13.2, §4.12.1). Then the event loop goes
on (§8.1.7.3): `DOMContentLoaded`, `load`, timers, and a visitor who clicks any element that can be seen. All of that is what the texts say, as lean-web has transcribed them (spec 027 FR1).

What is ours is this list:

- the order of what happens: one choice says what comes next, a click or one of the things that lean-web offers (`Html.WhatHappens`);
- where a browser has something that is not here, the run stops (spec 010 FR9), as on the page with the DOM (`Facts.Dom`), and so it does where browsers do something else than the texts, or
  than each other (`Facts.Differences`);
- what HTML says of a click on a control that is disabled, and which elements do something by themselves when they are clicked: a run stops for those;
- the elements that bring something from elsewhere, and a style sheet: a run stops when one comes into the document (`Html.StopsFor`);
- the slot of a `PageTransitionEvent` for its one attribute;
- what the console shows of an error (spec 010 FR10), and what one sees of the document (`Dom.written`);
- while the page waits, its work is numbered anew, its clock goes by its timers, and timers that were cleared are gone (`Html.Settle`): neither a script nor the visitor can tell, and so a page
  can come back to where it was;
- the numbers of timers are at most 2147483647, and it isn't counted on how deep timers are nested when that doesn't matter any more (`Html.aNewTimerID`, `Html.atMostSix`);
- nobody is told the time: the steps that would say it to a script are left out, and those that only note it get 0 (`Dom.noTime`);
- nobody is told how the page was opened, whether in a frame or by another page, and what name its window had then (`Dom.unknowable`).

The text comes in one piece. A browser may get it in several, and then a timer of the first script can fire before the second script runs. That isn't here.
-/

namespace Facts.Html

open Ecma Ecma.Machine Ecma.Notation
open Host.Test (operation undef unused agentRecord)
open Dom (v str null yes no)

/-! ## The program -/

/-- The texts, where only the console has steps of this page. SVG's is one of them, since HTML asks whether an element is one of SVG's. What that declares isn't known here, so a run stops where
such an element is made. MIME Sniffing says whether the type of a `script` is that of JavaScript. -/
def texts : List Notation.Program := Dom.textsWithout [] (n%"ReportToADeveloperConsole" :: Dom.ofAClick) [n%"IsAnSVGElement", n%"IsAJavaScriptMIMETypeEssenceMatch"]

/-- The names that browsers have on the objects of each interface. An element of this page has the interface that HTML gives it, so nothing is added for elements (`Dom.tables`). -/
def tables : List (Name × List (Lit × Lit)) := Differences.names.map fun (i, names) => (Dom.tableFor i, BuiltIns.tableOf names)

def html : Expr := str u%"http://www.w3.org/1999/xhtml"

/-- An element of HTML with one of these local names. -/
def isNamed (e : Expr) (names : List Utf16) : Cond :=
  .and [.hasSlot e n%"Element", .is (.field e n%"namespace") html, .isOneOf (.field e n%"local name") (names.map str)]

def has (e : Expr) (name : Utf16) : Cond := .is (.call n%"HasContentAttribute" [e, str name]) yes

/-- The elements that do something by themselves when they are clicked, or that the visitor can change. A link without `href` is none of them, nor is a button without a form. Nobody types on
this page, so as long as a run stops for a click on a field, no page with one gets a yes. -/
def withBehavior : List Utf16 := [u%"input", u%"label", u%"summary", u%"details", u%"select", u%"option", u%"optgroup", u%"textarea", u%"iframe", u%"frame", u%"object", u%"embed", u%"video", u%"audio"]

/-- “activation behavior” of HTML's elements (§4.6.4, §4.10.6 and others), which lean-web has no steps for yet. -/
def behaviorOfHTML (name : Name) : Alg := operation name [n%"object"] [
  .if_ 1 (.not (.hasSlot (v n%"object") n%"Element")) [.return_ 0x0101 null] [],
  .if_ 2 (isNamed (v n%"object") withBehavior) [Page.stop 0x0201] [],
  .if_ 3 (.and [isNamed (v n%"object") [u%"a", u%"area"], has (v n%"object") u%"href"]) [Page.stop 0x0301] [],
  .if_ 4 (isNamed (v n%"object") [u%"button"]) [
    .if_ 0x0401 (.or [.not (.is (.field (v n%"object") n%"form owner") null), has (v n%"object") u%"popovertarget", has (v n%"object") u%"commandfor"]) [Page.stop 0x040101] []] [],
  -- An element of another standard, such as a link of SVG.
  .if_ 5 (.not (.is (.field (v n%"object") n%"namespace") html)) [Page.stop 0x0501] [],
  .return_ 6 null]

/-- `Html.StopsFor ( _element_ )`: an element of the document that brings something which this page doesn't have: a style sheet, which can show what is hidden here, another page, a policy that
keeps scripts from running, another page after some time, and a text that the visitor can change. It is asked when an element comes into the document and when one of its attributes changes. -/
def stopsFor : Alg :=
  let words (name : Utf16) : Expr := .call n%"SplitOnASCIIWhitespace" [.call n%"AsciiLowercase" [.call n%"AttributeValue" [v n%"element", str name]]]
  operation n%"Html.StopsFor" [n%"element"] [
    .if_ 1 (.or [.not (.hasSlot (v n%"element") n%"Element"), .not (.is (.call n%"IsConnected" [v n%"element"]) yes)]) [.return_ 0x0101 unused] [],
    .if_ 2 (isNamed (v n%"element") [u%"style", u%"iframe", u%"frame", u%"object", u%"embed"]) [Page.stop 0x0201] [],
    .if_ 3 (.and [isNamed (v n%"element") [u%"link"], has (v n%"element") u%"rel", .contains (words u%"rel") (str u%"stylesheet")]) [Page.stop 0x0301] [],
    .if_ 4 (.and [isNamed (v n%"element") [u%"meta"], has (v n%"element") u%"http-equiv",
        .not (.isOneOf (.call n%"AsciiLowercase" [.call n%"AttributeValue" [v n%"element", str u%"http-equiv"]]) ([u%"content-type", u%"content-language", u%"x-ua-compatible"].map str))]) [
      Page.stop 0x0401] [],
    .if_ 5 (.and [has (v n%"element") u%"contenteditable", .not (.is (.call n%"AsciiLowercase" [.call n%"AttributeValue" [v n%"element", str u%"contenteditable"]]) (str u%"false"))]) [
      Page.stop 0x0501] [],
    .return_ 6 unused]

/-- `ANewTimerID ( _global_ )`: “an implementation-defined integer that is greater than zero and does not already exist in _global_'s map of setTimeout and setInterval IDs” (§8.7). It is the
one behind the last one. `setTimeout` returns a `long`, and no such number is greater than 2147483647, so behind that one comes 1. A browser comes there after 2147483647 timers, and what it
does there isn't known here. -/
def aNewTimerID : Alg :=
  let last : Expr := .field (v n%"global") n%"last timer ID"
  { operation n%"ANewTimerID" [n%"global"] [
      .repeat_ 1 [
        .if_ 0x0101 (.is last (.lit (.math 2147483647 1))) [.set 0x010101 last (.lit (.math 0 1))] [],
        .set 0x0102 last (.prim .add [last, .lit (.math 1 1)]),
        .if_ 0x0103 (.is (.call n%"MapHas" [.field (v n%"global") n%"map of setTimeout and setInterval IDs", last]) no) [.return_ 0x010301 last] []],
      .return_ 2 unused] with quantities := true }

/-- The steps with which `WithATimerNestingLevel` begins. How deep timers are nested matters up to 5 alone: “If _nestingLevel_ is greater than 5, and _timeout_ is less than 4, then set
_timeout_ to 4” (§8.7). So nobody counts on behind 6. -/
def atMostSix : List Notation.Step := [.if_ 0 (.compare .gt (v n%"nestingLevel") (.lit (.math 6 1))) [.set 0x0100 (v n%"nestingLevel") (.lit (.math 6 1))] []]

/-- `Html.IsDisabled ( _element_ )`: “A form control that is disabled must prevent any `click` events that are queued on the user interaction task source from being dispatched on the
element” (§4.10.19.5). A `fieldset` can disable all controls in it but for those in its first `legend`, and there a run stops. -/
def isDisabled : Alg := operation n%"Html.IsDisabled" [n%"element"] [
  .if_ 1 (.not (isNamed (v n%"element") [u%"button", u%"input", u%"select", u%"textarea"])) [
    -- A browser doesn't say of each element in a disabled button whether the click is the button's.
    .let_ 0x0101 n%"around" (.field (v n%"element") n%"parent"),
    .while_ 0x0102 (.not (.is (v n%"around") null)) [
      .if_ 0x010201 (.and [isNamed (v n%"around") [u%"button"], has (v n%"around") u%"disabled"]) [Page.stop 0x01020101] [],
      .set 0x010202 (v n%"around") (.field (v n%"around") n%"parent")],
    .return_ 0x0103 no] [],
  .if_ 2 (has (v n%"element") u%"disabled") [.return_ 0x0201 yes] [],
  .let_ 3 n%"ancestor" (.field (v n%"element") n%"parent"),
  .while_ 4 (.not (.is (v n%"ancestor") null)) [
    .if_ 0x0401 (.and [isNamed (v n%"ancestor") [u%"fieldset"], has (v n%"ancestor") u%"disabled"]) [Page.stop 0x040101] [],
    .set 0x0402 (v n%"ancestor") (.field (v n%"ancestor") n%"parent")],
  .return_ 5 no]

/-- `Html.Click ( _target_ )`: a task of the user interaction task source, in which the element that the visitor clicked hears of it, and then the microtasks (§8.1.7.3). -/
def click : Alg := operation n%"Html.Click" [n%"target"] [
  .if_ 1 (.is (.call n%"Html.IsDisabled" [v n%"target"]) yes) [.return_ 0x0101 unused] [],
  .set 2 Run.Interfaces.runningTask Run.Interfaces.newTask,
  .perform 3 (.call n%"FireAnEvent" [str u%"click", v n%"target", .call n%"TheInterface" [str u%"PointerEvent"],
    .record n%"Record" [n%"bubbles", n%"cancelable", n%"composed"] [yes, yes, yes]]),
  .set 4 Run.Interfaces.runningTask null,
  .perform 5 (.call n%"PerformAMicrotaskCheckpoint" []),
  .return_ 6 unused]

/-- `Html.GoOnOnce ( )`: one thing happens, and everything that belongs to it. What `Html.WhatHappens` gives is the element that the visitor clicks, the steps that queue a task where something
comes from outside, such as a timer, ~empty~ where a task that waits goes next, and ~unused~ where only time has passed. -/
def goOnOnce : Alg := operation n%"Html.GoOnOnce" [n%"realm"] [
  .perform 1 (.call n%"Html.Settle" [v n%"realm"]),
  .let_ 2 n%"what" (.call n%"Html.WhatHappens" []),
  .if_ 3 (.is (v n%"what") unused) [.return_ 0x0301 unused] [],
  .if_ 4 (.isA (v n%"what") .object) [.perform 0x0401 (.call n%"Html.Click" [v n%"what"])] [
    .if_ 0x0402 (.is (v n%"what") (.lit (.enum n%"empty"))) [] [.perform 0x040201 (.apply (v n%"what") [])],
    .perform 0x0403 (.call n%"RunTheEventLoopOnce" [])],
  .return_ 5 unused]

/-- `Html.Settle ( )`: what the page keeps while it waits. A timer that was cleared is no value in the window's map of timers any more, and when its time comes its steps find nothing to do there
(§8.7). So the host lets go of it. Then it counts the work that waits anew, and the time (`settled`). -/
def settle : Alg := operation n%"Html.Settle" [n%"realm"] [
  .let_ 1 n%"global" (.field (v n%"realm") n%"GlobalObject"),
  .let_ 2 n%"live" (.call n%"MapValues" [.field (v n%"global") n%"map of setTimeout and setInterval IDs"]),
  .forEach 3 n%"key" (.call n%"MapKeys" [.field (v n%"global") n%"map of active timers"]) [
    .if_ 0x0301 (.not (.contains (v n%"live") (v n%"key"))) [
      .if_ 0x030101 (.is (.call n%"Html.LetGoOf" [v n%"key"]) yes) [
        .perform 0x03010101 (.call n%"MapRemove" [.field (v n%"global") n%"map of active timers", v n%"key"])] []] []],
  .perform 4 (.call n%"Html.CountAnew" []),
  .return_ 5 unused]

/-! ### The console -/

/-- What there was to tell of a promise when it was rejected, while the window hears of it. -/
def toBeTold : Expr := .field agentRecord n%"ToBeTold"

/-- The steps with which the host's hook for a promise that is rejected begins (§8.1.6.4): what a console could say of it now is noted with the promise. -/
def notesWhatToTell : List Notation.Step := [.if_ 0 (.is (v n%"operation") (str u%"reject")) [
  .set 0x0100 (.field (v n%"promise") n%"Told") (.call n%"Page.Tell" [.field (v n%"promise") n%"PromiseResult"])] []]

/-- And those of “fire an event” when the window hears of such a promise (§8.1.4.7). -/
def saysWhatToTell : List Notation.Step := [.if_ 0 (.is (v n%"e") (str u%"unhandledrejection")) [.set 0x0100 toBeTold (.field (.field (v n%"attributes") n%"promise") n%"Told")] []]

/-- `ReportToADeveloperConsole ( _kind_, _thrown_ )`: “the user agent may report …” (§8.1.4.6, §8.1.4.7). Browsers do, and the text says all that a console can show (`Page.Tell`). A browser
can take the text of a rejection when the promise is rejected or when it is told, so a run stops for an error that has changed meanwhile. -/
def report : Alg := operation n%"ReportToADeveloperConsole" [n%"kind", n%"thrown"] [
  .let_ 1 n%"told" (.call n%"Page.Tell" [v n%"thrown"]),
  .if_ 2 (.is (v n%"told") Page.unknown) [Page.stop 0x0201] [],
  .if_ 3 (.and [.is (v n%"kind") (.lit (.enum n%"rejection")), .not (.is (v n%"told") toBeTold)]) [Page.stop 0x0301] [],
  .perform 4 (.call n%"LogAnError" [v n%"kind", v n%"told", v n%"told"]),
  .return_ 5 unused]

/-- What an `error` event of the window says of the place of an error and of its words is the engine's (§8.1.4.6, “implementation-defined values”), so no script gets it here. An `onerror` gets
it in its arguments, and there a run stops. -/
def ofAnError : List Name := [n%"get ErrorEvent.message", n%"get ErrorEvent.filename", n%"get ErrorEvent.lineno", n%"get ErrorEvent.colno"]
def noOnerror : List Notation.Step := [.if_ 0 (.hasSlot (v n%"event") n%"ErrorEvent") [Page.stop 0x0100] []]

/-- What a canvas shows isn't in the text of the document, so nobody draws on one here. -/
def ofACanvas : List Name := [n%"HTMLCanvasElement.getContext", n%"HTMLCanvasElement.transferControlToOffscreen"]
/-- `Html.Open ( )`: the window and its empty document, before a browser reads the text. It returns the realm. -/
def openAlg : Alg := operation n%"Html.Open" [] <| (Dom.ofAnAgent.mapIdx fun i a => .perform (0x0100 + i) (.call a [agentRecord])) ++ [
  .let_ 2 n%"context" (.mustBeNormal (.call n%"Idl.NewRealm" [])),
  .let_ 3 n%"realm" (.field (v n%"context") n%"Realm"),
  .act 4 .pushContext [v n%"context"]] ++ Differences.becomesOne 0x0401 (.field (.field (v n%"realm") n%"GlobalObject") n%"associated Document") ++ [
  .perform 5 (.call n%"Dom.Guard" [v n%"realm"]),
  .set 6 toBeTold null,
  Dom.forgetsTheName 0x0601 (.field (v n%"realm") n%"GlobalObject"),
  .act 7 .removeContext [v n%"context"],
  .return_ 8 (v n%"realm")]

/-- `Html.Visit ( _realm_, _html_ )`: the parser reads the text, and the scripts in it run on the way. Then one thing happens after the other, for ever. The parser stays in the document, and
nothing reads its input any more, so that goes. -/
def visitAlg : Alg := operation n%"Html.Visit" [n%"realm", n%"html"] [
  .let_ 1 n%"document" (.field (.field (v n%"realm") n%"GlobalObject") n%"associated Document"),
  .set 2 (.field (v n%"document") n%"current document readiness") (str u%"loading"),
  .set 3 Run.Interfaces.runningTask Run.Interfaces.newTask,
  .perform 4 (.call n%"ParseHTMLFromAString" [v n%"document", v n%"html"]),
  .set 5 Run.Interfaces.runningTask null,
  .set 6 (.field (.field (v n%"document") n%"parser") n%"input stream") (.list []),
  .set 7 (v n%"html") unused,
  .perform 8 (.call n%"PerformAMicrotaskCheckpoint" []),
  .repeat_ 9 [.perform 0x0901 (.call n%"Html.GoOnOnce" [v n%"realm"])]]

/-- What is there of a realm from the start: the document of its window, which lean-web's shell makes, with its browsing context (§7.3.2.1). -/
def defineGlobalProperties : Alg := operation n%"HostDefineGlobalProperties" [n%"global"] [
  .perform 1 (.call n%"Idl.GiveADocument" [v n%"global"]),
  .return_ 2 unused]



/-! ### What the page knows -/

/-- The events that come to this page: a click anywhere, the events of a page that is loaded, what nobody caught, and what a signal hears of its controller. A script that listens to anything
else waits for what nobody tells it here. `pageshow` is one of these, since it comes again when the visitor goes back to the page. -/
def otherEvents : Cond :=
  let type := .field (v n%"listener") n%"type"
  .not (.or [.is type (str u%"click"), .and [.is type (str u%"abort"), .hasSlot (v n%"eventTarget") n%"AbortSignal"],
    .and [.isOneOf type ([u%"load", u%"error", u%"unhandledrejection", u%"rejectionhandled"].map str), .hasSlot (v n%"eventTarget") n%"Window"],
    .and [.isOneOf type [str u%"DOMContentLoaded", str u%"readystatechange"], .or [.hasSlot (v n%"eventTarget") n%"Document", .hasSlot (v n%"eventTarget") n%"Window"]]])

/-- The program of the texts, as far as this page knows what it says. A script with `src` needs a file that this page doesn't have. -/
def asFarAsKnown (P : Notation.Program) : Notation.Program :=
  let P := Differences.asFarAsKnown (Page.asFarAsKnown (P.leave (Dom.unknowable ++ Dom.notCompared ++ Differences.unsaid ++ ofAnError ++ ofACanvas)))
  let other (a : Alg) (algs : NameMap Alg) := algs.modify (fun b => { b with body := a.body, quantities := a.quantities }) a.id
  let first (steps : List Notation.Step) (id : Name) (algs : NameMap Alg) := algs.modify (Differences.before steps) id
  { P with algs := other Dom.noTime <| other Dom.createASimpleException <| other Dom.messageOfTheEngine <| other aNewTimerID <| first atMostSix n%"WithATimerNestingLevel" <| first [.if_ 0 otherEvents [Page.stop 0x0100] []] n%"AddAnEventListener" <|
      first Dom.asksForTheName n%"get Window.name" <| first notesWhatToTell n%"HostPromiseRejectionTracker" <| first saysWhatToTell n%"FireAnEvent" <| first noOnerror n%"TheEventHandlerProcessingAlgorithm" <|
      first [.if_ 0 (has (v n%"el") u%"src") [Page.stop 0x0100] []] n%"PrepareTheScriptElement" <|
      first [.perform 0 (.call n%"Html.StopsFor" [v n%"insertedNode"])] n%"insertion steps of html" <|
      first [.perform 0 (.call n%"Html.StopsFor" [v n%"element"])] n%"attribute change steps of html" P.algs }

/-- What this page takes from lean-web's shell beside what the one with the DOM takes: what an event loop, a timer and a parser ask of texts that lean-web doesn't have yet. -/
def ofTheShell : List Name := Dom.ofTheShell ++ [n%"RecordTaskStartTime", n%"RecordTaskEndTime", n%"RecordTimingInfoForTimerHandler", n%"ReportLongTasks", n%"StartAnIdlePeriod",
  n%"ActiveDocumentOfABrowsingContext", n%"EnsureCSPDoesNotBlockStringCompilation", n%"RecordClassicScriptCreationTime", n%"RecordClassicScriptExecutionStartTime",
  n%"RecordModuleScriptExecutionStartTime", n%"GetTrustedTypeCompliantString", n%"ShouldElementsInlineBehaviorBeBlocked", n%"IsBaseAllowedForDocument", n%"EnableTheClientMessageQueueOf",
  n%"InvokeWebDriverBiDiDOMContentLoaded", n%"InvokeWebDriverBiDiLoadComplete", n%"ReportAWarningToTheConsole",
  n%"MayReportAnErrorToTheDeveloperConsole", n%"UpdateThePseudoClassesOfLinks"]

def nothing (id : Name) (params : List Name) : Alg := operation id params [.return_ 1 unused]

/-- The page's own program. -/
def page : Notation.Program where
  algs :=
    let own := BuiltIns.algs ++ Page.algsOfDeclarations ++ Differences.algs ++ Dom.marks ++ [Page.tellAValue, Page.find, Page.tell, report,
      Dom.hasPropertyOfTheWindow, Dom.getOfTheWindow, Dom.mayBeAnElement, openAlg, visitAlg, goOnOnce, settle, click, isDisabled, stopsFor,
      Dom.guardAll, Dom.getOwnProperty, Dom.ownPropertyKeys, Dom.getOwnPropertyOfTheWindow, Dom.setOfTheWindow, Dom.setPrototypeOfTheWindow, Dom.definePropertyOfTheWindow,
      Dom.preventExtensionsOfTheWindow, Page.dontKnow,
      behaviorOfHTML n%"activation behavior of html", nothing n%"legacy-pre-activation behavior of html" [n%"object"], nothing n%"legacy-canceled-activation behavior of html" [n%"object"],
      Dom.makesAnEvent n%"new UIEvent", Dom.makesAnEvent n%"new MouseEvent", Dom.makesAnEvent n%"new PointerEvent",
      nothing n%"QueueTheNavigationTimingEntry" [n%"document"], nothing n%"PrintingSteps" [n%"document"],
      operation n%"Idl.TheGlobal" [] [.return_ 1 (str u%"Window")], Host.Test.atomic n%"KeepTheDocument" [n%"document"],
      Host.Test.atomic n%"Html.LetGoOf" [n%"timer"], Host.Test.atomic n%"Html.CountAnew" [], Host.Test.atomic n%"Html.WhatHappens" []]
    .ofEntries ((Run.Interfaces.shell.algs.toList.filter fun (id, _) => ofTheShell.contains id) ++ own.map fun a => (a.id, a))
  tables := .ofEntries ((Dom.tablesByMark, Names.ofInterfaces.map fun (i, _) => (.algorithm (Dom.tableFor i), .enum (Dom.tableFor i))) :: tables ++ Page.tables)
  fills := [Run.Interfaces.requiresGlobalObject, Run.Interfaces.requiresGlobalThis, Run.Interfaces.createGlobalObject, defineGlobalProperties]

/-- ES2026 with Annex B, as an engine has it, the texts of the web, and the page. -/
def linked (es : Notation.Program) : Option Notation.Program :=
  match Notation.Program.link (es :: page :: texts) with
  | .ok P => some (asFarAsKnown P)
  | .error _ => none

/-- The same in the engine of a profile. -/
def whole (p : EcmaEngine.Profile) : Option Notation.Program := linked (Run.Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program)

def program (p : EcmaEngine.Profile) : Machine.Program := Dom.programOf (whole p)

/-- What no text says yet of an object: the attribute of a `PageTransitionEvent`. -/
def slots : NameMap (List Member) := .ofEntries [(n%"PageTransitionEvent", [{ name := n%"persisted", default := some (.bool false) }])]

/-- What the steps of Web IDL ask of the host in such a program. -/
def sourceOf (P : Option Notation.Program) : Web.Bindings.Source := Dom.sourceOf P [slots]

/-! ## The host -/

section
variable {M : Model}

/-- How many tasks of a source there were when there were `n` pieces of work, of those that wait. -/
def before (source : Name) (n : Nat) (ts : List (Web.Task M)) : Nat := (ts.filter fun t => Nat.beq t.source source && Nat.blt t.made n).length

/-- The delay of a timer. -/
def delayOf : Web.Waiting → Nat
  | .timer _ _ milliseconds => milliseconds
  | _ => 0

/-- The longest delay of the timers that wait. -/
def longest (s : Web.State M) : Nat := s.parallel.foldl (fun most p => max most (delayOf p.waiting)) 0

/-- When a timer was set, when the clock is counted anew and says `now` in place of `clock`. One whose time has come can fire from now on, however long ago that was, so it is as if its time had
come just now. -/
def setAnew (now clock start milliseconds : Nat) : Nat := now - min (clock - start) (1000000 * milliseconds)

/-- Counting anew changes neither whether a timer's time has come nor how long that still takes. -/
theorem due_settled {now clock start milliseconds : Nat} (hs : start ≤ clock) (hn : 1000000 * milliseconds ≤ now) :
    Web.State.due (setAnew now clock start milliseconds) milliseconds - now = Web.State.due start milliseconds - clock ∧
      (Web.State.due (setAnew now clock start milliseconds) milliseconds ≤ now ↔ Web.State.due start milliseconds ≤ clock) := by
  unfold setAnew Web.State.due
  constructor <;> omega

/-- What a piece of work waits for, when its numbers and times are counted anew. A task that is queued after one that is gone waits for nothing any more. -/
def waitingAnew (now clock : Nat) (ps : List (Web.Parallel M)) : Web.Waiting → Web.Waiting
  | .task (some id) => .task ((ps.zipIdx.find? fun p => Nat.beq p.1.id id).map (·.2))
  | .timer ordering start milliseconds => .timer ordering (setAnew now clock start milliseconds) milliseconds
  | w => w

/-- The state of a page with its work and its time counted anew.

lean-web gives each piece of work the next number, for ever. It asks two things of them: whether two are the same, and whether a task was there before some work began that wants to queue one of the
same source (`Web.State.mayQueue`). So nobody can see these numbers, and here they say just that (`mayQueue_settled`).

The number of a task that waits at a port is asked for by nobody.

Of its clock it asks whether a timer's time has come, and how long that still takes, and here it says the same of both (`due_settled`). No script is told the time, but the visitor sees it pass:
a page that saves some time after the last click isn't one that saves as long after the first. -/
def settled (s : Web.State M) : Web.State M :=
  let now := 1000000 * longest s
  { s with
    tasks := s.tasks.map fun t => { t with made := before t.source t.made s.tasks }
    mail := s.mail.map fun l => { l with made := 0 }
    parallel := s.parallel.zipIdx.map fun (p, i) => { p with id := i, since := before p.source p.since s.tasks, waiting := waitingAnew now s.clock s.parallel p.waiting }
    clock := now
    made := s.parallel.length + s.tasks.length }

/-- More of a list are counted when each that was counted is, and one more. -/
theorem counts_more {α : Type} {p q : α → Bool} (h : ∀ a, p a = true → q a = true) {a : α} (hp : p a = false) (hq : q a = true) : ∀ {as : List α}, a ∈ as → (as.filter p).length < (as.filter q).length
  | b :: bs, ha => by
    have le : (bs.filter p).length ≤ (bs.filter q).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]; exact List.countP_mono_left fun u _ hu => h u hu
    rw [List.filter_cons, List.filter_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [hp, hq]; exact Nat.lt_succ_of_le le
    · have lt := counts_more h hp hq ha
      cases hb : p b with
      | true => rw [h b hb]; exact Nat.succ_lt_succ lt
      | false => cases q b <;> first | exact lt | exact Nat.lt_succ_of_lt lt

/-- Counting anew changes nothing in the question whether a task was there before some work began. -/
theorem mayQueue_settled (source : Name) (since : Nat) (ts : List (Web.Task M)) :
    Web.State.mayQueue source (before source since ts) (ts.map fun t => { t with made := before t.source t.made ts }) = Web.State.mayQueue source since ts := by
  have less (t : Web.Task M) (ht : t ∈ ts) (hs : Nat.beq t.source source = true) : Nat.blt (before t.source t.made ts) (before source since ts) = Nat.blt t.made since := by
    obtain rfl := Nat.eq_of_beq_eq_true hs
    unfold before
    rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]
    constructor
    · rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      intro h
      refine Nat.lt_of_not_le fun hle => Nat.not_lt.2 (List.countP_mono_left fun u _ hu => ?_) h
      rw [Bool.and_eq_true, Nat.blt_eq] at hu ⊢
      exact ⟨hu.1, Nat.lt_of_lt_of_le hu.2 hle⟩
    · intro h
      refine counts_more (fun u hu => ?_) (a := t) (Bool.eq_false_iff.2 fun hu => ?_) (by rw [Nat.beq_refl, show Nat.blt t.made since = true by rw [Nat.blt_eq]; exact h]; rfl) ht
      · rw [Bool.and_eq_true, Nat.blt_eq] at hu ⊢
        exact ⟨hu.1, Nat.lt_trans hu.2 h⟩
      · rw [Bool.and_eq_true, Nat.blt_eq] at hu
        exact Nat.lt_irrefl _ hu.2
  generalize hn : before source since ts = n at less
  generalize hf : (fun t : Web.Task M => { t with made := before t.source t.made ts }) = f
  have made (t : Web.Task M) : (f t).made = before t.source t.made ts ∧ (f t).source = t.source := by rw [← hf]; exact ⟨rfl, rfl⟩
  clear hn hf
  have all : ∀ us : List (Web.Task M), (∀ t ∈ us, t ∈ ts) → Web.State.mayQueue source n (us.map f) = Web.State.mayQueue source since us := by
    intro us
    induction us with
    | nil => exact fun _ => rfl
    | cons t us ih =>
      intro h
      rw [List.map_cons]
      unfold Web.State.mayQueue
      rw [(made t).1, (made t).2, ih fun u hu => h u (.tail _ hu)]
      cases hs : Nat.beq t.source source with
      | false => rfl
      | true => rw [less t (h t (.head _)) hs]
  exact all ts fun _ h => h

/-- Whether a value is the Record at an address. -/
def isRecord (key : Ref) : Value M → Bool
  | .record r => Nat.beq r key
  | _ => false

/-- Whether the steps that wait are those of a timer with this key. They have it among what they captured. -/
def isOfTheTimer (key : Ref) (p : Web.Parallel M) : Bool := match p.waiting, p.item with
  | .timer ordering _ _, .closure _ captured => decide (ordering = u%"setTimeout/setInterval") && captured.any (isRecord key)
  | _, _ => false

/-- `Html.LetGoOf ( _timer_ )`: the steps of a timer that was cleared go, and whether there were any. -/
def letGoOf (key : Ref) : Host.Op M (Web.State M) := fun _ σ s => .value (.bool (s.parallel.any (isOfTheTimer key))) σ { s with parallel := s.parallel.filter fun p => !isOfTheTimer key p }

/-- Whether everything has come to its end that belongs to what happened. -/
def isOver (s : Web.State M) : Bool := s.microtasks.isEmpty && !s.registered && decide (s.turn = .nothing)

/-- `Html.WhatHappens ( )`: the page waits. The next thing is a choice: the visitor clicks an element that can be seen, or something happens that lean-web offers (`Web.State.offers`): a task of
one of the queues goes next, a timer fires, time passes. -/
def whatHappens : Host.Op M (Web.State M) := fun _ σ s => match isOver s, (Dom.theDocument s).bind (Dom.written σ) with
  | true, some ps => .choose fun ch => match Dom.clicked (Dom.elementsOf ps) ch with
    | some o => some (.obj o, σ, s)
    | none => match decide (ch ∈ s.offers) with
      | true => some (Web.happen σ s ch)
      | false => none
  | false, _ => .stop (.unsupported n%"something else that can happen while the page waits")
  | true, none => .stop (.unsupported n%"a document that nobody can show")

/-- The operations that this page does itself, by their names. -/
def own (alg : AlgId) (args : List (Value M)) : Option (Host.Op M (Web.State M)) := match args with
  | [] => Web.named alg [(n%"Html.WhatHappens", whatHappens), (n%"Html.CountAnew", fun _ σ s => .value (.enum n%"unused") σ (settled s))]
  | [.record key] => Web.named alg [(n%"Html.LetGoOf", letGoOf key)]
  | _ => none

/-- Whether an operation is one of these. -/
def isOwn (alg : AlgId) : Bool := [n%"Html.WhatHappens", n%"Html.CountAnew", n%"Html.LetGoOf"].any (Nat.beq alg)

/-- The page's host: that of a page of lean-web's, where one choice says what happens next. -/
@[reducible] def hostOps (M : Model) (S : Web.Bindings.Source) (agent : Ref) : HostOps M where
  State := Web.State M
  Choice := Host.Choice
  op alg args step σ s := match isOwn alg with
    | true => match own alg args with
      | some f => Facts.answerInside Dom.forget (f step σ s)
      | none => .stop (.stuck alg 0 n%"argument types")
    | false => Facts.answerInside Dom.forget ((Web.environment M (Web.Bindings.bindings S agent)).toOps.op alg args step σ s)

end

/-! ## The page -/

section
variable (p : EcmaEngine.Profile)

/-- What the host of a page does, when it runs the program `P`. -/
abbrev H (P : Machine.Program) (S : Web.Bindings.Source) : HostOps (Page.M p) := hostOps (Page.M p) S (Dom.agentOf p P)

/-- The window before the text is read, and its realm: what `Html.Open` comes to, if it returns. -/
def opened (P : Machine.Program) (S : Web.Bindings.Source) : Option (Value (Page.M p) × Config (Page.M p) (H p P S)) :=
  match Machine.start P (H p P S) n%"Html.Open" [] {} with
  | .ok c => match run 100000000 P (H p P S) c [] with
    | .done realm c _ => some (realm, c)
    | _ => none
  | .error _ => none

/-- What a page runs, what its host is made for, and the window before the text is read. It is made once, and given to what runs it. -/
structure Made where
  program : Machine.Program
  source : Web.Bindings.Source
  opened : Option (Value (Page.M p) × Config (Page.M p) (H p program source))

def made : Made p :=
  let whole := whole p
  let program := Dom.programOf whole
  let source := sourceOf whole
  { program, source, opened := opened p program source }

variable {p}

/-- The page of an HTML text. Where there is no window, nothing runs. -/
def start (m : Made p) (src : Source) : Config (Page.M p) (H p m.program m.source) :=
  let nothing : Config (Page.M p) (H p m.program m.source) := ⟨[], [], 0, (Page.M p).empty, {}, 0⟩
  match m.opened with
  | some (realm, c) => match activate m.program n%"Html.Visit" [realm, .str ((Page.M p).strOfUnits src)] c.store with
    | .ok (frame, σ) => { c with frames := [frame], store := σ }
    | .error _ => nothing
  | none => nothing

/-- The page as a script run. What one sees is the document, and the errors that nothing caught. -/
def scriptRun (m : Made p) : ScriptRun (Page.M p) where
  P := m.program
  H := H p m.program m.source
  start := start m
  observe c := Host.Observation.ofLedger c.host.ledger (Dom.seen c.store (Dom.theDocument c.host)) .completed

end

end Facts.Html
