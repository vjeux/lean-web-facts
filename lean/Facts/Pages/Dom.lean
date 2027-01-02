import Facts.Pages.Document
import Facts.Pages.Page
import Facts.Pages.Differences
import Run.Interfaces

/-!
# A page on lean-web's DOM

A window with its document, as the texts of Web IDL, DOM and HTML make them, a small tree in it, a script, and a visitor who clicks its elements as often as they like. Nothing here
is made by hand but the order of what happens: every object that the script gets and every step that they take is what these texts say, as lean-web has transcribed them.

Two things are ours. One is what this page doesn't know: where a browser has something that the page has not, the run stops (spec 010 FR9). The other is what one sees, the
document as a text (`written`), which is a function of the store.
-/

namespace Facts.Dom

open Ecma Ecma.Machine Ecma.Notation
open Host.Test (operation undef unused agentRecord)

def v (x : Name) : Expr := .var x
def str (s : Utf16) : Expr := .lit (.string s)
def null : Expr := .lit .null
def yes : Expr := .lit (.bool true)
def no : Expr := .lit (.bool false)

/-! ## What this page doesn't know

The IDL of the texts declares far more than they have steps for here. A member without steps is there, and the run stops where a script uses it: `setTimeout`, `alert`,
`document.cookie`. What is left are the members that no text here declares, and the steps that answer without knowing. Which members there are in the browsers comes from data about them
(`Names`), by the interface. A name that no browser has is missing, as the standards say. -/

/-- The table of the names that browsers have on the objects of an interface. Beside it there is an algorithm of that name, which nobody calls: it is how an object is marked. -/
def tableFor (interface : Name) : Name := n%"Dom.NamesOf." * 2 ^ (8 * interface.bytes.length) + interface

/-- The elements of this page are `Element`s and nothing more, so that one has the names of all kinds of elements, but for those that a `Node` has for all of them. -/
def tables : List (Name × List (Lit × Lit)) :=
  let above := (Names.ofInterfaces.filter fun (i, _) => [n%"Node", n%"EventTarget"].contains i).flatMap fun (_, s) => BuiltIns.namesIn s
  Differences.names.map fun (i, names) =>
    let more := match Nat.beq i n%"Element" with
      | true => Page.namesOfElements.filter fun n => !above.contains n
      | false => []
    (tableFor i, BuiltIns.tableOf (names ++ more))

def marks : List Alg := Names.ofInterfaces.map fun (i, _) => operation (tableFor i) [] [Page.stop 1]

/-- The slot with the mark. The name of the table is found beside each mark in the table of all. -/
def namesSlot : Name := n%"Dom.Names"
def tablesByMark : Name := n%"Dom.TablesByMark"

/-- [[GetOwnProperty]] of an object that the IDL makes for an interface or a namespace: a name that browsers have there stops, if the object doesn't have it. Every lookup comes by here:
[[Get]], [[Set]], [[HasProperty]], [[DefineOwnProperty]] and [[Delete]] all begin with it. What a Symbol would name, the texts say. -/
def getOwnProperty : Alg :=
  { operation n%"Dom.GetOwnProperty" [n%"O", n%"P"] [
      .let_ 1 n%"own" (.call n%"OrdinaryGetOwnProperty" [v n%"O", v n%"P"]),
      .if_ 2 (.and [.is (v n%"own") undef, .isA (v n%"P") .string, .hasSlot (v n%"O") namesSlot,
        .pred .isInTable [.prim .tableValue [.lit (.enum tablesByMark), .field (v n%"O") namesSlot], v n%"P"]]) [Page.stop 0x0201] [],
      .return_ 3 (v n%"own")] with completion := true }

/-- `Page.MayBeAnElement ( _name_ )`: the page knows its elements. A window has each element by its `id`, and some by their `name` (HTML §7.2.2.3). -/
def mayBeAnElement : Alg := operation n%"Page.MayBeAnElement" [n%"name"] [
  .let_ 1 n%"document" (.field (.field (.prim .currentRealm []) n%"GlobalObject") n%"associated Document"),
  .forEach 2 n%"node" (.call n%"InclusiveDescendants" [v n%"document"]) [
    .if_ 0x0201 (.hasSlot (v n%"node") n%"Element") [
      .if_ 0x020101 (.exists_ n%"a" (.field (v n%"node") n%"attribute list")
          (.and [.or [.is (.field (v n%"a") n%"local name") (str u%"id"), .is (.field (v n%"a") n%"local name") (str u%"name")], .is (.field (v n%"a") n%"value") (v n%"name")])) [
        .return_ 0x02010101 yes] []] []],
  .return_ 3 no]

/-- [[OwnPropertyKeys]] of such an object, and of the window: a browser may have more of them. -/
def ownPropertyKeys : Alg := { operation n%"Dom.OwnPropertyKeys" [n%"O"] [Page.stop 1, .return_ 2 (.list [])] with completion := true }

/-- [[GetOwnProperty]] of the window. A script declares variables of its own there, so only the names stop that other standards and the browsers give it. -/
def getOwnPropertyOfTheWindow : Alg :=
  { operation n%"Dom.GetOwnPropertyOfTheWindow" [n%"O", n%"P"] [
      .let_ 1 n%"own" (.call n%"OrdinaryGetOwnProperty" [v n%"O", v n%"P"]),
      .if_ 2 (.and [.is (v n%"own") undef, Page.isOfABrowser n%"P"]) [Page.stop 0x0201] [],
      .return_ 3 (v n%"own")] with completion := true }

/-- [[Set]] of the window. By a name that nothing above it has here, the assignment makes a property of the window itself, without a question to the guards above. In a browser an element
can have that name: such a property can be written, so the value goes to the window all the same. Who reads the name before asks the guards. -/
def setOfTheWindow : Alg := BuiltIns.completing n%"Dom.SetOfTheWindow" [n%"O", n%"P", n%"V", n%"Receiver"] [
  .let_ 1 n%"own" (.returnIfAbrupt (.call n%"Dom.GetOwnPropertyOfTheWindow" [v n%"O", v n%"P"])),
  .if_ 2 (.and [.is (v n%"own") undef, .is (v n%"Receiver") (v n%"O"), .isA (v n%"P") .string,
      .is (.call n%"BuiltIns.IsInTheChain" [.field (v n%"O") n%"Prototype", v n%"P"]) no]) [
    .return_ 0x0201 (.returnIfAbrupt (.call n%"CreateDataProperty" [v n%"O", v n%"P", v n%"V"]))] [],
  .return_ 3 (.returnIfAbrupt (.call n%"OrdinarySetWithOwnDescriptor" [v n%"O", v n%"P", v n%"V", v n%"Receiver", v n%"own"]))]

/-- Whether it is known what the window inherits by a name. `Window.prototype`, `EventTarget.prototype` and `Object.prototype` are there, each with its guard. In a browser the elements come
in between, by their names (HTML §7.2.2.3). What a Symbol names, the texts say. -/
def isKnownAboveTheWindow : Cond :=
  let above := .is (.call n%"BuiltIns.IsInTheChain" [.field (v n%"O") n%"Prototype", v n%"P"]) yes
  .or [.not (.isA (v n%"P") .string), .and [.or [above, .not (Page.isOfABrowser n%"P")], .not (Page.mayBeAnElement (v n%"P"))]]

/-- [[HasProperty]] of the window. -/
def hasPropertyOfTheWindow : Alg := BuiltIns.completing n%"Dom.HasPropertyOfTheWindow" [n%"O", n%"P"] [
  .if_ 1 (.pred .hasOwnProperty [v n%"O", v n%"P"]) [.return_ 0x0101 yes] [],
  .if_ 2 isKnownAboveTheWindow [.return_ 0x0201 (.returnIfAbrupt (.internalMethod (.field (v n%"O") n%"Prototype") n%"HasProperty" [v n%"P"]))] [],
  Page.stop 3]

/-- [[Get]] of the window. -/
def getOfTheWindow : Alg := BuiltIns.completing n%"Dom.GetOfTheWindow" [n%"O", n%"P", n%"Receiver"] [
  .if_ 1 (.pred .hasOwnProperty [v n%"O", v n%"P"]) [.return_ 0x0101 (.returnIfAbrupt (.call n%"OrdinaryGet" [v n%"O", v n%"P", v n%"Receiver"]))] [],
  .if_ 2 isKnownAboveTheWindow [.return_ 0x0201 (.returnIfAbrupt (.internalMethod (.field (v n%"O") n%"Prototype") n%"Get" [v n%"P", v n%"Receiver"]))] [],
  Page.stop 3]

/-- [[DefineOwnProperty]] of the window. An index is a frame of the page, and none can be made (HTML §7.2.3.6): a browser says that it has done so, or that it hasn't. -/
def definePropertyOfTheWindow : Alg := BuiltIns.completing n%"Dom.DefineOwnPropertyOfTheWindow" [n%"O", n%"P", n%"Desc"] [
  .if_ 1 (.is (.call n%"IsAnArrayIndex" [v n%"P"]) yes) [Page.stop 0x0101] [],
  .return_ 2 (.returnIfAbrupt (.call n%"OrdinaryDefineOwnProperty" [v n%"O", v n%"P", v n%"Desc"]))]

/-- [[PreventExtensions]] of the window, which does nothing (HTML §7.2.3.4). -/
def preventExtensionsOfTheWindow : Alg := BuiltIns.completing n%"Dom.PreventExtensionsOfTheWindow" [n%"O"] [.return_ 1 no]

/-- [[SetPrototypeOf]] of the window. In a browser its prototype can't be changed. -/
def setPrototypeOfTheWindow : Alg := BuiltIns.completing n%"Dom.SetPrototypeOfTheWindow" [n%"O", n%"V"] [Page.stop 1, .return_ 2 no]

/-- The guard of an object that the IDL has made for an interface or a namespace, and its mark. What lean-web's texts declare there, and not every browser has in the same way, goes: then it is a
name that browsers have and this page hasn't. -/
def guardObject (p : StepPath) (o identifier : Expr) : List Notation.Step :=
  BuiltIns.setMethods p o [(n%"GetOwnProperty", getOwnProperty), (n%"OwnPropertyKeys", ownPropertyKeys)] ++
  Names.ofInterfaces.mapIdx (fun i (interface, _) =>
    let gone := ((Names.lacking ++ Differences.members).filter (·.1 == interface)).flatMap fun (_, s) => BuiltIns.namesIn s
    .if_ (p * 65536 + i) (.is identifier (str (Utf16.ofString (Name.toString interface))))
      (.act ((p * 65536 + i) * 256 + 1) .setInternalMethod [o, .lit (.field namesSlot), .lit (.algorithm (tableFor interface))] ::
        gone.mapIdx fun j name => .if_ ((p * 65536 + i) * 65536 + j) (.pred .hasOwnProperty [o, str name]) [.act (((p * 65536 + i) * 65536 + j) * 256) .removeOwnProperty [str name, o]] []) []) ++
  [.if_ (p * 65536 + 65535) (.isOneOf identifier (Differences.withAnotherAbove.map str)) (BuiltIns.setMethods (p * 65536 + 65535) o [(Differences.hasAnotherAbove, Page.dontKnow)]) []]

/-- `Dom.Guard ( _realm_ )`: what the IDL has made for its interfaces and namespaces stops where a script asks it for more, and so do the built-in objects (`BuiltIns`). -/
def guardAll : Alg := operation n%"Dom.Guard" [n%"realm"] ([
  .let_ 1 n%"global" (.field (v n%"realm") n%"GlobalObject"),
  .forEach 2 n%"objects" (.field (v n%"realm") n%"initial objects") [
    .let_ 0x0200 n%"identifier" (.field (.field (v n%"objects") n%"construct") n%"identifier"),
    .if_ 0x0201 (.hasField (v n%"objects") n%"interface object") (guardObject 0x0201 (.field (v n%"objects") n%"interface object") (v n%"identifier")) [],
    .if_ 0x0202 (.hasField (v n%"objects") n%"interface prototype object") (guardObject 0x0202 (.field (v n%"objects") n%"interface prototype object") (v n%"identifier")) []],
  .forEach 3 n%"namespace" (.prim .listConcat [.call n%"NamespacesExposedIn" [v n%"realm"], .call n%"CallbackInterfacesWithConstants" [v n%"realm"]]) ([
    .let_ 0x0301 n%"object" (.mustBeNormal (.call n%"Get" [v n%"global", .field (v n%"namespace") n%"identifier"]))] ++
      guardObject 0x0302 (v n%"object") (.field (v n%"namespace") n%"identifier")),
  .perform 4 (.call n%"BuiltIns.Guard" [v n%"realm"])] ++
  ((BuiltIns.namesIn Names.lackingGlobals).mapIdx fun i name => .if_ (0x0400 + i) (.pred .hasOwnProperty [v n%"global", str name]) [
    .act (0x040000 + i) .removeOwnProperty [str name, v n%"global"]] []) ++
  BuiltIns.setMethods 5 (v n%"global") [(n%"GetOwnProperty", getOwnPropertyOfTheWindow), (n%"OwnPropertyKeys", ownPropertyKeys), (n%"Set", setOfTheWindow),
    (n%"HasProperty", hasPropertyOfTheWindow), (n%"Get", getOfTheWindow), (n%"SetPrototypeOf", setPrototypeOfTheWindow), (n%"DefineOwnProperty", definePropertyOfTheWindow),
    (n%"PreventExtensions", preventExtensionsOfTheWindow), (Page.isGlobal, Page.dontKnow)] ++ [
  .return_ 6 unused])

/-- What a window says of how the page was opened: whether it is in a frame of another page, and who opened it. -/
def ofHowItWasOpened : List Name := [n%"get Window.top", n%"get Window.parent", n%"get Window.opener", n%"get Window.frameElement"]

/-- Steps that answer here although they can't know: what depends on where the page is, how it was opened, and when, and the words of an engine. They are left out, so a run stops there.
Which element has the focus is one of these, since a click gives it to a button in some browsers and not in others.
`ASyntaxErrorAt` is the error for a handler in the markup whose text is no program, and with the syntax of a later edition it can be one (`BuiltIns.mustBeAProgram`). -/
def unknowable : List Name := Page.ofTheVisitor ++ ofHowItWasOpened ++ [n%"get Document.URL", n%"get Document.documentURI", n%"get Node.baseURI", n%"get Document.characterSet",
  n%"get Document.charset", n%"get Document.inputEncoding", n%"get WindowOrWorkerGlobalScope.origin", n%"get WindowOrWorkerGlobalScope.isSecureContext",
  n%"get WindowOrWorkerGlobalScope.crossOriginIsolated", n%"get DocumentOrShadowRoot.activeElement", n%"get Event.timeStamp", n%"get DOMException.message", n%"ASyntaxErrorAt"]

/-- What lean-web has steps for since December 2026, and nobody has asked browsers about yet: a document that a script writes into or opens again, and the map that says where modules are. A run
stops there. -/
def notCompared : List Name := [n%"Document.write", n%"Document.writeln", n%"Document.open", n%"Document.close", n%"CreateAnImportMapParseResult"]

/-- The name of a window is given by who opens it, or by a page that was there before, until a script of this page gives it another one. -/
def theNameOf (window : Expr) : Expr :=
  .field (.field (.field (.call n%"NavigableOfAWindow" [window]) n%"active session history entry") n%"document state") n%"navigable target name"

/-- Nobody knows the name that a window begins with, -/
def forgetsTheName (p : StepPath) (window : Expr) : Notation.Step := .set p (theNameOf window) (.lit (.enum n%"unknown"))

/-- so who asks for that one is stopped. -/
def asksForTheName : List Notation.Step := [.if_ 0 (.is (theNameOf (v n%"thisObject")) (.lit (.enum n%"unknown"))) [Page.stop 0x0100] []]

/-- The only events that come to this page are clicks. A script that listens to anything else waits for what a browser would tell it. An `AbortSignal` hears of its controller
alone. -/
def otherEvents : Cond :=
  .not (.or [.is (.field (v n%"listener") n%"type") (str u%"click"), .and [.is (.field (v n%"listener") n%"type") (str u%"abort"), .hasSlot (v n%"eventTarget") n%"AbortSignal"]])

open Differences (before)

/-- “the result of creating a simple exception” (Web IDL §3.14.3), with a message that is the engine's: an error as the machine makes its own (`Page.tell`). -/
def createASimpleException : Alg := operation n%"CreateASimpleException" [n%"T"] [
  .if_ 1 (.is (v n%"T") (str u%"TypeError")) [.return_ 0x0101 (.prim .newError [.lit (.enum n%"TypeError")])] [],
  .if_ 2 (.is (v n%"T") (str u%"RangeError")) [.return_ 0x0201 (.prim .newError [.lit (.enum n%"RangeError")])] [],
  Page.stop 3]

/-- The message that the engine gives a DOMException. No script gets it: the getter stops (`unknowable`). -/
def messageOfTheEngine : Alg := operation n%"AnImplementationDefinedMessage" [] [.return_ 1 (.lit (.enum n%"engine"))]

/-- `UnsafeSharedCurrentTime ( )`: “the unsafe current time of the monotonic clock” (High Resolution Time §4). Nobody is told the time here: what would say it to a script is left out
(`unknowable`), and what only notes it, as an event does when it is made, notes 0. -/
def noTime : Alg := operation n%"UnsafeSharedCurrentTime" [] [.return_ 1 (.lit (.math 0 1))]

/-- The texts' program, as far as this page knows what it says. -/
def asFarAsKnown (P : Notation.Program) : Notation.Program :=
  let P := Differences.asFarAsKnown (Page.asFarAsKnown (P.leave (unknowable ++ notCompared ++ Differences.unsaid)))
  let other (a : Alg) (algs : NameMap Alg) := algs.modify (fun b => { b with body := a.body }) a.id
  { P with algs := other noTime (other createASimpleException (other messageOfTheEngine ((P.algs.modify (before [.if_ 0 otherEvents [Page.stop 0x0100] []]) n%"AddAnEventListener").modify
      (before asksForTheName) n%"get Window.name"))) }

/-! ## What the texts leave to the page -/


/-- “Report an exception” (HTML §8.1.4.6): it goes to the developer console, where one sees it. Before that the window hears of it in an `error` event, which this page doesn't
make, so a script that listens to it stops. -/
def reportAnException : Alg := operation n%"ReportAnException" [n%"exception", n%"global"] [
  .if_ 1 (.exists_ n%"l" (.field (v n%"global") n%"event listener list") (.is (.field (v n%"l") n%"type") (str u%"error"))) [Page.stop 0x0101] [],
  Page.reports 2 (v n%"exception"),
  .return_ 3 unused]

/-- The console, as lean-web's host of a page has it. -/
def console : Page.Console where
  exception told := .call n%"LogAnError" [.lit (.enum n%"exception"), told, told]
  rejection told := .call n%"LogAnError" [.lit (.enum n%"rejection"), told, told]



/-- The constructor steps of an event that the script makes itself and whose dictionary this page doesn't know. -/
def makesAnEvent (name : Name) : Alg := operation name [n%"thisObject", n%"type", n%"eventInitDict"] [Page.stop 1]

/-- What HTML says of a click on one of its elements (§6.4.2, §4.6.4 and others), which lean-web has no steps for yet. An element of this page isn't one of HTML's, so it has no such
behavior, and a run stops for one that is. -/
def noBehaviorOfHTML (name : Name) : Alg := operation name [n%"object"] [
  .if_ 1 (.and [.isA (v n%"object") (.withSlot n%"Element"), .is (.field (v n%"object") n%"namespace") (str u%"http://www.w3.org/1999/xhtml")]) [Page.stop 0x0101] [],
  .return_ 2 null]

/-- What is there of a realm from the start: a document for its window, which has a browsing context (HTML §7.3.2.1). So what happens in the document comes to the window, too. -/
def defineGlobalProperties : Alg := operation n%"HostDefineGlobalProperties" [n%"global"] [
  .perform 1 (.call n%"Idl.GiveADocument" [v n%"global"]),
  .set 2 (.field (.field (v n%"global") n%"associated Document") n%"browsing context") (.record n%"browsing context" [] []),
  .return_ 3 unused]

/-! ## What happens -/

/-- `Dom.MakeTheTree ( _document_ )`: an element, and in it a button with the id "button". They are in a namespace of their own, so they are elements and nothing more. -/
def makeTheTree : Alg := operation n%"Dom.MakeTheTree" [n%"document"] [
  .let_ 1 n%"root" (.call n%"CreateAnElement" [v n%"document", str u%"root", str u%"urn:page"]),
  .perform 2 (.mustBeNormal (.call n%"AppendNode" [v n%"root", v n%"document"])),
  .let_ 3 n%"button" (.call n%"CreateAnElement" [v n%"document", str u%"button", str u%"urn:page"]),
  .perform 4 (.call n%"SetAnAttributeValue" [v n%"button", str u%"id", str u%"button"]),
  .perform 5 (.mustBeNormal (.call n%"AppendNode" [v n%"button", v n%"root"])),
  .return_ 6 unused]

/-- `Dom.RunTheScript ( _realm_, _sourceText_ )`: “run a classic script” (HTML §8.1.4.4) in a task of its own. The microtasks follow when it has been cleaned up. -/
def runTheScript : Alg := operation n%"Dom.RunTheScript" [n%"realm", n%"sourceText"] [
  .set 1 Run.Interfaces.runningTask Run.Interfaces.newTask,
  .let_ 2 n%"settings" (.field (v n%"realm") n%"HostDefined"),
  .perform 3 (.call n%"PrepareToRunScript" [v n%"settings"]),
  .let_ 4 n%"script" (.call n%"ParseScript" [v n%"sourceText", v n%"realm", undef]),
  .if_ 5 (.isA (v n%"script") (.kind .list)) [Page.stop 0x0501] [
    .let_ 0x0502 n%"result" (.call n%"Completion" [.call n%"ScriptEvaluation" [v n%"script"]]),
    .if_ 0x0503 (.isA (v n%"result") (.completion .abrupt .any)) [
      .perform 0x050301 (.call n%"ReportAnException" [.field (v n%"result") n%"Value", .field (v n%"realm") n%"GlobalObject"])] []],
  .perform 6 (.call n%"CleanUpAfterRunningScript" [v n%"settings"]),
  .set 7 Run.Interfaces.runningTask null,
  Page.notifies 8,
  .return_ 9 unused]

/-- `Dom.Click ( )`: the page waits until the visitor clicks an element. Then a task of the user interaction task source in which that element hears of it, and then the microtasks
(HTML §8.1.7.3). What belongs to one click is in the steps of this one, so nothing of the last click is there while the page waits for the next. -/
def click : Alg := operation n%"Dom.Click" [] [
  .let_ 1 n%"target" (.call n%"Dom.TheElementThatIsClicked" []),
  .set 2 Run.Interfaces.runningTask Run.Interfaces.newTask,
  .perform 3 (.call n%"FireAnEvent" [str u%"click", v n%"target", .call n%"TheInterface" [str u%"PointerEvent"],
    .record n%"Record" [n%"bubbles", n%"cancelable", n%"composed"] [yes, yes, yes]]),
  .set 4 Run.Interfaces.runningTask null,
  .perform 5 (.call n%"PerformAMicrotaskCheckpoint" []),
  Page.notifies 6,
  .return_ 7 unused]

/-! ### The texts

lean-web has the texts of far more than a page needs. This one has those that make its window, its document and its elements. What the others declare it doesn't know, so a script
that asks for it stops: `SVGElement`, `WebAssembly`, `GPU`, `fetch`. -/

/-- Whether a text has one of these algorithms. -/
def hasOneOf (ids : List Name) (P : Notation.Program) : Bool := ids.any P.algs.contains

/-- The programs of Infra, Web IDL, DOM, HTML, URL and Encoding, each found by an algorithm that it has, so that the version is lean-web's, and those with one of `more`. A page has its own steps
for some hooks of ECMA-262 and for some algorithms. -/
def textsWithout (fills algs : List Name) (more : List Name := []) : List Notation.Program :=
  (Run.Interfaces.webs.filter (hasOneOf ([n%"MapOf", n%"CreateAnInterfaceObject", n%"Dispatch", n%"PrepareToRunScript", n%"URLParser", n%"UTF8Encode"] ++ more))).map fun p =>
    { p with fills := p.fills.filter (fun a => !fills.contains a.id), algs := .ofSorted (p.algs.toList.filter fun (id, _) => !algs.contains id) }

/-- What HTML says of a click on its elements (§8.1.8.3). The pages have steps of their own for that, which stop for an element that does something by itself. -/
def ofAClick : List Name := [n%"activation behavior of html", n%"legacy-pre-activation behavior of html", n%"legacy-canceled-activation behavior of html"]

/-- What these texts say, as the page with the DOM has it. HTML queues a task that fires an event for each
promise that is rejected without a handler, and fires one for an exception that nothing catches. This page has its own steps for both (`Page.tracker`, `reportAnException`), since it stops
where a script listens to these events. -/
def texts : List Notation.Program := textsWithout [Page.tracker.id] (n%"ReportAnException" :: ofAClick)

/-- What these texts say that an agent has from the start: each is an operation that gives an Agent Record what it lacks of that. -/
def ofAnAgent : List Name := Run.Interfaces.ofAnAgent.filter fun a => texts.any (·.algs.contains a)

/-- `Dom.Open ( )`: the page before its script, with its window, its document and the tree in it. It returns its realm. -/
def openAlg : Alg := operation n%"Dom.Open" [] <| (ofAnAgent.mapIdx fun i a => .perform (0x0100 + i) (.call a [agentRecord])) ++ [
  .let_ 3 n%"context" (.mustBeNormal (.call n%"Idl.NewRealm" [])),
  .let_ 4 n%"realm" (.field (v n%"context") n%"Realm"),
  .let_ 5 n%"document" (.field (.field (v n%"realm") n%"GlobalObject") n%"associated Document"),
  .perform 6 (.call n%"KeepTheDocument" [v n%"document"]),
  .act 7 .pushContext [v n%"context"]] ++ Differences.becomesOne 0x0701 (v n%"document") ++ [
  .perform 8 (.call n%"Dom.MakeTheTree" [v n%"document"]),
  .perform 9 (.call n%"Dom.Guard" [v n%"realm"]),
  Page.startsTheList 0x0901,
  forgetsTheName 0x0902 (.field (v n%"realm") n%"GlobalObject"),
  .act 10 .removeContext [v n%"context"],
  .return_ 11 (v n%"realm")]

/-- `Dom.Visit ( _realm_, _sourceText_ )`: the page runs its script, and then the visitor clicks. -/
def visitAlg : Alg := operation n%"Dom.Visit" [n%"realm", n%"sourceText"] [
  .perform 1 (.call n%"Dom.RunTheScript" [v n%"realm", v n%"sourceText"]),
  .repeat_ 2 [.perform 0x0201 (.call n%"Dom.Click" [])]]

/-! ## The program -/

/-- What this page takes from lean-web's shell: what the texts here ask of those that nobody has written yet. -/
def ofTheShell : List Name := [n%"Idl.NewRealm", n%"Idl.GiveADocument", n%"Idl.GiveANavigable", n%"a new policy container", n%"Idl.IsNotIsolated", n%"IsFullyActive", n%"TheBodyElement", n%"ImpliedDocument",
  n%"get Window.document", n%"initial Window of the shell", n%"TheSettingsObjectsOf", n%"NotifyAboutRejectedPromises", n%"TryToUpgradeAnElement", n%"IsAValidCustomElementName",
  n%"LookUpACustomElementRegistry", n%"LookUpACustomElementDefinition", n%"SetAnEventHandlerIDLAttribute", n%"TheValueOfAnEventHandlerIDLAttribute", n%"IsUrlPotentiallyTrustworthy",
  n%"RelativeHighResolutionCoarseTime", n%"CurrentHighResolutionTime", n%"GetTrustedTypeCompliantAttributeValue",
  -- These record times and end transactions of databases. No script of this page can tell, for it has neither.
  n%"RecordTimingInfoForEventListener", n%"RecordTimingInfoForMicrotaskCheckpoint", n%"CleanupIndexedDatabaseTransactions"]

def page : Notation.Program where
  algs := .ofEntries ((Run.Interfaces.shell.algs.toList.filter fun (id, _) => ofTheShell.contains id) ++
    (BuiltIns.algs ++ Page.algsOfDeclarations ++ Differences.algs ++ [hasPropertyOfTheWindow, getOfTheWindow, mayBeAnElement] ++ marks ++ console.algs ++ [openAlg, visitAlg, click, runTheScript, makeTheTree, guardAll, getOwnProperty, ownPropertyKeys, getOwnPropertyOfTheWindow, setOfTheWindow, setPrototypeOfTheWindow, definePropertyOfTheWindow, preventExtensionsOfTheWindow, reportAnException,
      noBehaviorOfHTML n%"activation behavior of html", noBehaviorOfHTML n%"legacy-pre-activation behavior of html",
      noBehaviorOfHTML n%"legacy-canceled-activation behavior of html",
      makesAnEvent n%"new UIEvent", makesAnEvent n%"new MouseEvent", makesAnEvent n%"new PointerEvent", Page.dontKnow,
      operation n%"Idl.TheGlobal" [] [.return_ 1 (str u%"Window")], Host.Test.atomic n%"Dom.TheElementThatIsClicked" [], Host.Test.atomic n%"KeepTheDocument" [n%"document"]]).map
        fun a => (a.id, a))
  tables := .ofEntries ((tablesByMark, Names.ofInterfaces.map fun (i, _) => (.algorithm (tableFor i), .enum (tableFor i))) :: tables ++ Page.tables)
  fills := [Run.Interfaces.requiresGlobalObject, Run.Interfaces.requiresGlobalThis, Run.Interfaces.createGlobalObject, defineGlobalProperties, Page.tracker]

/-- A click is a `PointerEvent` (UI Events §3.4). What that has beside an `Event` is not declared here, so a script that asks for it stops, and so does one that makes such an event
itself (`makesAnEvent`). -/
idl_fragment clicks :=
  "[Exposed=Window] interface UIEvent : Event { constructor(DOMString type, optional UIEventInit eventInitDict = {}); };"
  "[Exposed=Window] interface MouseEvent : UIEvent { constructor(DOMString type, optional MouseEventInit eventInitDict = {}); };"
  "[Exposed=Window] interface PointerEvent : MouseEvent { constructor(DOMString type, optional PointerEventInit eventInitDict = {}); };"
  "dictionary UIEventInit : EventInit { };"
  "dictionary MouseEventInit : UIEventInit { };"
  "dictionary PointerEventInit : MouseEventInit { };"

/-- Whether some definitions have one of these interfaces. -/
def declaresOneOf (names : List String) (all : List Web.Idl.Definition) : Bool :=
  all.any fun | .holder part => !part.isPartial && names.any fun name => part.identifier.is (Run.Interfaces.textOfString name) | _ => false

/-- What these texts declare, and the class of a click. -/
def fragments : Web.Idl.Fragments := clicks ++ Differences.documents ++ (Web.Gen.Latest.declared.filter (declaresOneOf ["DOMException", "Event", "Window", "URL", "TextEncoder"])).flatten

/-- ES2026 with Annex B, as an engine has it, the texts of the web, and the page. -/
def linked (es : Notation.Program) : Option Notation.Program :=
  match Notation.Program.link (es :: page :: texts) with
  | .ok P => some (asFarAsKnown P)
  | .error _ => none

/-- The same in the engine of a profile. -/
def whole (p : EcmaEngine.Profile) : Option Notation.Program := linked (Run.Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program)

/-- A program ready to run, if it could be linked. It takes every step of the texts: no algorithm is answered at once (`Program.plain`). -/
def programOf : Option Notation.Program → Machine.Program
  | some P => (lower P EcmaParse.Es2026.AnnexB.edition.ops).plain
  | none => { parser := EcmaParse.Es2026.AnnexB.edition.ops }

def program (p : EcmaEngine.Profile) : Machine.Program := programOf (whole p)

/-- What HTML gives each document besides what its own text says of it. -/
def slots : NameMap (List Member) := .ofEntries [(n%"Document", [{ name := n%"browsing context", default := some .null }])]

/-- Whether a name has “ of ” in it, as that of what one text says for another has, `insertion steps of html`. The host looks for such names whenever an event goes through the tree. -/
def saysOf : List Nat → Bool
  | [] => false
  | c :: cs => Web.Idl.startsWith (c :: cs) t%" of " || saysOf cs

/-- What the steps of Web IDL ask of the host, in such a program: what is declared, which of it has steps, and what an object of each interface has from the start. -/
def sourceOf (P : Option Notation.Program) (more : List (NameMap (List Member)) := [slots]) : Web.Bindings.Source :=
  let algs := (P.map (·.algs)).getD .leaf
  let others := NameMap.ofSorted (Web.Bindings.sorted Web.Gen.Latest.otherNames.flatten)
  let windows : List (Name × Name × List Name) := [(n%"Window", n%"initial Window of the shell", [n%"associated Document"])]
  { declared := Web.Bindings.declared fragments { other := others.find?, isDefined := algs.contains }
    slots := Run.Interfaces.together (more ++ Run.Interfaces.slotsOfTheShell :: texts.map (·.members))
    firstStates := Run.Interfaces.together ((windows :: Web.Gen.Latest.firstStates).map fun one =>
      .ofSorted ((one.filter fun (_, state, _) => algs.contains state).map fun (interface, state) => (interface, [state])))
    params := fun id => (algs.find? id).map (·.params)
    algorithms := algs.toList.filterMap fun (id, _) => if saysOf id.bytes then some id else none }

/-! ## The host -/

section
variable {M : Model}

/-- The element that a choice is a click on: the visitor says its number, which is its place in tree order, from 0. -/
def clicked (elements : List Ref) : Host.Choice → Option Ref
  | .userEvent (.click target) => (elements.zipIdx.find? fun (_, n) => decide (toString n = target)).map (·.1)
  | _ => none

/-- All clicks that there can be. -/
def allClicks (elements : List Ref) : List Host.Choice := elements.zipIdx.map fun (_, n) => .userEvent (.click (toString n))

/-- Nothing is left to do but to wait for the visitor. -/
def isQuiet (s : Web.State M) : Bool := s.tasks.isEmpty && s.mail.isEmpty && s.microtasks.isEmpty && s.parallel.isEmpty && !s.registered && decide (s.turn = .nothing)

/-- `Dom.TheElementThatIsClicked ( )`: the page waits until the visitor clicks an element. It stops where something else could happen meanwhile, a timer or the answer to a
request. -/
def theElementThatIsClicked : Host.Op M (Web.State M) := fun _ σ s => match isQuiet s, (theDocument s).bind (written σ) with
  | true, some ps => .choose fun ch => (clicked (elementsOf ps) ch).map fun o => (.obj o, σ, s)
  | false, _ => .stop (.unsupported n%"something else that can happen while the page waits for its visitor")
  | true, none => .stop (.unsupported n%"a document with too many nodes")

/-- lean-web's host notes which events and jobs led to what runs now, and the table of these only grows. Nobody can see it (spec 010 FR3), so here it begins anew after each operation, and
a page can come back to a state. -/
def forget (s : Web.State M) : Web.State M := { s with ledger := { s.ledger with causes := Host.Ledger.start.causes, current := Host.Ledger.start.current } }

/-- The page's host: that of a page of lean-web's, and the visitor. `agent` is the page's agent. -/
@[reducible] def hostOps (M : Model) (S : Web.Bindings.Source) (agent : Ref) : HostOps M where
  State := Web.State M
  Choice := Host.Choice
  op alg args step σ s := match Nat.beq alg n%"Dom.TheElementThatIsClicked" with
    | true => theElementThatIsClicked step σ s
    | false => Facts.answerInside forget ((Web.environment M (Web.Bindings.bindings S agent)).toOps.op alg args step σ s)

end

/-! ## The page -/

section
variable (p : EcmaEngine.Profile)

/-- The Agent Record that a run starts with. -/
def agentOf (P : Machine.Program) : Ref := (createAgent P (Page.M p) 0 none (Page.M p).empty).1

/-- What the host of a page does, when it runs the program `P`. -/
abbrev H (P : Machine.Program) (S : Web.Bindings.Source) : HostOps (Page.M p) := hostOps (Page.M p) S (agentOf p P)

/-- The page before its script, and its realm: what `Dom.Open` comes to, if it returns. No script has anything to do with that, as in a browser, where the window and its document
are there before the first script is read. -/
def opened (P : Machine.Program) (S : Web.Bindings.Source) : Option (Value (Page.M p) × Config (Page.M p) (H p P S)) :=
  match Machine.start P (H p P S) n%"Dom.Open" [] {} with
  | .ok c => match run 100000000 P (H p P S) c [] with
    | .done realm c _ => some (realm, c)
    | _ => none
  | .error _ => none

/-- What a page runs, what its host is made for, and the page before its script. It is made once, and given to what runs it. -/
structure Made where
  program : Machine.Program
  source : Web.Bindings.Source
  opened : Option (Value (Page.M p) × Config (Page.M p) (H p program source))

def made : Made p :=
  let whole := whole p
  let program := programOf whole
  let source := sourceOf whole
  { program, source, opened := opened p program source }

variable {p}

/-- A page that loads the script `src`. Where there is no page, nothing runs. -/
def start (m : Made p) (src : Source) : Config (Page.M p) (H p m.program m.source) :=
  let nothing : Config (Page.M p) (H p m.program m.source) := ⟨[], [], 0, (Page.M p).empty, {}, 0⟩
  match m.opened with
  | some (realm, c) => match activate m.program n%"Dom.Visit" [realm, .text ((Page.M p).strOfUnits src)] c.store with
    | .ok (frame, σ) => { c with frames := [frame], store := σ }
    | .error _ => nothing
  | none => nothing

/-- The page as a script run. What one sees is the document, and the errors that nothing caught. -/
def scriptRun (m : Made p) : ScriptRun (Page.M p) where
  P := m.program
  H := H p m.program m.source
  start := start m
  observe c := Host.Observation.ofLedger c.host.ledger (seen c.store (theDocument c.host)) .completed

end

end Facts.Dom
