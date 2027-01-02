import Facts.Pages.Names
import Facts.Pages.BuiltIns
import Run.Interfaces

/-!
# Where browsers do something else than the texts

A page takes the steps of Web IDL, DOM, HTML and URL. In some corners browsers do something else than these texts say, or than each other. A script that gets there comes out with another
result in one of them, so its run stops (spec 010 FR9): `steps` come before those of an algorithm, `changes` are made to others, `unsaid` have no steps, and `members` are not there.

None of this comes from reading alone. `tests/browsers` has what Chromium, Firefox and WebKit say to thousands of questions, and `lake exe facts-check browsers` asks the page the same ones. It
has to say what all three say, or to stop. lean-web's `docs/disagreements.md` has more cases, and those that a script of a page can get to are here, too.
-/

namespace Facts.Differences

open Ecma Ecma.Machine Ecma.Notation
open Host.Test (operation undef unused)
open Page (stop)

def v (x : Name) : Expr := .var x
def str (s : Utf16) : Expr := .lit (.string s)
def null : Expr := .lit .null
def yes : Expr := .lit (.bool true)
def no : Expr := .lit (.bool false)
def always : Cond := .is yes yes

/-- The step that stops when a condition holds. -/
def when_ (p : StepPath) (c : Cond) : Notation.Step := .if_ p c [stop (p * 256 + 1)] []

def asks (name : Name) (args : List Expr) : Cond := .is (.call name args) yes

/-! ## Documents

`document` is an `HTMLDocument` in all three browsers, and so is every other document of the type "html". No text says so, for HTML only adds to the interface `Document`. So the page declares
that interface. -/

idl_fragment documents :=
  "[Exposed=Window] interface HTMLDocument : Document { };"

def htmlDocument : Expr := .call n%"TheInterface" [str u%"HTMLDocument"]

/-- A document that was made as a `Document` is an `HTMLDocument` when its type is known. -/
def becomesOne (p : StepPath) (d : Expr) : List Notation.Step := [
  .set (p * 256 + 1) (.field d n%"PrimaryInterface") htmlDocument,
  .set (p * 256 + 2) (.field d n%"Prototype") (.call n%"InterfacePrototypeObjectOf" [htmlDocument, .field d n%"Realm"])]

/-- “create a document” where the type "html" comes next. -/
def createAnHTMLDocument : Alg := operation n%"Differences.CreateAnHTMLDocument" [n%"interface", n%"realm"] [.return_ 1 (.call n%"CreateADocument" [htmlDocument, v n%"realm"])]

/-! ## Objects with names and indices

What becomes of a name or an index that such an object has, when a script sets, defines or deletes it, is another thing in each browser (Web IDL §3.9). So is the order of the names of a document,
and whether a property of its own comes before an element with that name. What is found by a name or an index is the same in all of them. -/

def isOne (o : Expr) (interface : Utf16) : Cond := .is (.field (.field o n%"PrimaryInterface") n%"identifier") (str interface)

/-- Whether the object may have a property by this key that isn't an ordinary one. -/
def isSupported (o p : Expr) : Cond := .or [.and [asks n%"SupportsIndexedProperties" [o], asks n%"IsAnArrayIndex" [p]],
  .and [asks n%"SupportsNamedProperties" [o], .isA p .string, asks n%"IsASupportedPropertyName" [o, p]]]

def isADocument (o : Expr) : Cond := .hasSlot o n%"Document"

/-- An element in the tree of `o` has this `id` or `name`. -/
def someElementHas (o name : Expr) : Cond :=
  .exists_ n%"node" (.call n%"InclusiveDescendants" [.call n%"Root" [o]]) (.and [.hasSlot (v n%"node") n%"Element",
    .exists_ n%"a" (.field (v n%"node") n%"attribute list") (.and [.or [.is (.field (v n%"a") n%"local name") (str u%"id"), .is (.field (v n%"a") n%"local name") (str u%"name")],
      .is (.field (v n%"a") n%"value") name])])

/-! ## Members -/

/-- Attributes that don't give the same in all browsers, such as what one is when nothing says it. A script can still set them. `scope` is the same in all of them, only known values, and the text
says something else. A registry of custom elements is there in all, and nobody has made one on this page. -/
def unsaid : List Name := [n%"get HTMLIFrameElement.loading", n%"get HTMLImageElement.loading", n%"get HTMLMediaElement.preload", n%"get PopoverTargetAttributes.popoverTargetAction",
  n%"get HTMLTableCellElement.scope", n%"get Element.customElementRegistry", n%"get DocumentOrShadowRoot.customElementRegistry",
  -- Which of two nodes comes first that are not in one tree is left to a browser (DOM §4.4, `compareDocumentPosition`).
  n%"AnOrderOfDisconnectedNodes"]

/-- Members of interfaces that differ also in how a value is converted, that are values themselves, or that have no steps of their own in the texts. They go, as those that a browser hasn't
(`Names.lacking`). `codeBase` is the same in all browsers, a whole address, and no text says so. -/
def members : List (Name × String) := [(n%"HTMLMarqueeElement", "behavior direction"), (n%"HTMLObjectElement", "codeBase"), (n%"HTMLMediaElement", "currentTime"),
  (n%"HTMLInputElement", "valueAsDate"), (n%"FormDataEvent", "length"), (n%"TextTrackCue", "length"), (n%"ProcessingInstruction", "length")]

/-- The names that a browser may have on the objects of each interface. -/
def names : List (Name × List Utf16) := Names.ofInterfaces.map fun (i, s) => (i, BuiltIns.namesIn s ++ (members.filter (·.1 == i)).flatMap fun (_, s) => BuiltIns.namesIn s)

/-! ## Texts -/

/-- Whether one of these code units is in a text. -/
def hasOneOf (s : Expr) (units : List Int) : Cond := asks n%"ContainsAnyCodeUnitOf" [s, .list (units.map fun n => .lit (.math n 1))]

def whitespace : List Int := [9, 10, 12, 13, 32]

/-- The units of a text. -/
def unitsOf (s : Utf16) : List Int := s.units.map Int.ofNat

def startsWith (s : Expr) (prefixes : List Utf16) : Cond := .or (prefixes.map fun p => asks n%"StartsWith" [s, str p])

/-- An address that doesn't depend on that of the page, which nobody knows here. `http:a` does, when the page's scheme is the same one (URL §4.4). -/
def isWholeAddress (url : Expr) : Cond :=
  startsWith (.call n%"AsciiLowercase" [url]) [u%"http://", u%"https://", u%"data:", u%"blob:", u%"mailto:", u%"javascript:", u%"about:", u%"tel:"]

/-! ## Addresses

Browsers agree on those that a page uses: with one of five schemes, or relative to one of these. Firefox has other parsers for the other schemes, and drops the host of a file. -/

def theFive : List Utf16 := [u%"http:", u%"https:", u%"ws:", u%"wss:", u%"ftp:"]

/-- `Differences.IsPlain ( _input_ )`: whether all browsers read this address in the same way: one of the five schemes, no scheme, or nothing in it that any parser would change. -/
def isPlain : Alg := operation n%"Differences.IsPlain" [n%"input"] [
  .if_ 1 (hasOneOf (v n%"input") (unitsOf u%"|")) [.return_ 0x0101 no] [],
  .let_ 2 n%"text" (.call n%"AsciiLowercase" [.call n%"StripLeadingAndTrailingASCIIWhitespace" [v n%"input"]]),
  .if_ 3 (.or [startsWith (v n%"text") theFive, .not (hasOneOf (v n%"text") (unitsOf u%":")), startsWith (v n%"text") [u%"/", u%"?", u%"#", u%".", u%"\\"]]) [.return_ 0x0301 yes] [],
  .if_ 4 (.or [hasOneOf (v n%"text") (whitespace ++ unitsOf u%"'\"<>`\\{}^[]%"), .not (asks n%"IsAnASCIIString" [v n%"text"]), startsWith (v n%"text") [u%"file:"],
    .not (.is (.call n%"StringIndexOf" [v n%"text", str u%"//", .lit (.math 0 1)]) (.lit (.enum n%"not-found"))),
    .not (.is (.call n%"StringIndexOf" [v n%"text", str u%"/.", .lit (.math 0 1)]) (.lit (.enum n%"not-found")))]) [.return_ 0x0401 no] [],
  .return_ 5 yes]

/-- Whether a URL has one of the five schemes, which are the special ones but for a file (URL §4.2). -/
def isOneOfTheFive (url : Expr) : Cond := .isOneOf (.field url n%"scheme") ([u%"http", u%"https", u%"ws", u%"wss", u%"ftp"].map str)

/-- The elements that are written without an end tag, and without what is in them. Firefox writes that. -/
def void : List Utf16 := [u%"area", u%"base", u%"br", u%"col", u%"embed", u%"hr", u%"img", u%"input", u%"link", u%"meta", u%"source", u%"track", u%"wbr", u%"basefont", u%"bgsound",
  u%"frame", u%"keygen", u%"param"]

/-- Names of elements that are not of the same interface in all browsers. -/
def elements : List Utf16 := [u%"image", u%"selectedcontent", u%"camera", u%"controlledframe", u%"extensionoptions", u%"fencedframe", u%"geolocation", u%"install", u%"layer",
  u%"microphone", u%"nolayer", u%"usermedia", u%"webview"]

def isText (node : Expr) : Cond := .and [.not (.is node null), .hasSlot node n%"Text"]

/-- The steps that come before those of an algorithm, which has these names for what it gets. -/
def steps : List (Name × List Notation.Step) := [
  -- documents
  (n%"ParseHTMLFromAString", becomesOne 0 (v n%"document")),
  (n%"AppropriateTemplateContentsOwnerDocument", [when_ 0 (.not (asks n%"IsAnHTMLDocument" [v n%"document"]))]),
  (n%"get Document.readyState", [when_ 0 (.is (.field (v n%"thisObject") n%"browsing context") null)]),
  (n%"Document.getElementsByName", [when_ 0 (.is (v n%"elementName") (str u%""))]),
  (n%"TheHeadElement", [when_ 0 (.and [.is (.call n%"TheHtmlElement" [v n%"document"]) null, .not (.is (.call n%"DocumentElement" [v n%"document"]) null)])]),
  (n%"Document.createProcessingInstruction", [when_ 0 (.not (asks n%"IsAnASCIIString" [v n%"target"]))]),
  (n%"ElementInterfaceForAnElementWithName", [when_ 0 (.isOneOf (v n%"name") (elements.map str))]),
  -- names and indices
  (n%"SetOfALegacyPlatformObject", [when_ 0 (isSupported (v n%"O") (v n%"P"))]),
  (n%"DefineOwnPropertyOfALegacyPlatformObject", [when_ 0 (isSupported (v n%"O") (v n%"P"))]),
  (n%"DeleteOfALegacyPlatformObject", [when_ 0 (isSupported (v n%"O") (v n%"P"))]),
  (n%"PreventExtensionsOfALegacyPlatformObject", [stop 0]),
  (n%"OwnPropertyKeysOfALegacyPlatformObject", [when_ 0 (.and [isADocument (v n%"O"), .not (asks n%"HasNoItems" [.call n%"SupportedPropertyNamesOf" [v n%"O"]])])]),
  -- Chromium gives the window an own property `opener` with the value *null* when a script sets it to that.
  (n%"BuiltIns.DescriptorOf", [when_ 0 (.or [.and [isADocument (v n%"O"), .isA (v n%"P") .string, asks n%"IsASupportedPropertyName" [v n%"O", v n%"P"]],
    .and [.hasSlot (v n%"O") n%"Window", .is (v n%"P") (str u%"opener")]])]),
  (n%"IsNamedPropertyVisible", [when_ 0 (.and [isADocument (v n%"O"), asks n%"IsASupportedPropertyName" [v n%"O", v n%"P"],
    .or [.pred .hasOwnProperty [v n%"O", v n%"P"], .is (.field (v n%"O") n%"browsing context") null]])]),
  -- HTML says which elements a form and a window have by their names (§4.10.3, §7.2.2.3), and there are no steps for that yet. A name that no element has is none of them.
  (n%"IsASupportedPropertyName", [.if_ 0 (isOne (v n%"O") u%"HTMLFormElement") [
    when_ 0x0100 (.and [.isA (v n%"P") .string, someElementHas (v n%"O") (v n%"P")]), .return_ 0x0200 no] [],
    .if_ 1 (isOne (v n%"O") u%"Window") [
      when_ 0x0300 (.and [.isA (v n%"P") .string, someElementHas (.field (v n%"O") n%"associated Document") (v n%"P")]), .return_ 0x0400 no] []]),
  -- attributes
  (n%"EncodingParseAndSerializeAURL", [when_ 0 (.not (isWholeAddress (v n%"url")))]),
  -- Nobody can ask for the parts of it yet.
  (n%"SetTheUrlOfAHyperlink", [.set 0x0100 (.field (v n%"element") n%"url") (.lit (.enum n%"unknown")), .return_ 0x0200 unused]),
  (n%"TheValueAsAScalarValueString", [when_ 0 (.and [.isA (v n%"contentAttributeValue") .string,
    .exists_ n%"c" (.call n%"StringToCodePoints" [v n%"contentAttributeValue"]) (asks n%"IsASurrogate" [v n%"c"])])]),
  (n%"RulesForParsingFloatingPointNumberValues", [when_ 0 (hasOneOf (v n%"string") whitespace)]),
  (n%"SetAReflectedDouble", [when_ 0 (.and [.is (.field (v n%"thisObject") n%"local name") (str u%"progress"), .compare .lt (v n%"givenValue") (.lit (.math 0 1))])]),
  (n%"set HTMLScriptElement.referrerPolicy", [when_ 0 (.is (v n%"givenValue") (str u%"null"))]),
  (n%"attribute change steps of html", [when_ 0 (.and [.is (v n%"namespace") null, .not (.is (v n%"value") null), .is (v n%"oldValue") (v n%"value"),
    asks n%"IsTheNameOfAnEventHandlerContentAttribute" [v n%"element", v n%"localName"]])]),
  (n%"PrepareTheScriptElement", [when_ 0 (.and [asks n%"HasContentAttribute" [v n%"el", str u%"type"], hasOneOf (.call n%"AttributeValue" [v n%"el", str u%"type"]) whitespace])]),
  -- forms: Chromium and WebKit find the element that a label is for in a document only, WebKit says so of what can be edited, too, and the copy of a radio button that was unchecked by another one
  -- is checked in Firefox
  (n%"LabeledControl", [when_ 0 (.and [asks n%"HasContentAttribute" [v n%"label", str u%"for"], .not (asks n%"IsConnected" [v n%"label"])])]),
  (n%"IsALabelOf", [when_ 0 (.and [asks n%"IsAnHTMLElementNamed" [v n%"label", str u%"label"], .not (asks n%"IsConnected" [v n%"label"])])]),
  (n%"get ElementContentEditable.isContentEditable", [when_ 0 (.and [.not (asks n%"IsConnected" [v n%"thisObject"]),
    .or [asks n%"IsAnEditingHost" [v n%"thisObject"], asks n%"IsEditable" [v n%"thisObject"]]])]),
  (n%"cloning steps of html", [when_ 0 (.and [asks n%"IsAnHTMLElementNamed" [v n%"node", str u%"input"], .is (.field (v n%"node") n%"dirty checkedness flag") no,
    .not (.is (.field (v n%"node") n%"checkedness") (.call n%"HasContentAttribute" [v n%"node", str u%"checked"]))])]),
  -- markup
  (n%"SerializesAsVoid", [when_ 0 (.and [.hasSlot (v n%"node") n%"Element", .isOneOf (.field (v n%"node") n%"local name") (void.map str),
    .not (asks n%"HasNoItems" [.field (v n%"node") n%"children"])])]),
  (n%"TheTagNameToWrite", [when_ 0 (.and [.not (.is (.field (v n%"element") n%"namespace prefix") null), .isOneOf (.field (v n%"element") n%"namespace")
    [str u%"http://www.w3.org/1999/xhtml", str u%"http://www.w3.org/2000/svg", str u%"http://www.w3.org/1998/Math/MathML"]])]),
  (n%"TheStartTagWithoutItsEnd", [when_ 0 (.not (.is (.field (v n%"element") n%"is value") null))]),
  (n%"set Element.outerHTML", [when_ 0 (.and [.not (.is (.field (v n%"thisObject") n%"parent") null),
    .or [.is (v n%"givenValue") (str u%"null"), isText (.call n%"PreviousSibling" [v n%"thisObject"]), isText (.call n%"NextSibling" [v n%"thisObject"])]])]),
  -- *null* is the empty text here in browsers, and `[LegacyNullToEmptyString]` gets lost in the type (TrustedHTML or [LegacyNullToEmptyString] DOMString).
  (n%"set Element.innerHTML", [when_ 0 (.is (v n%"givenValue") (str u%"null"))]), (n%"set ShadowRoot.innerHTML", [when_ 0 (.is (v n%"givenValue") (str u%"null"))]),
  (n%"Element.getHTML", [when_ 0 (.not (asks n%"IsAnHTMLDocument" [.field (v n%"thisObject") n%"node document"]))]),
  (n%"ShadowRoot.getHTML", [when_ 0 (.not (asks n%"IsAnHTMLDocument" [.field (v n%"thisObject") n%"node document"]))]),
  (n%"InsertAProcessingInstruction", [stop 0]),
  -- `search` isn't one of the special elements in Chromium.
  (n%"IsInTheSpecialCategory", [when_ 0 (.and [.hasSlot (v n%"node") n%"Element", .is (.field (v n%"node") n%"local name") (str u%"search")])]),
  -- Chromium and WebKit have a parser of their own for short markup, which leaves a button in a button. By the text a select drops a field that comes into it, and all browsers keep it. In a template
  -- the children of `noscript` are elements in Chromium and WebKit, and WebKit takes a form in a form.
  (n%"TreeConstructionDispatcher", [.let_ 0x0100 n%"token" (.field (.call n%"TheParser" []) n%"token"),
    -- A form that ends while another element in it is open stays open for what follows by the text, and not in each browser.
    when_ 0x0101 (.and [asks n%"IsAnEndTagNamed" [v n%"token", .list [str u%"form"]], asks n%"HasAnElementOnTheStack" [.list [str u%"form"]],
      .not (asks n%"IsAnHTMLElementNamed" [.call n%"CurrentNode" [], str u%"form"])]),
    -- So is the body, when it ends in a select.
    when_ 0x0103 (.and [asks n%"IsAnEndTagNamed" [v n%"token", .list [str u%"html", str u%"body"]], asks n%"HasAnElementOnTheStack" [.list [str u%"select"]]]),
    -- A frameset in the place of a body that has something in it already is another document in each.
    when_ 0x0102 (.and [asks n%"IsAStartTagNamed" [v n%"token", .list [str u%"frameset"]], asks n%"HasAnElementOnTheStack" [.list [str u%"body"]]]),
    .if_ 0x0200 (.and [.not (.is (.field (.call n%"TheParser" []) n%"context element") null),
        asks n%"IsAStartTagNamed" [v n%"token", .list ([u%"button", u%"input", u%"noscript", u%"form"].map str)]]) [
      .let_ 0x020001 n%"name" (.field (v n%"token") n%"tag name"),
      .let_ 0x020002 n%"around" (.field (.field (.call n%"TheParser" []) n%"context element") n%"local name"),
      when_ 0x020003 (.or [.and [.is (v n%"name") (str u%"button"), asks n%"HasAnElementInScope" [.list [str u%"button"]]],
        .and [.is (v n%"name") (str u%"input"), .is (v n%"around") (str u%"select")],
        .and [.is (v n%"name") (str u%"noscript"), .is (v n%"around") (str u%"template")],
        .and [.is (v n%"name") (str u%"form"), .is (v n%"around") (str u%"template"), .not (.is (.field (.call n%"TheParser" []) n%"form element pointer") null)]])] []]),
  -- Firefox doesn't open the formatting again that was left open before for white space.
  (n%"ReconstructTheActiveFormattingElements", [.if_ 0 (.not (asks n%"HasNoItems" [.field (.call n%"TheParser" []) n%"list of active formatting elements"])) [
    when_ 0x0100 (.and [.isOneOf (.field (.call n%"TheParser" []) n%"token") (whitespace.map fun n => .lit (.codePoint n.toNat)),
      .not (asks n%"IsAMarkerOrOpen" [.prim .last [.field (.call n%"TheParser" []) n%"list of active formatting elements"]])])] []]),
  -- “When the user agent leaves the attribute name state …, the complete attribute's name must be compared to the other attributes on the same token” (HTML §13.2.5.33). lean-web has these steps,
  -- and the state doesn't call them yet.
  (n%"SwitchTo", [.if_ 0 (.and [.is (.field (.call n%"TheParser" []) n%"state") (.lit (.enum n%"attribute name state")), .not (.is (v n%"state") (.lit (.enum n%"attribute name state")))])
    [.perform 0x0100 (.call n%"LeaveTheAttributeNameState" [])] []]),
  -- events
  (n%"get Event.bubbles", [when_ 0 (.hasSlot (v n%"thisObject") n%"ErrorEvent")]),
  (n%"NotifyAboutRejectedPromises", [when_ 0 (.and [.not (asks n%"HasNoItems" [.field (v n%"global") n%"about-to-be-notified rejected promises list"]),
    .not (.is (.field (.field (v n%"global") n%"associated Document") n%"current document readiness") (str u%"complete"))])]),
  -- addresses: the version of Unicode, what stands behind `xn--`, how long a host can be, and a space or a star in it
  (n%"DomainParser", [when_ 0 (.or [.not (asks n%"IsAnASCIIString" [v n%"domain"]), hasOneOf (v n%"domain") (unitsOf u%" *"), .compare .gt (.prim .stringLength [v n%"domain"]) (.lit (.math 253 1)),
    .not (.is (.call n%"StringIndexOf" [.call n%"AsciiLowercase" [v n%"domain"], str u%"xn--", .lit (.math 0 1)]) (.lit (.enum n%"not-found")))])]),
  (n%"set URL.search", [when_ 0 (hasOneOf (v n%"givenValue") [9, 10, 13])]),
  (n%"BasicURLParser", [.if_ 0 (.isPresent (v n%"stateOverride")) [when_ 0x0100 (.or [.not (isOneOfTheFive (v n%"url")), hasOneOf (v n%"input") (unitsOf u%"|")])]
    [when_ 0x0200 (.not (asks isPlain.id [v n%"input"]))]]),
  -- WebKit takes a part of the path for the host when the new one is empty, and Firefox looks at all of a port.
  (n%"set URL.host", [when_ 0 (startsWith (v n%"givenValue") [u%"/", u%"\\", u%"?", u%"#"])]), (n%"set URL.hostname", [when_ 0 (startsWith (v n%"givenValue") [u%"/", u%"\\", u%"?", u%"#"])]),
  (n%"set URL.port", [when_ 0 (.and [.not (.is (v n%"givenValue") (str u%"")), .exists_ n%"c" (.call n%"StringToCodePoints" [v n%"givenValue"]) (.not (asks n%"IsAnASCIIDigit" [v n%"c"]))])]),
  (n%"set URL.protocol", [when_ 0 (startsWith (.call n%"AsciiLowercase" [v n%"givenValue"]) [u%"file"])]),
  -- clones: built-in objects, what an error has beside its message, and what a getter does to a collection meanwhile
  (n%"StructuredSerializeInternal", [when_ 0 (.and [.isA (v n%"value") .object, .or [.hasInternalMethod (v n%"value") BuiltIns.isBuiltIn,
    .and [.hasSlot (v n%"value") n%"ErrorData", .or [.pred .hasOwnProperty [v n%"value", str u%"cause"], .pred .hasOwnProperty [v n%"value", str u%"errors"]]],
    .and [.hasSlot (v n%"value") n%"MapData", .exists_ n%"e" (.field (v n%"value") n%"MapData") (.or [.isA (.field (v n%"e") n%"Key") .object, .isA (.field (v n%"e") n%"Value") .object])],
    .and [.hasSlot (v n%"value") n%"SetData", .exists_ n%"e" (.field (v n%"value") n%"SetData") (.isA (v n%"e") .object)]]])]),
  (n%"StructuredSerializeWithTransfer", [when_ 0 (.compare .gt (.prim .listLength [v n%"transferList"]) (.lit (.math 1 1)))]),
  -- Firefox doesn't look at the element itself.
  (n%"Node.lookupPrefix", [stop 0]), (n%"Node.lookupNamespaceURI", [stop 0]), (n%"Node.isDefaultNamespace", [stop 0])]

/-! ## Calls -/

/-- `Differences.ResultOfAnIterator ( _value_, _done_ )`: “CreateIteratorResultObject” for an iterator of Web IDL. Chromium and Firefox make `done` first, so the run stops for a script that lists
the keys of the result. -/
def resultOfAnIterator : Alg := operation n%"Differences.ResultOfAnIterator" [n%"value", n%"done"] ([
  .let_ 1 n%"result" (.call n%"CreateIteratorResultObject" [v n%"value", v n%"done"])] ++
  BuiltIns.setMethods 2 (v n%"result") [(BuiltIns.isBuiltIn, Page.dontKnow), (BuiltIns.showsMore, Page.dontKnow)] ++ [.return_ 3 (v n%"result")])

/-- `Differences.MustBeCallable ( _result_ )`: where a listener is an object, its `handleEvent` has to be a function. Chromium tells nobody of one that isn't. -/
def mustBeCallable : Alg := operation n%"Differences.MustBeCallable" [n%"result"] [
  .if_ 1 (.isA (v n%"result") (.completion .normal .any)) [when_ 0x0101 (.is (.call n%"IsCallable" [.field (v n%"result") n%"Value"]) no)] [],
  .return_ 2 unused]

/-- `Differences.CleanUp ( _settings_, _completion_ )`: “clean up after running script” behind a callback (HTML §8.1.4.4). If the callback threw, and left jobs, then by the texts these run before
the error is told, and in Chromium and Firefox after it. -/
def cleanUp : Alg := operation n%"Differences.CleanUp" [n%"settings", n%"completion"] [
  .assert 1 (.is (.apply (.field (v n%"settings") n%"realm execution context") []) (.prim .runningContext [])),
  .act 2 .removeContext [.apply (.field (v n%"settings") n%"realm execution context") []],
  .if_ 3 (asks n%"OnlyStepsOfATaskRun" []) [
    .if_ 0x0301 (.and [.isA (v n%"completion") (.completion .throw_ .any), .not (.is (.field (.field (.prim .agentRecord []) n%"event loop") n%"performing a microtask checkpoint") yes)])
      [when_ 0x030101 (asks n%"HasAMicrotask" [])] [],
    .perform 0x0302 (.call n%"PerformAMicrotaskCheckpoint" [])] [],
  .return_ 4 unused]

/-- The mark of a fragment that is made of several nodes, as `append(a, b)` makes one (DOM §4.2.6, convert nodes into a node). -/
def isOfSeveral : Name := n%"IsOfSeveral"
def markOfSeveral : Alg := operation n%"Differences.MarkOfSeveral" [n%"fragment"] (BuiltIns.setMethods 1 (v n%"fragment") [(isOfSeveral, Page.dontKnow)] ++ [.return_ 2 unused])

/-- `Differences.EnsureValidity ( _node_, _parent_, _child_, _childrenToExclude_ )`: “ensure pre-insert validity” for nodes that came together. By the text they have left their places when one
of them can't go to the new one, and in Chromium and WebKit all are where they were. -/
def ensureValidity : Alg := BuiltIns.completing n%"Differences.EnsureValidity" [n%"node", n%"parent", n%"child", n%"childrenToExclude"] [
  .let_ 1 n%"result" (.call n%"Completion" [.call n%"EnsurePreInsertValidity" [v n%"node", v n%"parent", v n%"child", v n%"childrenToExclude"]]),
  when_ 2 (.and [.isA (v n%"result") (.completion .throw_ .any), .or [.hasInternalMethod (v n%"node") isOfSeveral, .hasInternalMethod (v n%"parent") isOfSeveral,
    .and [.hasSlot (v n%"node") n%"DocumentFragment", .not (asks n%"HasNoItems" [.field (v n%"node") n%"children"])]]]),
  .return_ 3 (.returnIfAbrupt (v n%"result"))]

/-- The mark of an object whose prototype isn't the same in all browsers: in Chromium a `NodeRange` is between `Range` and `AbstractRange`. -/
def hasAnotherAbove : Name := n%"HasAnotherAbove"
def withAnotherAbove : List Utf16 := [u%"Range", u%"StaticRange"]

/-- `Differences.PrototypeOf ( _O_ )`: for a script that asks for the prototype of an object. -/
def prototypeOf : Alg := BuiltIns.completing n%"Differences.PrototypeOf" [n%"O"] [
  when_ 1 (.hasInternalMethod (v n%"O") hasAnotherAbove),
  .return_ 2 (.returnIfAbrupt (.internalMethod (v n%"O") n%"GetPrototypeOf" []))]

/-- What an algorithm does in the place of some steps. Where an object has indices or names by its interface, and no steps say which, the run stops: `SupportedPropertyIndicesOf` would answer
that there are none. -/
def changes : List (Name × List BuiltIns.Change) :=
  let asksAbove : BuiltIns.Change := .method n%"GetPrototypeOf" prototypeOf.id
  let asHTML : BuiltIns.Change := .call n%"CreateADocument" createAnHTMLDocument.id
  let ordered : BuiltIns.Change := .call n%"CreateIteratorResultObject" resultOfAnIterator.id
  let cleansUp : BuiltIns.Change := .call n%"CleanUpAfterRunningScript" cleanUp.id [v n%"completion"]
  let valid : BuiltIns.Change := .call n%"EnsurePreInsertValidity" ensureValidity.id
  [(n%"ConvertNodesIntoANode", [.after n%"fragment" (.call markOfSeveral.id [v n%"fragment"])]), (n%"PreInsert", [valid]), (n%"ReplaceInDom", [valid]), (n%"ParentNode.replaceChildren", [valid]),
    (n%"DOMImplementation.createHTMLDocument", [asHTML]), (n%"AppropriateTemplateContentsOwnerDocument", [asHTML]), (n%"CreateADocumentForAFragment", [asHTML]),
    (n%"SupportedPropertyIndicesOf", [.stopsBefore 2 always]), (n%"SupportedPropertyNamesOf", [.stopsBefore 2 always]),
    (n%"IteratorResult", [ordered]), (n%"TheNextStepsOfAnIterator", [ordered]), (n%"CreateAPlatformObject", [.after n%"targetRealm" (.call Page.dontKnow.id [])]),
    (n%"CallAUserObjectsOperation", [cleansUp, .after n%"getResult" (.call mustBeCallable.id [v n%"getResult"])]), (n%"InvokeACallbackFunction", [cleansUp]),
    (n%"%Object.getPrototypeOf%", [asksAbove]), (n%"%Reflect.getPrototypeOf%", [asksAbove]), (n%"%get Object.prototype.__proto__%", [asksAbove])]

/-- An algorithm with some steps before its own. -/
def before (steps : List Notation.Step) (a : Alg) : Alg := match a.body with
  | .steps own => { a with body := .steps (steps ++ own) }
  | _ => a

/-- The texts' program, as far as browsers do what it says. -/
def asFarAsKnown (P : Notation.Program) : Notation.Program :=
  let P := BuiltIns.changed changes P
  { P with algs := steps.foldl (fun algs (id, ss) => algs.modify (before ss) id) P.algs }

def algs : List Alg := [isPlain, markOfSeveral, ensureValidity, createAnHTMLDocument, resultOfAnIterator, mustBeCallable, cleanUp, prototypeOf]

end Facts.Differences
