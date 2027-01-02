import EcmaEngine.Model
import Facts.Escape
import Facts.Operation
import Facts.Source

/-!
# What React DOM 19.3.1 writes for a tree

`html` is the text that `renderToString` returns for a tree of elements. Beside each rule stands where React has it: the line in `react-dom-server-legacy.browser.production.js` of
version 19.3.1, as npm has it. `Tree.isDescribed` says which trees are spoken of. Of any other one nothing is said here.

A tree that is too deep for the stack of an engine is another matter. There React leaves out elements and throws no error: in Node 26 that happens in a new process from some 350 elements
on that are in each other. `html` has all of them. So whoever says that React returns `html t` has to say how deep `t` is.

`lake exe react-dom-check` holds this against React itself with random trees, to find mistakes before anything is proved (spec 031 FR7).
-/

namespace ReactDom

open EcmaEngine

/-- A String of JavaScript: code units of UTF-16. -/
abbrev Units := List Nat

instance : Coe String Units := ⟨Facts.Source.ofString⟩

/-! ## Trees -/

/-- What an element can have under the name of an attribute. -/
inductive Value where
  /-- *null* or *undefined* -/
  | nothing
  | bool (b : Bool)
  | text (s : Units)
  | number (x : Binary64)
  /-- a function, such as an event handler, or a Symbol -/
  | code

/-- What React can render. -/
inductive Tree where
  /-- *null* or *undefined* -/
  | nothing
  /-- *true* or *false*, which show nothing either. But `<br>{false}</br>` is an error, and `<br>{null}</br>` is none. -/
  | bool (b : Bool)
  | text (s : Units)
  | number (x : Binary64)
  /-- `<tag name={value}…>{content}</tag>`. A key makes no difference to what is written. -/
  | element (tag : Units) (key : Option Units) (attributes : List (Units × Value)) (content : Tree)
  /-- `<>{content}</>` -/
  | fragment (key : Option Units) (content : Tree)
  /-- an Array -/
  | list (items : List Tree)
deriving Inhabited

/-! ## Texts -/

/-- The text of a Number, as `"" + x` has it. -/
def numberText (x : Binary64) : Units := Facts.numberUnits (M := EcmaEngine.model .v8) x

/-- `escapeTextForBrowser`, line 237: `&quot;`, `&amp;`, `&#x27;`, `&lt;` and `&gt;` stand in the place of five characters. -/
def escape (s : Units) : Units := Facts.escapeUnits s

def isUpper (u : Nat) : Bool := 0x41 ≤ u && u ≤ 0x5A
def isLower (u : Nat) : Bool := 0x61 ≤ u && u ≤ 0x7A
def isDigit (u : Nat) : Bool := 0x30 ≤ u && u ≤ 0x39

/-- A letter from A to Z as the small one. -/
def small (u : Nat) : Nat := if isUpper u then u + 32 else u

/-! ## Attributes -/

/-- What follows the letters of `javascript:` in a text, when a line break or a tab can stand behind each of them. -/
def isScriptFrom : Units → Units → Bool
  | [], _ => true
  | _ :: _, [] => false
  | l :: ls, u :: us => if small u == l then isScriptFrom ls (us.dropWhile fun u => u == 0x0D || u == 0x0A || u == 0x09) else false

/-- `isJavaScriptProtocol`, line 280: whether a URL would run a script. -/
def isScript (url : Units) : Bool := isScriptFrom "javascript:" (url.dropWhile (· ≤ 0x20))

/-- `sanitizeURL`, line 282 -/
def safeUrl (url : Units) : Units :=
  if isScript url then "javascript:throw new Error('React has blocked a javascript: URL as a security precaution.')" else url

/-- ` name="text"` -/
def written (name s : Units) : Units := (" " : Units) ++ name ++ ("=\"" : Units) ++ escape s ++ ("\"" : Units)

/-- The text of a value that an attribute can have, when it can be a text. -/
def Value.text? : Value → Option Units
  | .text s => some s
  | .number x => some (numberText x)
  | _ => none

/-- The same, where a Boolean counts as a text, too. -/
def Value.anyText? : Value → Option Units
  | .bool b => some (if b then "true" else "false")
  | v => v.text?

/-- Whether it's the empty text. -/
def Value.isEmpty : Value → Bool
  | .text [] => true
  | _ => false

/-- Whether it's nothing, a Number, or a function or a Symbol. -/
def Value.isNumeric : Value → Bool
  | .nothing | .number _ | .code => true
  | _ => false

def Value.isCode : Value → Bool
  | .code => true
  | _ => false

/-- Whether `if (value)` says yes. -/
def Value.isTrue : Value → Bool
  | .bool b => b
  | .text s => !s.isEmpty
  | .number x => !(x == .nan || x == .zero false || x == .zero true)
  | .code => true
  | .nothing => false

def isOneOf (name : Units) (names : List String) : Bool := names.any fun n => name == (n : Units)

/-- The names of attributes that React writes in another way, line 155. -/
def aliases : List (String × String) := [
  ("acceptCharset", "accept-charset"), ("htmlFor", "for"), ("httpEquiv", "http-equiv"), ("crossOrigin", "crossorigin"), ("accentHeight", "accent-height"),
  ("alignmentBaseline", "alignment-baseline"), ("arabicForm", "arabic-form"), ("baselineShift", "baseline-shift"), ("capHeight", "cap-height"), ("clipPath", "clip-path"),
  ("clipRule", "clip-rule"), ("colorInterpolation", "color-interpolation"), ("colorInterpolationFilters", "color-interpolation-filters"), ("colorProfile", "color-profile"),
  ("colorRendering", "color-rendering"), ("dominantBaseline", "dominant-baseline"), ("enableBackground", "enable-background"), ("fillOpacity", "fill-opacity"),
  ("fillRule", "fill-rule"), ("floodColor", "flood-color"), ("floodOpacity", "flood-opacity"), ("fontFamily", "font-family"), ("fontSize", "font-size"),
  ("fontSizeAdjust", "font-size-adjust"), ("fontStretch", "font-stretch"), ("fontStyle", "font-style"), ("fontVariant", "font-variant"), ("fontWeight", "font-weight"),
  ("glyphName", "glyph-name"), ("glyphOrientationHorizontal", "glyph-orientation-horizontal"), ("glyphOrientationVertical", "glyph-orientation-vertical"),
  ("horizAdvX", "horiz-adv-x"), ("horizOriginX", "horiz-origin-x"), ("imageRendering", "image-rendering"), ("letterSpacing", "letter-spacing"),
  ("lightingColor", "lighting-color"), ("markerEnd", "marker-end"), ("markerMid", "marker-mid"), ("markerStart", "marker-start"), ("maskType", "mask-type"),
  ("overlinePosition", "overline-position"), ("overlineThickness", "overline-thickness"), ("paintOrder", "paint-order"), ("panose-1", "panose-1"),
  ("pointerEvents", "pointer-events"), ("renderingIntent", "rendering-intent"), ("shapeRendering", "shape-rendering"), ("stopColor", "stop-color"),
  ("stopOpacity", "stop-opacity"), ("strikethroughPosition", "strikethrough-position"), ("strikethroughThickness", "strikethrough-thickness"),
  ("strokeDasharray", "stroke-dasharray"), ("strokeDashoffset", "stroke-dashoffset"), ("strokeLinecap", "stroke-linecap"), ("strokeLinejoin", "stroke-linejoin"),
  ("strokeMiterlimit", "stroke-miterlimit"), ("strokeOpacity", "stroke-opacity"), ("strokeWidth", "stroke-width"), ("textAnchor", "text-anchor"),
  ("textDecoration", "text-decoration"), ("textRendering", "text-rendering"), ("transformOrigin", "transform-origin"), ("underlinePosition", "underline-position"),
  ("underlineThickness", "underline-thickness"), ("unicodeBidi", "unicode-bidi"), ("unicodeRange", "unicode-range"), ("unitsPerEm", "units-per-em"),
  ("vAlphabetic", "v-alphabetic"), ("vHanging", "v-hanging"), ("vIdeographic", "v-ideographic"), ("vMathematical", "v-mathematical"), ("vectorEffect", "vector-effect"),
  ("vertAdvY", "vert-adv-y"), ("vertOriginX", "vert-origin-x"), ("vertOriginY", "vert-origin-y"), ("wordSpacing", "word-spacing"), ("writingMode", "writing-mode"),
  ("xmlnsXlink", "xmlns:xlink"), ("xHeight", "x-height")]

def aliasOf (name : Units) : Units := ((aliases.find? fun a => name == (a.1 : Units)).map fun a => (a.2 : Units)).getD name

/-- The code units that a name can begin with, line 137. -/
def beginsName (u : Nat) : Bool := u == 0x3A || isUpper u || u == 0x5F || isLower u ||
  [(0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0x2FF), (0x370, 0x37D), (0x37F, 0x1FFF), (0x200C, 0x200D), (0x2070, 0x218F), (0x2C00, 0x2FEF), (0x3001, 0xD7FF), (0xF900, 0xFDCF),
    (0xFDF0, 0xFFFD)].any fun (a, b) => a ≤ u && u ≤ b

/-- And those that it can go on with. -/
def continuesName (u : Nat) : Bool := beginsName u || u == 0x2D || u == 0x2E || isDigit u || u == 0xB7 || (0x300 ≤ u && u ≤ 0x36F) || (0x203F ≤ u && u ≤ 0x2040)

/-- `isAttributeNameSafe`, line 141 -/
def isSafeName : Units → Bool
  | [] => false
  | u :: us => beginsName u && us.all continuesName

/-- Whether a name begins with `on`, as that of an event handler does, and has more letters, line 732. -/
def isOfHandler : Units → Bool
  | o :: n :: _ :: _ => small o == 0x6F && small n == 0x6E
  | _ => false

/-- The names of attributes that are written as they are, with a text, line 589. -/
def plainNames : List String := ["dir", "role", "viewBox", "width", "height"]
/-- Names of URLs: the first two aren't written when they are empty, line 599. -/
def sources : List String := ["src", "href"]
def urls : List String := ["src", "href", "action", "formAction"]
/-- Names that are never written, line 614. -/
def unwritten : List String := ["defaultValue", "defaultChecked", "innerHTML", "suppressContentEditableWarning", "suppressHydrationWarning", "ref"]
/-- Names that are written in small letters and without a value, line 621. -/
def smallFlags : List String := ["autoFocus", "multiple", "muted"]
/-- Names for which `true` and `false` are texts, line 636. -/
def withBooleans : List String := ["contentEditable", "spellCheck", "draggable", "value", "autoReverse", "externalResourcesRequired", "focusable", "preserveAlpha"]
/-- Names that are written without a value, or not at all, line 648. -/
def flags : List String := ["inert", "allowFullScreen", "async", "autoPlay", "controls", "credentialless", "default", "defer", "disabled", "disablePictureInPicture", "disableRemotePlayback",
  "formNoValidate", "hidden", "loop", "noModule", "noValidate", "open", "playsInline", "readOnly", "required", "reversed", "scoped", "seamless", "itemScope"]
/-- Names that can be either, line 677. -/
def flagsOrTexts : List String := ["capture", "download"]
/-- Names of Numbers from 1 on, line 687. -/
def positives : List String := ["cols", "rows", "size", "span"]
/-- Names of Numbers, line 697. -/
def numbers : List String := ["rowSpan", "start"]
/-- The beginnings of names for which `true` and `false` are texts, line 740. -/
def dataOrAria : List String := ["data-", "aria-"]

/-- The names that only get another one, each in a `case` of its own, line 583 and 704. -/
def renamed : List (String × String) := [("className", "class"), ("tabIndex", "tabindex"), ("xlinkActuate", "xlink:actuate"), ("xlinkArcrole", "xlink:arcrole"), ("xlinkRole", "xlink:role"),
  ("xlinkShow", "xlink:show"), ("xlinkTitle", "xlink:title"), ("xlinkType", "xlink:type"), ("xmlBase", "xml:base"), ("xmlLang", "xml:lang"), ("xmlSpace", "xml:space")]

/-- An attribute with a text, if there is one. -/
def writtenIf (name : Units) : Option Units → Units
  | some s => written name s
  | none => []

/-- An attribute without a value, when the property says yes. -/
def flagText (name : Units) (value : Value) : Units := if value.isTrue && !value.isCode then written name [] else []

/-- `pushAttribute`, line 581: what is written for one property of an element that isn't *null* or *undefined*. -/
def givenText (name : Units) (value : Value) : Units :=
  match renamed.find? fun a => name == (a.1 : Units) with
  | some a => writtenIf a.2 value.text?
  | none =>
  if isOneOf name plainNames then writtenIf name value.text?
  else if isOneOf name sources && value.isEmpty then []
  else if isOneOf name urls then writtenIf name (value.text?.map safeUrl)
  else if isOneOf name unwritten then []
  else if isOneOf name smallFlags then flagText (name.map small) value
  else if name == ("xlinkHref" : Units) then writtenIf "xlink:href" (value.text?.map safeUrl)
  else if isOneOf name withBooleans then writtenIf name value.anyText?
  else if isOneOf name flags then flagText name value
  else if isOneOf name flagsOrTexts then (match value with | .bool _ => flagText name value | _ => writtenIf name value.text?)
  else if isOneOf name positives then (match value with | .number x => if x == .nan || Binary64.lt x (.ofRat 1) then [] else writtenIf name value.text? | _ => [])
  else if isOneOf name numbers then (match value with | .number x => if x == .nan then [] else writtenIf name value.text? | _ => [])
  else if isOfHandler name then []
  else
    let name := aliasOf name
    if !isSafeName name then []
    else if isOneOf ((name.map small).take 5) dataOrAria then writtenIf name value.anyText?
    else writtenIf name value.text?

/-- What is written for one property of an element. -/
def attributeText (name : Units) : Value → Units
  | .nothing => []
  | value => givenText name value

/-- Line 982: an empty `href` stays on a link, and nowhere else. -/
def attributeOf (tag name : Units) (value : Value) : Units :=
  match value with
  | .text [] => if tag == ("a" : Units) && name == ("href" : Units) then written name [] else attributeText name value
  | _ => attributeText name value

/-! ## Elements -/

/-- Elements that have no content and no end, line 1861 and 4548. -/
def voidTags : List String := ["base", "area", "br", "col", "embed", "hr", "keygen", "param", "source", "track", "wbr"]

/-- Whether a text begins with a line break. -/
def beginsWithLine : Tree → Bool
  | .text (u :: _) => u == 0x0A
  | _ => false

/-- What a button says to the form around it. -/
def ofForm : List String := ["name", "formAction", "formEncType", "formMethod", "formTarget"]

/-- The properties of an element in the order in which they are written. Of a button those for its form come last, lines 1213 and 574. -/
def ordered {α : Type} (tag : Units) (properties : List (Units × α)) : List (Units × α) :=
  if tag == ("button" : Units) then properties.filter (!isOneOf ·.1 ofForm) ++ ofForm.flatMap fun (name : String) => properties.filter (·.1 == (name : Units)) else properties

mutual
/-- What a tree adds to the text, and whether that ends with a text. `afterText` says whether what was before it did. -/
def piece (afterText : Bool) : Tree → Units × Bool
  | .nothing | .bool _ => ([], afterText)
  | .text s => textPiece afterText s
  | .number x => textPiece afterText (numberText x)
  | .fragment _ content => piece afterText content
  | .list items => pieces afterText items
  | .element tag _ attributes content =>
    let start : Units := ("<" : Units) ++ tag ++ (ordered tag attributes).flatMap fun a => attributeOf tag a.1 a.2
    if isOneOf tag voidTags then (start ++ ("/>" : Units), false)
    else
      -- line 1764: the parser takes the first line break away
      let line : Units := if isOneOf tag ["pre", "listing"] && beginsWithLine content then "\n" else []
      (start ++ (">" : Units) ++ line ++ (piece false content).1 ++ ("</" : Units) ++ tag ++ (">" : Units), false)
/-- `pushTextInstance`, line 2951: a comment stands between two texts, so that they stay two. -/
def textPiece (afterText : Bool) (s : Units) : Units × Bool :=
  if s.isEmpty then ([], afterText) else ((if afterText then ("<!-- -->" : Units) else []) ++ escape s, true)
def pieces (afterText : Bool) : List Tree → Units × Bool
  | [] => ([], afterText)
  | t :: ts =>
    let first := piece afterText t
    let rest := pieces first.2 ts
    (first.1 ++ rest.1, rest.2)
end

/-- The text that `renderToString` returns for a tree. -/
def html (t : Tree) : Units := (piece false t).1

/-! ## Which trees are spoken of -/

/-- `VALID_TAG_REGEX`, line 937: React throws an error for any other tag. -/
def isValidTag : Units → Bool
  | [] => false
  | u :: us => (isUpper u || isLower u) && us.all fun u => isUpper u || isLower u || isDigit u || u == 0x3A || u == 0x5F || u == 0x2E || u == 0x2D

/-- Tags that React treats in a way that isn't described yet: what belongs into the head, what loads something, and what a form keeps. -/
def notYet : List String := ["title", "link", "script", "style", "meta", "img", "html", "head", "body", "select", "option", "textarea", "input", "form", "object",
  "menuitem", "noscript", "svg", "math", "foreignObject", "picture"]

/-- No custom element either: React writes their attributes as they are, line 1946. -/
def isPlainTag (tag : Units) : Bool := isValidTag tag && !isOneOf tag notYet && !tag.contains 0x2D

/-- What isn't described yet of attributes: an object as the value of `style`, a text where React wants a number, and what stands for the content. -/
def isPlainAttribute (name : Units) (value : Value) : Bool :=
  name != ("children" : Units) && name != ("dangerouslySetInnerHTML" : Units) && name != ("style" : Units) &&
    (!isOneOf name (positives ++ numbers) || value.isNumeric)

/-- A function that runs when the form around a button is sent. React writes a script for it (line 561), which isn't described. -/
def isCalled (tag name : Units) (value : Value) : Bool := tag == ("button" : Units) && name == ("formAction" : Units) && value.isCode

mutual
/-- Whether `html` speaks of a tree: of one without the tags and attributes that are missing here. An element without an end has no content, or *null* or *undefined* (line 815). -/
def Tree.isDescribed : Tree → Bool
  | .nothing | .bool _ | .text _ | .number _ => true
  | .fragment _ content => content.isDescribed
  | .list items => areDescribed items
  | .element tag _ attributes content => isPlainTag tag && attributes.all (fun a => isPlainAttribute a.1 a.2 && !isCalled tag a.1 a.2) && decide (attributes.map (·.1)).Nodup &&
    (!isOneOf tag voidTags || content matches .nothing) && content.isDescribed
def areDescribed : List Tree → Bool
  | [] => true
  | t :: ts => t.isDescribed && areDescribed ts
end

end ReactDom
