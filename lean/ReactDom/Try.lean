import Facts.Syntax.Random
import ReactDom.Html

/-!
# The description beside React itself

`html` says what React writes. Before anything is proved of it, it is held against React with random trees, which finds mistakes in it and shows nothing more (spec 031 FR7). A tree is made
here and written as JSON, `tests/react-dom/render.js` gives it to React, and this compares the two texts.
-/

namespace ReactDom.Try

open EcmaEngine Facts.Syntax.Random

/-- The file of React that the description speaks of. -/
def sha256 : String := "a470866a7a27a7f4fa69ef04e9bfdea0514fc9defdcc48bda43516b9ae2dfadd"

/-! ## Trees as JSON -/

/-- A text with nothing but plain letters in it, as `render.js` writes it. -/
def plain (s : Units) : String := s.foldl (init := "") fun out u =>
  if 0x20 ≤ u && u ≤ 0x7E && u != 0x22 && u != 0x5C then out.push (Char.ofNat u) else
    let digits := Nat.toDigits 16 u
    out ++ "\\u" ++ String.ofList (List.replicate (4 - digits.length) '0' ++ digits)

def quoted (s : Units) : String := "\"" ++ plain s ++ "\""

def listed (ss : List String) : String := "[" ++ ",".intercalate ss ++ "]"

/-- `which` says which of the values that React leaves out this is: *null*, *undefined*, *true* or *false*. -/
def valueJson (which : Nat) : Value → String
  | .nothing => listed ["\"n\"", toString (which % 2)]
  | .bool b => listed ["\"b\"", toString b]
  | .text s => listed ["\"t\"", quoted s]
  | .number x => listed ["\"x\"", quoted (numberText x)]
  | .code => listed ["\"c\"", toString (which % 2)]

partial def treeJson : Tree → String
  | .nothing => "[\"u\"]"
  | .bool b => valueJson 0 (.bool b)
  | .text s => valueJson 0 (.text s)
  | .number x => valueJson 0 (.number x)
  | .fragment key content => listed ["\"f\"", (key.map quoted).getD "null", treeJson content]
  | .list items => listed ["\"l\"", listed (items.map treeJson)]
  | .element tag key attributes content =>
    listed ["\"e\"", quoted tag, (key.map quoted).getD "null", listed (attributes.zipIdx.map fun (a, i) => listed [quoted a.1, valueJson i a.2]), treeJson content]

/-! ## Random trees -/

def texts : List Units := ["", "a", "Hello", "a & b", "<b>", "\"quoted\"", "it's", "\n", "\nfirst line", " ", "é", "😀", "0", "&amp;", "-->", "</div>", [0xD800], [0xDC00, 0x41], [0]]

def urls : List Units := ["/", "https://a.b/?c=d&e=f", "javascript:alert(1)", " \u0001JaVa\tScript\n:x", "java script:", "javascript", "data:,", ""]

/-- Half a text of the list, or some units that nobody thought of. -/
def someText : Gen Units := do
  if ← flag then oneOf texts else listOf 0 4 do
    if ← flag then return 0x20 + (← below 0x5F) else return ← below 0x10000

def someNumber : Gen Binary64 := do
  match ← below 8 with
  | 0 => oneOf [.nan, .inf false, .inf true, .zero true, .zero false]
  | 1 => return .ofRat (mkRat (← below 1000000007) (← oneOf [1, 10, 1000, 7, 1000000000]))
  | 2 => return .ofRat (- mkRat (← below 1000) (← oneOf [1, 4, 100]))
  | 3 => return .ofRat ((← below 1000) * 10 ^ (← below 30) : Nat)
  | _ => return .ofRat (← below 100 : Nat)

def tags : List Units := ["div", "span", "p", "a", "b", "ul", "li", "pre", "listing", "br", "hr", "area", "col", "wbr", "table", "tbody", "tr", "td", "h1", "g", "path", "label", "video",
  "custom", "Main", "x:y", "x_y", "x.y", "a1"]

def names : List Units := (["className", "id", "tabIndex", "dir", "role", "viewBox", "width", "height", "src", "href", "action", "formAction", "defaultValue", "defaultChecked", "innerHTML",
  "suppressContentEditableWarning", "suppressHydrationWarning", "ref", "autoFocus", "multiple", "muted", "xlinkHref", "contentEditable", "spellCheck", "draggable", "value", "autoReverse",
  "externalResourcesRequired", "focusable", "preserveAlpha", "inert", "allowFullScreen", "async", "autoPlay", "controls", "credentialless", "default", "defer", "disabled",
  "disablePictureInPicture", "disableRemotePlayback", "formNoValidate", "hidden", "loop", "noModule", "noValidate", "open", "playsInline", "readOnly", "required", "reversed", "scoped",
  "seamless", "itemScope", "capture", "download", "cols", "rows", "size", "span", "rowSpan", "start", "xlinkActuate", "xlinkArcrole", "xlinkRole", "xlinkShow", "xlinkTitle", "xlinkType",
  "xmlBase", "xmlLang", "xmlSpace", "onClick", "onclick", "ON", "on", "onX", "Only", "one", "title", "lang", "data-x", "DATA-X", "aria-label", "Aria-Hidden", "data", "aria", "checked",
  "itemProp", "a b", "é", "×", "x-y", "1a", "", "a.b", "a:b", "_", "-a", "constructor", "toString", "hasOwnProperty", "nonce", "alt"] ++ aliases.map (·.1) ++ aliases.map (·.2)).map fun (s : String) => (s : Units)

def someValue (name : Units) : Gen Value := do
  if isOneOf name ["src", "href", "action", "formAction", "xlinkHref"] && (← flag) then return .text (← oneOf urls)
  match ← below 8 with
  | 0 => return .nothing
  | 1 => return .bool (← flag)
  | 2 => return .code
  | 3 | 4 => return .number (← someNumber)
  | _ => return .text (← someText)

/-- Attributes with other names each, that are all described. -/
def someAttributes : Gen (List (Units × Value)) := do
  let mut out := []
  for _ in [0:← below 4] do
    let name ← if (← below 20) == 0 then someText else oneOf names
    let value ← someValue name
    if isPlainAttribute name value && !name.contains 0xD800 && name != ("__proto__" : Units) && name != ("key" : Units) && !out.any (·.1 == name) then out := out ++ [(name, value)]
  return out

/-- React hands the properties over in the order in which an object has them, and there those come first whose name is an index. They are no names of attributes. -/
partial def someTree (depth : Nat) : Gen Tree := do
  let key : Gen (Option Units) := do if (← below 4) == 0 then return some (← someText) else return none
  if depth == 0 then
    match ← below 6 with
    | 0 => return .nothing
    | 5 => return .bool (← flag)
    | 1 => return .number (← someNumber)
    | _ => return .text (← someText)
  match ← below 10 with
  | 0 => return ← someTree 0
  | 1 => return .fragment (← key) (← someTree (depth - 1))
  | 2 | 3 | 4 => return .list (← listOf 0 4 (someTree (depth - 1)))
  | _ =>
    let tag ← oneOf tags
    let content ← if isOneOf tag voidTags && (← below 8) != 0 then pure .nothing else someTree (depth - 1)
    return .element tag (← key) (← someAttributes) content

/-! ## The comparison -/

/-- How many nodes a tree has, to show the smallest one that is wrong. -/
partial def sizeOf : Tree → Nat
  | .fragment _ content => 1 + sizeOf content
  | .list items => 1 + (items.map sizeOf).sum
  | .element _ _ attributes content => 1 + attributes.length + sizeOf content
  | _ => 1

/-- Makes `count` trees and says how many of them React writes as `html` says. -/
def check (folder script : String) (count seed : Nat) : IO UInt32 := do
  let trees := ((List.range count).mapM fun i => someTree (i % 6) : Gen (List Tree)).run (UInt64.ofNat (2 * seed + 1)) |>.1
  let trees := trees.filter (·.isDescribed)
  let node ← IO.Process.spawn { cmd := "node", args := #[script, folder], stdin := .piped, stdout := .piped }
  let (input, node) ← node.takeStdin
  let output ← IO.asTask node.stdout.readToEnd
  input.putStr ("\n".intercalate (trees.map treeJson) ++ "\n")
  input.flush
  let node := node
  drop input
  let text ← IO.ofExcept (← IO.wait output)
  let code ← node.wait
  let lines := text.splitOn "\n"
  if code != 0 || lines.head? != some sha256 then IO.eprintln s!"React's file in {folder} isn't the one of 19.3.1"; return 2
  let wrong := (trees.zip lines.tail).filter fun (t, got) => plain (html t) != got
  let sorted := wrong.mergeSort fun a b => sizeOf a.1 ≤ sizeOf b.1
  for (t, got) in sorted.take 5 do
    IO.println s!"{treeJson t}\n  React: {got}\n  html:  {plain (html t)}"
  IO.println s!"{trees.length - wrong.length} of {trees.length} trees are the same"
  return if wrong.isEmpty && lines.length == trees.length + 2 then 0 else 1
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

end ReactDom.Try
