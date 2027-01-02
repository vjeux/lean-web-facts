import Facts.Syntax.Random
import ReactDom.Client.Root
import ReactDom.Dom
import ReactDom.Right

/-!
# The description beside React itself

`html` says what React writes on a server, and `Page.nodes` what it puts on a page. Before anything is proved of them, they are held against React with random trees, which finds mistakes in them and shows
nothing more (spec 031 FR7). A tree is made here and written as JSON, `tests/react-dom/render.js` or `page.js` gives it to React, and this compares the two texts.
-/

namespace ReactDom.Try

open EcmaEngine Facts.Syntax.Random

/-- The files of React that the descriptions speak of. -/
def server : String := "a470866a7a27a7f4fa69ef04e9bfdea0514fc9defdcc48bda43516b9ae2dfadd"
def client : String := "a319b413b7a19ee34422d9a12a8e7afd003c07846716d278ba1a0898e8cb6251"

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

/-- Nodes as `page.js` writes them. -/
partial def nodeText : Page.Node → String
  | .text data => quoted data
  | .element tag attributes children =>
    let of := attributes.map fun a => " " ++ (a.space.map fun s => "{" ++ s ++ "}").getD "" ++ s!"{plain a.name}={quoted a.value}"
    s!"<{plain tag}{String.join of}>[{",".intercalate (children.map nodeText)}]"

def nodesText (ns : List Page.Node) : String := ",".intercalate (ns.map nodeText)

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
  "button", "custom", "Main", "x:y", "x_y", "x.y", "a1"]

def names : List Units := (["className", "id", "tabIndex", "dir", "role", "viewBox", "width", "height", "src", "href", "action", "formAction", "defaultValue", "defaultChecked", "innerHTML",
  "suppressContentEditableWarning", "suppressHydrationWarning", "ref", "autoFocus", "multiple", "muted", "xlinkHref", "contentEditable", "spellCheck", "draggable", "value", "autoReverse",
  "externalResourcesRequired", "focusable", "preserveAlpha", "inert", "allowFullScreen", "async", "autoPlay", "controls", "credentialless", "default", "defer", "disabled",
  "disablePictureInPicture", "disableRemotePlayback", "formNoValidate", "hidden", "loop", "noModule", "noValidate", "open", "playsInline", "readOnly", "required", "reversed", "scoped",
  "seamless", "itemScope", "capture", "download", "cols", "rows", "size", "span", "rowSpan", "start", "xlinkActuate", "xlinkArcrole", "xlinkRole", "xlinkShow", "xlinkTitle", "xlinkType",
  "xmlBase", "xmlLang", "xmlSpace", "onClick", "onclick", "ON", "on", "onX", "Only", "one", "title", "lang", "data-x", "DATA-X", "aria-label", "Aria-Hidden", "data", "aria", "checked",
  "itemProp", "a b", "é", "×", "x-y", "1a", "", "a.b", "a:b", "_", "-a", "constructor", "toString", "hasOwnProperty", "nonce", "alt", "popover", "innerText", "textContent", "is"] ++ aliases.map (·.1) ++ aliases.map (·.2)).map fun (s : String) => (s : Units)

def someValue (name : Units) : Gen Value := do
  if isOneOf name ["src", "href", "action", "formAction", "xlinkHref"] && (← flag) then return .text (← oneOf urls)
  match ← below 8 with
  | 0 => return .nothing
  | 1 => return .bool (← flag)
  | 2 => return .code
  | 3 | 4 => return .number (← someNumber)
  | _ => return .text (← someText)

/-- Names that set the same attribute. -/
def together : List (List Units) := [["className", "class", "CLASS"], ["tabIndex", "tabindex"], ["htmlFor", "for", "For"], ["href", "HREF"], ["xlinkHref", "xlink:href"], ["xmlLang", "xml:lang", "XML:lang"],
  ["hidden", "HIDDEN"], ["strokeWidth", "stroke-width"], ["download", "Download"]]

/-- Attributes with other names each, that are all described. In one of four elements some of them are for the same attribute. -/
def someAttributes (tag : Units) : Gen (List (Units × Value)) := do
  let same ← if (← below 4) == 0 then some <$> oneOf together else pure none
  let mut out := []
  for i in [0:← below 4] do
    let name : Units ← if i == 0 && tag == ("a" : Units) && (← flag) then pure ("href" : Units) else if tag == ("button" : Units) && (← flag) then oneOf (ofForm.map fun (s : String) => (s : Units))
      else if (← below 20) == 0 then someText else match same with
      | some names => if (← below 4) == 0 then oneOf ReactDom.Try.names else oneOf names
      | none => oneOf names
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
    return .element tag (← key) (← someAttributes tag) content

/-! ## The comparison -/

/-- How many nodes a tree has, to show the smallest one that is wrong. -/
partial def sizeOf : Tree → Nat
  | .fragment _ content => 1 + sizeOf content
  | .list items => 1 + (items.map sizeOf).sum
  | .element _ _ attributes content => 1 + attributes.length + sizeOf content
  | _ => 1

/-- Makes `count` trees and says for how many of them React gives what `describe` says, out of those that `isSpokenOf` is true of. `script` begins with the SHA-256 of React's file. -/
def check (script sha256 folder : String) (isSpokenOf : Tree → Bool) (describe : Tree → String) (count seed : Nat) : IO UInt32 := do
  let trees := ((List.range count).mapM fun i => someTree (i % 6) : Gen (List Tree)).run (UInt64.ofNat (2 * seed + 1)) |>.1
  let trees := trees.filter isSpokenOf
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
  let wrong := (trees.zip lines.tail).filter fun (t, got) => describe t != got
  let sorted := wrong.mergeSort fun a b => sizeOf a.1 ≤ sizeOf b.1
  for (t, got) in sorted.take 5 do
    IO.println s!"{treeJson t}\n  React: {got}\n  here:  {describe t}"
  IO.println s!"{trees.length - wrong.length} of {trees.length} trees are the same"
  return if wrong.isEmpty && lines.length == trees.length + 2 then 0 else 1
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

/-! ## One render after the other -/

/-- Keys for the children of a list: some are there twice now and then. -/
def someKey : Gen (Option Units) := do if (← below 5) == 0 then return none else return some (← oneOf (["a", "b", "c", "d", "e", "0", "1", ""] : List Units))

/-- Attributes with few names, so that the next tree often has some of them again. *toString* is there in every object of JavaScript. -/
def fewAttributes (tag : Units) : Gen (List (Units × Value)) := do
  if (← below 3) == 0 then return ← someAttributes tag
  let few ← listOf 0 4 (oneOf (["className", "title", "id", "hidden", "toString", "href", "xlinkHref", "data-x", "onClick", "tabIndex"] : List Units))
  few.eraseDups.mapM fun name => return (name, ← someValue name)

/-- A tree with lists and keys more often than `someTree` has them. -/
partial def someTreeWithKeys (depth : Nat) : Gen Tree := do
  if depth == 0 then return ← someTree 0
  match ← below 10 with
  | 0 => someTree depth
  | 1 => return .fragment (← someKey) (← someTreeWithKeys (depth - 1))
  | 2 | 3 | 4 => return .list (← listOf 0 5 (someTreeWithKeys (depth - 1)))
  | _ =>
    let tag ← oneOf (["p", "a", "i"] : List Units)
    return .element tag (← someKey) (← fewAttributes tag) (← someTreeWithKeys (depth - 1))

def swapped (ts : List Tree) : Gen (List Tree) := do
  if ts.isEmpty then return ts
  let i ← below ts.length
  let rest := ts.eraseIdx i
  let j ← below (rest.length + 1)
  return rest.take j ++ (ts[i]?).toList ++ rest.drop j

/-- A tree with a few changes. -/
partial def changed (t : Tree) : Gen Tree := do
  if (← below 12) == 0 then return ← someTreeWithKeys (← below 3)
  match t with
  | .list ts =>
    let mut ts ← ts.mapM fun t => do if (← below 2) == 0 then changed t else return t
    for _ in [0:← below 3] do
      match ← below 4 with
      | 0 => ts := ts.eraseIdx (← below (ts.length + 1))
      | 1 =>
        let i ← below (ts.length + 1)
        ts := ts.take i ++ [← someTreeWithKeys 1] ++ ts.drop i
      | _ => ts ← swapped ts
    return .list ts
  | .fragment key content => return .fragment (← otherKey key) (← changed content)
  | .element tag key attributes content =>
    let attributes ← match ← below 4 with
      | 0 => pure (attributes.drop 1)
      | 1 => fewAttributes tag
      | 2 => attributes.mapM fun (name, v) => do if ← flag then return (name, v) else
          let v ← someValue name
          return (name, if isPlainAttribute name v then v else .nothing)
      | _ => pure attributes
    return .element tag (← otherKey key) attributes (← changed content)
  | _ => if ← flag then return t else someTree 0
where
  otherKey (key : Option Units) : Gen (Option Units) := do if (← below 8) == 0 then someKey else return key

def someRenders (depth : Nat) : Gen (List Tree) := do
  let mut t ← someTreeWithKeys depth
  let mut out := [t]
  for _ in [0:1 + (← below 4)] do
    t ← changed t
    out := out ++ [t]
  return out

def changeText : Page.Change → String
  | .set name value => s!"set {quoted name} {quoted value}"
  | .setNS space name value => s!"setNS {quoted space} {quoted name} {quoted value}"
  | .remove name => s!"remove {quoted name}"

/-- An operation as `updates.js` writes it. -/
def opText : Page.Op → String
  | .createElement n tag => s!"{n} = element {quoted tag}"
  | .createText n data => s!"{n} = text {quoted data}"
  | .append p c => s!"{p} append {c}"
  | .insertBefore p c b => s!"{p} insert {c} before {b}"
  | .remove p c => s!"{p} without {c}"
  | .change n c => s!"{n} {changeText c}"
  | .content n data => s!"{n} content {quoted data}"
  | .data n data => s!"{n} data {quoted data}"

/-- What is asked of the DOM for some renders of one root, and what the container has after each of them. There is a bar between two renders. -/
def rendersText (ts : List Tree) : String :=
  let step := fun ((root, page, out) : Page.Root × Option Page.Dom × List String) (t : Tree) =>
    let (root, ops) := root.render t
    let page := ops.foldl (fun d op => d.bind op.on) page
    let has := match page.map (·.look 100 0) with
      | some (.element _ _ children) => nodesText children
      | _ => "an error"
    (root, page, out ++ [", ".intercalate (ops.map opText) ++ " => " ++ has])
  " | ".intercalate (ts.foldl step ({}, some (Page.container [.element "i" [] [.text "what was there before"]]), [])).2.2

/-- `check` for some renders of one root each. -/
def checkRenders (folder : String) (count seed : Nat) : IO UInt32 := do
  let all := ((List.range count).mapM fun i => someRenders (i % 5) : Gen (List (List Tree))).run (UInt64.ofNat (2 * seed + 1)) |>.1
  let all := all.filter fun ts => ts.all fun t => t.isDescribed && t.isOnPage
  let node ← IO.Process.spawn { cmd := "node", args := #["tests/react-dom/updates.js", folder], stdin := .piped, stdout := .piped }
  let (input, node) ← node.takeStdin
  let output ← IO.asTask node.stdout.readToEnd
  input.putStr ("\n".intercalate (all.map fun ts => listed (ts.map treeJson)) ++ "\n")
  input.flush
  drop input
  let text ← IO.ofExcept (← IO.wait output)
  let code ← node.wait
  let lines := text.splitOn "\n"
  if code != 0 || lines.head? != some client then IO.eprintln s!"React's file in {folder} isn't the one of 19.3.1"; return 2
  let wrong := ((all.zip lines.tail).filter fun (ts, got) => rendersText ts != got).mergeSort fun a b => (a.1.map sizeOf).sum ≤ (b.1.map sizeOf).sum
  for (ts, got) in wrong.take 5 do IO.println s!"{listed (ts.map treeJson)}\n  React: {got}\n  here:  {rendersText ts}"
  IO.println s!"{all.length - wrong.length} of {all.length} roots, with {(all.map List.length).sum} renders, do the same"
  return if wrong.isEmpty && lines.length == all.length + 2 then 0 else 1
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

/-! ## React's own functions, one call at a time -/

partial def nodeJson : Node → String
  | .undefined => "[\"u\"]"
  | .null => "[\"n\"]"
  | .bool b => listed ["\"b\"", toString b]
  | .text s => listed ["\"t\"", quoted s]
  | .number x => listed ["\"x\"", quoted (numberText x)]
  | .code => "[\"c\",true]"
  | .array items => listed ["\"l\"", listed (items.map nodeJson)]
  | .component .. | .provider .. => "[\"?\"]"
  | .element type key props =>
    listed ["\"e\"", (match type with | .tag name => quoted name | .fragment => "null"), (key.map quoted).getD "null", listed (props.map fun (name, v) => listed [quoted name, nodeJson v])]

def someNode (name : Units) : Gen Node := do
  match ← someValue name with
  | .nothing => if ← flag then return .null else return .undefined
  | .bool b => return .bool b
  | .text s => return .text s
  | .number x => return .number x
  | .code => return .code

/-- Some texts that were written before, and what React remembers from there. -/
def someCaches : Gen Server.Caches := do
  let names ← listOf 0 3 do return (← oneOf names)
  let tags ← listOf 0 3 (oneOf tags)
  return { names := names.eraseDups.map fun n => (n, isSafeName n), starts := tags.eraseDups.map fun t => (t, ("<" : Units) ++ t), ends := tags.eraseDups.map fun t => (t, ("</" : Units) ++ t ++ (">" : Units)) }

def sortedTexts (ss : List String) : String := listed (ss.mergeSort (· ≤ ·))

def cachesJson (c : Server.Caches) : String :=
  let pairs (ps : List (Units × Units)) := sortedTexts (ps.map fun p => listed [quoted p.1, quoted p.2])
  let of (b : Bool) := sortedTexts ((c.names.filter (·.2 == b)).map fun p => quoted p.1)
  listed [of true, of false, pairs c.starts, pairs c.ends]

def chunksJson (chunks : Server.Chunks) : String := listed (chunks.map quoted)

/-- Some properties, now and then with a content. -/
def someProps (tag : Units) : Gen (List (Units × Node)) := do
  let attributes ← someAttributes tag
  let props ← attributes.mapM fun (name, v) => do
    let n ← match v with
      | .nothing => if ← flag then pure Node.null else pure Node.undefined
      | .bool b => pure (Node.bool b)
      | .text s => pure (Node.text s)
      | .number x => pure (Node.number x)
      | .code => pure Node.code
    return (name, n)
  if isOneOf tag voidTags && (← below 4) != 0 then return props
  let content ← match ← below 8 with
    | 0 => pure Node.null
    | 1 => pure (Node.array [.text "a", .number (.ofRat 1)])
    | 2 => pure (Node.element (.tag "b") none [("children", .text "x")])
    | 3 => pure (Node.text [0x0A, 0x61])
    | 4 => pure (Node.bool (← flag))
    | 5 => pure (Node.number (← someNumber))
    | _ => pure (Node.text (← someText))
  let at_ ← below (props.length + 1)
  return props.take at_ ++ [(("children" : Units), content)] ++ props.drop at_

/-- A value that React can be given to render, as `jsx` and `createElement` make it. -/
partial def someValueToRender (depth : Nat) : Gen Node := do
  let key : Gen (Option Units) := do if (← below 4) == 0 then return some (← someText) else return none
  if depth == 0 then
    match ← below 8 with
    | 0 => return .null
    | 1 => return .undefined
    | 2 => return .bool (← flag)
    | 3 => return .number (← someNumber)
    | _ => return .text (← someText)
  match ← below 10 with
  | 0 => someValueToRender 0
  | 1 =>
    let content ← someValueToRender (depth - 1)
    return .element .fragment (← key) (if ← flag then [("children", content)] else [])
  | 2 | 3 | 4 => return .array (← listOf 0 4 (someValueToRender (depth - 1)))
  | _ =>
    let tag ← oneOf tags
    let props := (← someProps tag).filter (·.1 != ("children" : Units))
    if isOneOf tag voidTags && (← below 8) != 0 || (← below 8) == 0 then return .element (.tag tag) (← key) props
    let at_ ← below (props.length + 1)
    return .element (.tag tag) (← key) (props.take at_ ++ [(("children" : Units), ← someValueToRender (depth - 1))] ++ props.drop at_)

/-- A call of one of React's functions, as a line for `functions.js`, and what `Server.lean` says of it. Of some it says nothing. -/
def someCall : Gen (String × Option String) := do
  let c ← someCaches
  let before ← listOf 0 2 (oneOf (["<div", ">", "x"] : List Units))
  let line (name : String) (args : List String) := listed ([quoted name, cachesJson c] ++ args)
  match ← below 10 with
  | 8 | 9 =>
    let value ← someValueToRender (← below 6)
    return (line "renderToString" [nodeJson value], (Server.renderToString (Server.depth value) c value).map fun (text, c) => s!"{quoted text} {cachesJson c}")
  | 0 =>
    let tag ← oneOf tags
    let (chunk, ends) := Server.endChunkForTag c.ends tag
    return (line "endChunkForTag" [quoted tag], some s!"{quoted chunk} {cachesJson { c with ends }}")
  | 1 =>
    let s ← someText
    let embedded ← flag
    let (chunks, last) := Server.pushTextInstance before s embedded
    return (line "pushTextInstance" [chunksJson before, quoted s, toString embedded], some s!"{last} {chunksJson chunks} {cachesJson c}")
  | 2 | 3 | 4 =>
    let name ← if (← below 10) == 0 then someText else oneOf names
    let value ← someNode name
    -- (a property that is *null* never comes to `pushAttribute`)
    if Server.isNullish value || name.contains 0xD800 then return (line "endChunkForTag" ["\"a\""], none)
    return (line "pushAttribute" [chunksJson before, quoted name, nodeJson value], (Server.pushAttribute before c.names name value).map fun (chunks, names) => s!"{chunksJson chunks} {cachesJson { c with names }}")
  | _ =>
    let tag ← oneOf tags
    let props ← someProps tag
    let said := (Server.pushStartInstance before c tag props).map fun (rest, chunks, c) =>
      -- which of the properties comes back to be rendered
      let back := match rest with
        | .null => "null"
        | _ => quoted ("children" : Units)
      s!"{back} {chunksJson chunks} {cachesJson c}"
    return (line "pushStartInstance" [chunksJson before, quoted tag, listed (props.map fun (name, v) => listed [quoted name, nodeJson v])], said)

/-- Makes `count` calls, and says for how many of them React's function does what `Server.lean` says. -/
def checkFunctions (folder script : String) (count seed : Nat) : IO UInt32 := do
  let calls := ((List.range count).mapM fun _ => someCall : Gen (List (String × Option String))).run (UInt64.ofNat (2 * seed + 1)) |>.1
  let node ← IO.Process.spawn { cmd := "node", args := #[script, folder], stdin := .piped, stdout := .piped }
  let (input, node) ← node.takeStdin
  let output ← IO.asTask node.stdout.readToEnd
  input.putStr ("\n".intercalate (calls.map (·.1)) ++ "\n")
  input.flush
  drop input
  let text ← IO.ofExcept (← IO.wait output)
  let code ← node.wait
  let lines := text.splitOn "\n"
  if code != 0 || lines.head? != some server then IO.eprintln s!"React's file in {folder} isn't the one of 19.3.1"; return 2
  let said := (calls.zip lines.tail).filterMap fun ((call, s), got) => s.map (call, ·, got)
  let wrong := (said.filter fun (_, s, got) => s != got).mergeSort fun a b => a.1.length ≤ b.1.length
  for (call, s, got) in wrong.take 5 do IO.println s!"{call}\n  React: {got}\n  here:  {s}"
  IO.println s!"{said.length - wrong.length} of {said.length} calls do the same, and of {calls.length - said.length} more nothing is said"
  return if wrong.isEmpty && lines.length == calls.length + 2 then 0 else 1
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

/-! ## The functions for the properties of an element in a browser -/

/-- A value as `trees.js` reads it. -/
def propJson : Node → String
  | .undefined => "[\"n\",1]"
  | .null => "[\"n\",0]"
  | n => nodeJson n

/-- Makes `count` calls of `setInitialProperties` and `updateProperties`, and says how often React's functions ask for the same as those of `Client.lean`. Of some calls these say nothing. -/
def checkClient (folder : String) (count seed : Nat) : IO UInt32 := do
  let call : Gen (String × Option String) := do
    let tag ← oneOf (tags.filter fun t => !isOneOf t voidTags)
    let next ← someProps tag
    let last ← if (← below 3) == 0 then pure none else some <$> match ← below 3 with
      | 0 => someProps tag
      | _ => next.filterMapM fun (name, v) => do if (← below 4) == 0 then return none else if ← flag then return some (name, v) else return some (name, ← someNode name)
    let json (ps : List (Units × Node)) := listed (ps.map fun (name, v) => listed [quoted name, propJson v])
    let said := match last with
      | none => Client.setInitialProperties [] 0 tag next
      | some last => Client.updateProperties [] 0 tag last next
    -- (a function counts as another one here, and `hasOwnProperty` isn't described)
    let spoken := !(next ++ last.getD []).any fun (name, _) => name == ("hasOwnProperty" : Units) || name == ("__proto__" : Units) || name == ("popover" : Units) || name == ("is" : Units) || name == ("style" : Units)
    return (listed [quoted tag, (last.map json).getD "null", json next], if spoken then said.map fun (ops, _) => ", ".intercalate (ops.map opText) else none)
  let calls := ((List.range count).mapM fun _ => call : Gen (List (String × Option String))).run (UInt64.ofNat (2 * seed + 1)) |>.1
  let node ← IO.Process.spawn { cmd := "node", args := #["tests/react-dom/client.js", folder], stdin := .piped, stdout := .piped }
  let (input, node) ← node.takeStdin
  let output ← IO.asTask node.stdout.readToEnd
  input.putStr ("\n".intercalate (calls.map (·.1)) ++ "\n")
  input.flush
  drop input
  let text ← IO.ofExcept (← IO.wait output)
  let code ← node.wait
  let lines := text.splitOn "\n"
  if code != 0 || lines.head? != some client then IO.eprintln s!"React's file in {folder} isn't the one of 19.3.1"; return 2
  let said := (calls.zip lines.tail).filterMap fun ((call, s), got) => s.map (call, ·, got)
  let wrong := (said.filter fun (_, s, got) => s != got).mergeSort fun a b => a.1.length ≤ b.1.length
  for (call, s, got) in wrong.take 5 do IO.println s!"{call}\n  React: {got}\n  here:  {s}"
  IO.println s!"{said.length - wrong.length} of {said.length} calls do the same, and of {calls.length - said.length} more nothing is said"
  return if wrong.isEmpty && lines.length == calls.length + 2 then 0 else 1
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

/-! ## The functions for fibers -/

/-- What React gets for a tree: the content of an element stands last among its properties. -/
partial def nodeOfTree : Tree → Node
  | .nothing => .undefined
  | .bool b => .bool b
  | .text s => .text s
  | .number x => .number x
  | .list items => .array (items.map nodeOfTree)
  | .fragment key content => .element .fragment key [(Client.children, nodeOfTree content)]
  | .element tag key attributes content => .element (.tag tag) key (attributes.map (fun (name, v) => (name, match v with
    | .nothing => .null | .bool b => .bool b | .text s => .text s | .number x => .number x | .code => .code)) ++ [(Client.children, nodeOfTree content)])

/-- What React's functions ask for some renders of one root, by those of `Fibers.lean` and `Client/Root.lean`. -/
def fiberRenders (ts : List Tree) : Option (List String) := do
  let page : Client.Page Unit := { call := fun _ _ => Client.stops }
  let (_, out) ← ts.foldlM (init := (Client.createRoot (), [])) fun (s, out) t => do
    let (.ok _, s) ← (do Client.flushSync page (Client.render (← Client.newVal (nodeOfTree t))) : Client.React Unit Unit).run.run { s with ops := [] } | none
    return (s, out ++ [", ".intercalate (s.ops.map opText)])
  return out

/-- The same by `Root.render`. -/
def pageRenders (ts : List Tree) : List String :=
  (ts.foldl (init := (({} : Page.Root), [])) fun (root, out) t => let (root, ops) := root.render t; (root, out ++ [", ".intercalate (ops.map opText)])).2

/-- What `Fibers.lean` speaks of: not yet of an element with `multiple` or `muted`, which are properties of its node. -/
partial def isOfFibers : Tree → Bool
  | .fragment _ content => isOfFibers content
  | .list items => items.all isOfFibers
  | .element _ _ attributes content => !attributes.any (fun (name, v) => isOneOf name ["multiple", "muted"] && !Page.isNothing v) && isOfFibers content
  | _ => true

/-- Holds the functions of `Fibers.lean` against `Root.render`, for some renders of one root each. React isn't asked: `updates` does that for `Root.render`. -/
def checkFibers (count seed : Nat) : IO UInt32 := do
  let all := ((List.range count).mapM fun i => someRenders (i % 5) : Gen (List (List Tree))).run (UInt64.ofNat (2 * seed + 1)) |>.1
  let all := all.filter fun ts => ts.all fun t => t.isDescribed && t.isOnPage
  let all := all.filter fun ts => ts.all isOfFibers
  let wrong := (all.filter fun ts => fiberRenders ts != some (pageRenders ts)).mergeSort fun a b => (a.map sizeOf).sum ≤ (b.map sizeOf).sum
  for ts in wrong.take 4 do IO.println s!"{listed (ts.map treeJson)}\n  fibers: {(fiberRenders ts).map (" | ".intercalate ·)}\n  page:   {" | ".intercalate (pageRenders ts)}"
  IO.println s!"{all.length - wrong.length} of {all.length} roots, with {(all.map List.length).sum} renders, do the same"
  return if wrong.isEmpty then 0 else 1

end ReactDom.Try
