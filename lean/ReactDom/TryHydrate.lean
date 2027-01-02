import ReactDom.Hydrate
import ReactDom.Try

/-!
# Hydration beside React itself

A server renders a tree, a browser reads that, `hydrateRoot` gets the same tree or one with some differences, and others are rendered after it. `tests/react-dom/hydrate.js` has React do that in jsdom,
with React's own server renderer, and here the same is said by `parse`, `hydrateRoot` and `Root.render`. First come pages for each rule of these, and behind them random ones (spec 031 FR7).
-/

namespace ReactDom.Page.Try

open EcmaEngine Facts.Syntax.Random ReactDom.Try

/-- A page: the HTML, as JSON and as a text, then what `hydrateRoot` gets, and what is rendered after that. -/
structure Visit where
  json : String
  html : Units
  client : Tree
  later : List Tree

def Visit.trees (v : Visit) : List Tree := v.client :: v.later

/-- A page that React's server renderer writes, and one with any other text. -/
def rendered (server client : Tree) (later : List Tree := []) : Visit := { json := treeJson server, html := html server, client, later }
def written (html : Units) (client : Tree) (later : List Tree := []) : Visit := { json := listed ["\"h\"", quoted html], html, client, later }

/-! ## Pages by hand -/

private def t (s : String) : Tree := .text s
private def e (tag : String) (content : List Tree) (attributes : List (String × Value) := []) : Tree := .element tag none (attributes.map fun a => (a.1, a.2)) (.list content)
/-- An element whose content is one text. -/
private def only (tag : String) (s : String) (attributes : List (String × Value) := []) : Tree := .element tag none (attributes.map fun a => (a.1, a.2)) (.text s)
private def quiet : List (String × Value) := [("suppressHydrationWarning", .bool true)]

/-- The same tree in both places. -/
private def same (tree : Tree) (later : List Tree := []) : Visit := rendered tree tree later

/-- Pages of which something has to be said. -/
def byHand : List Visit := [
  -- texts, comments and what is asked for them later
  same (e "p" [t "a", t "b"]) [e "p" [t "a", t "c", t "d"], only "p" "x", e "p" [e "b" []]], same (only "p" "hello") [only "p" "bye", e "p" [e "b" []]],
  same (.list [t "a", t "b", e "i" [], t "c"]) [.list [t "a", e "i" []], .nothing, t "x"], same (e "p" [e "b" [t "a"], t "b", e "b" [], t "c", t "", t "d"]) [e "p" [t "d", e "b" [], t "c"]],
  same (e "div" [.fragment none (.list [t "a", t "b"]), t "c", .fragment (some ("k" : Units)) (t "d")]) [e "div" [.fragment (some ("k" : Units)) (t "d"), t "a"]], same .nothing [e "p" []],
  same (.number .nan) [t "a"], same (.list [.number .nan]), same (e "p" [.number .nan, .number (.ofRat 1)]),
  same (e "ul" [.element "li" (some ("a" : Units)) [] (t "a"), .element "li" (some ("b" : Units)) [] (t "b")]) [e "ul" [.element "li" (some ("b" : Units)) [] (t "b")]],
  same (e "p" []) [.list [e "p" [], e "p" []]],
  -- the parser: character references, line breaks, U+0000, `pre`, attributes, and elements without content
  same (only "p" "\"&'<>&amp;" [("title", .text "\"&'<>&amp;")]), same (only "p" "a\rb\r\nc\n" [("title", .text "a\rb\r\nc\n")]) [only "p" "a\rb\r\nc\n" [("id", .text "x")]],
  same (.element "p" none [("title", .text [0x61, 0])] (.text [0x61, 0, 0x62])), same (only "pre" "\na"), same (e "pre" [t "\na"]), same (e "pre" [t "\r\na"]), same (e "pre" [e "b" [t "\na"]]),
  same (only "listing" "\n"), same (only "pre" "a\nb"), same (.list [e "pre" [], t "\na"]), same (e "PRE" [t "\na"]), written "<pre>&amp;\na</pre>" (only "pre" "&\na"),
  written "<pre><!-- -->\na</pre>" (e "pre" [t "\na"]),
  same (e "Main" [] [("DATA-X", .text "1"), ("viewBox", .text "2")]), written "<p id=\"a\" ID=\"b\"  title=\"c\" ></p>" (e "p" []), written "<p id=\"a\"title=\"c\"></p>" (e "p" []),
  written "<p/>a</p>" (only "p" "a"), same (e "p" [.element "br" none [("id", .text "a")] .nothing, t "a", .element "wbr" none [] .nothing]),
  same (e "p" [t "a", .element "embed" none [] .nothing, t "b"]),
  -- where an element can stand
  same (e "table" [e "caption" [e "p" []], t " ", e "colgroup" [.element "col" none [] .nothing, t "\n"], e "thead" [e "tr" [e "th" []]],
    e "tbody" [t " ", t "\n", e "tr" [t " ", e "td" [e "table" [], t "a"]]], e "tfoot" []]),
  same (e "ul" [e "li" [e "ol" [e "li" [t "a"]], e "menu" [e "li" []]], e "li" []]), same (e "dl" [e "dt" [], e "dd" [e "dl" [e "dt" []]], e "div" [e "dd" []]]),
  same (e "h1" [e "section" [e "h2" []]]), same (e "a" [e "div" [e "p" [e "b" [e "b" [e "b" [e "b" []]]]]]]), same (e "nobr" [e "marquee" [e "x:y" []]]),
  -- attributes that a server and a browser don't have alike
  same (e "video" [] [("muted", .bool true)]) [e "video" [] [("muted", .bool false)]], same (e "p" [] [("className", .text "a"), ("class", .text "b")]) [e "p" [] [("className", .text "a")]],
  same (e "p" [] [("autoFocus", .bool true), ("xlinkHref", .text "a"), ("innerText", .text "b"), ("textContent", .text "c")]) [e "p" [] [("xlinkHref", .text "b")]],
  same (e "a" [] [("href", .text ""), ("download", .bool true), ("hidden", .bool false)]) [e "a" [] [("href", .text "a")]],
  -- a difference, at the top and below
  rendered (e "div" [e "b" []]) (e "div" [e "i" []]) [e "div" [e "u" []]], rendered (e "div" [t "a"]) (e "div" [t "b"]), rendered (only "div" "a") (only "div" "b") [only "div" "c"],
  rendered (only "div" "a") (only "div" ""), rendered (e "div" [e "p" [], e "b" []]) (e "div" [e "p" []]), rendered (e "div" [e "p" []]) (e "div" []), rendered (e "div" []) (e "div" [e "p" []]),
  rendered (e "div" []) (e "div" [t "a"]), rendered .nothing (e "p" []), rendered (e "div" [e "b" []]) (e "div" [t "a"]), rendered (e "div" [t "a"]) (e "div" [e "b" []]),
  rendered (only "div" "ab") (e "div" [t "a", t "b"]), rendered (e "div" [t "a", t "b"]) (only "div" "ab") [only "div" "c"], rendered (e "div" [t "a", e "b" []]) (e "div" [t "a"]),
  rendered (e "div" [t "a", t "b"]) (e "div" [t "a"]), written "<div>a<!-- --></div>" (e "div" [t "a"]), written "<div><!-- -->a</div>" (only "div" "a"),
  written "<div><!-- --><b></b></div>" (e "div" [e "b" []]), rendered (e "div" [e "p" [t "a"], e "p" [t "b"]]) (e "div" [e "p" [t "a"], e "p" [t "c"]]),
  rendered (e "div" [e "b" [], t "a"]) (e "div" [t "a"]), rendered (e "div" [e "i" [], e "b" []]) (e "div" [e "b" []]),
  -- what React doesn't see
  rendered (e "p" [] [("title", .text "a")]) (e "p" [] [("title", .text "b")]) [e "p" [] [("title", .text "b")], e "p" [] [("title", .text "c")]],
  rendered (e "p" [t "Hello ", e "b" [t "world"]]) (only "p" "Hello world") [only "p" "Bye"], rendered (e "p" [e "b" []]) (only "p" "") [only "p" "a"],
  rendered (.element "p" none [] (.list [.text [0x61, 0xFFFD]])) (e "p" [t "a"]), rendered (e "p" [t "a\n\n"]) (e "p" [.text [0x61, 0x0D, 0, 0x0A]]), rendered (e "main" []) (e "MAIN" []),
  rendered (only "p" "a") (only "p" "b" quiet) [only "p" "b" quiet, only "p" "c" quiet], rendered (e "p" [t "a", e "b" [], t "c"]) (e "p" [t "x", e "b" [], .fragment none (t "z")] quiet),
  rendered (e "p" [e "b" [t "a"]]) (e "p" [e "b" [t "x"]] quiet), rendered (e "p" [e "b" []]) (e "p" [e "i" []] quiet), rendered (e "p" []) (e "p" [t "a"] quiet),
  rendered (only "p" "a") (only "p" "b" [("suppressHydrationWarning", .text "true")]), rendered (only "p" "a") (only "p" "b" [("suppressHydrationWarning", .bool false)]),
  -- the top of the page, where React passes over what it doesn't know
  rendered (.list [e "b" [], e "p" []]) (e "p" []) [e "i" []], rendered (.list [e "b" [only "u" "a"], e "p" []]) (e "p" []) [e "p" [t "x"]],
  rendered (.list [e "p" [], e "b" []]) (e "p" []) [e "i" [], .nothing, e "u" []], rendered (.list [t "a", e "p" []]) (e "p" []), rendered (.list [e "p" [e "b" []], t "a"]) (t "a") [t "b"],
  rendered (.list [e "p" [], t "a"]) (.fragment (some ("k" : Units)) (t "a")), rendered (.list [e "p" [], t "a"]) (e "p" []), rendered (e "p" []) .nothing [e "i" []],
  rendered (.list [e "p" [], t "a"]) (.list [t "a", e "p" []]), rendered (.list [t "a", t "b"]) (t "b"), rendered (.list [e "b" [], e "p" []]) (.list [e "p" [], e "b" []]),
  rendered (e "p" []) (.number .nan), rendered (t "a") (t "b"), rendered (.list [e "b" [], e "p" []]) (e "p" []) [.nothing, e "i" []],
  -- of two that fit it takes the first one
  rendered (.list [e "p" [], e "p" []]) (e "p" []) [e "i" []]]

/-- Pages for which the parser does more than to put an element into the current one, and some texts that no server of React writes. For the last four React has rules that aren't described. -/
def notRead : List Visit := [
  e "p" [e "p" []], e "p" [e "b" [e "div" []]], e "a" [e "b" [e "a" []]], e "nobr" [e "nobr" []], e "h1" [e "h2" []], e "li" [e "div" [e "li" []]], e "dt" [e "div" [e "dd" []]], e "table" [t "a"],
  e "table" [e "tr" []], e "table" [e "div" []], e "tbody" [], e "tr" [], e "div" [e "td" []], .element "col" none [] .nothing, e "table" [e "colgroup" [t "a"]], e "BR" [], e "SVG" [e "p" []],
  e "template" [t "a"], e "xmp" [e "b" []], e "ruby" [e "rt" [e "rt" []]], e "image" [], e "bgsound" [t "a"], e "plaintext" [], e "noembed" [e "b" []],
  .list [e "details" [] [("name", .text "a"), ("open", .bool true)], e "details" [] [("name", .text "a"), ("open", .bool true)]]].map same ++
  (["<p>a", "</p>", "a</b>", "<b><i></b>a</i>", "<b></p></b>", "a & b", "&lt", "&amp", "&nbsp;", "<", "<1>", "<p id>", "<p id=a></p>", "<p id='a'></p>", "<p id=\"a\"", "<!-- a -->",
    "<!--", "<!---->", "<?a>", "<p =\"a\"></p>", "<br/ >"] : List String).map (fun (s : String) => written s .nothing) ++ [
  written "<p\u212A></p\u212A>" (e "pk" []), written "<div><input type=\"hidden\"><b></b></div>" (e "div" [e "b" []]), written "<button><b></b></button>" (e "button" []),
  written "<form><b></b></form>" (e "form" [])]

/-! ## Random pages -/

/-- Texts with what the parser changes: line breaks, U+0000 and white space alone. -/
def moreTexts : List Units := ["\r", "a\r\nb", "\r\n", " \n", "\n\n", [0], [0x61, 0, 0x62], [0x61, 0xFFFD], "&lt;b&gt;", "<!-- -->", "a"]

def moreTags : List Units := ["ol", "menu", "dl", "dt", "dd", "h2", "nobr", "em", "section", "thead", "tfoot", "th", "caption", "colgroup", "summary", "figure", "marquee", "applet", "ruby", "rt",
  "template", "xmp", "image", "noembed", "optgroup", "bgsound", "BR", "PRE", "SVG", "embed", "base", "param"]

/-- What a server renders inside of these elements: mostly something that the parser leaves as it is. -/
partial def someWritten (stack : List Units) (depth : Nat) : Gen Tree := do
  let text : Gen Tree := do
    if !Parser.holds (stack.headD []) 0x61 && (← below 16) != 0 then return .text (← oneOf ([" ", "\n", "", " \n\t"] : List Units))
    if (← below 3) == 0 then return .text (← oneOf moreTexts) else someTree 0
  if depth == 0 then return ← text
  match ← below 10 with
  | 0 => text
  | 1 => return .fragment (← someKey) (← someWritten stack (depth - 1))
  | 2 | 3 | 4 => return .list (← listOf 0 4 (someWritten stack (depth - 1)))
  | _ =>
    let all := tags ++ moreTags
    let fitting := all.filter (Parser.comesInto stack)
    let tag ← oneOf (if (← below 24) == 0 || fitting.isEmpty then all else fitting)
    let content ← if isOneOf tag voidTags then pure .nothing else someWritten (tag :: stack) (depth - 1)
    return .element tag (← someKey) (← if ← flag then fewAttributes tag else someAttributes tag) content

/-- All texts in a tree. -/
partial def textIn : Tree → Units
  | .text s => s
  | .number x => numberText x
  | .fragment _ content | .element _ _ _ content => textIn content
  | .list items => items.flatMap textIn
  | _ => []

/-- A tree with differences that React may not see: other attributes, other texts in an element with `suppressHydrationWarning`, and one text in the place of all that is in an element. -/
partial def nearly (tree : Tree) : Gen Tree := do
  match tree with
  | .list items => return .list (← items.mapM nearly)
  | .fragment key content => return .fragment key (← nearly content)
  | .element tag key attributes content =>
    let attributes := (← if (← below 4) == 0 then fewAttributes tag else pure attributes).filter (·.1 != ("suppressHydrationWarning" : Units))
    let content ← if (← below 6) == 0 && !isOneOf tag voidTags then pure (.text (textIn content)) else nearly content
    if (← below 3) != 0 then return .element tag key attributes content
    return .element tag key (attributes ++ [(("suppressHydrationWarning" : Units), Value.bool ((← below 4) != 0))]) (← otherText content)
  | _ => return tree
where
  otherText (tree : Tree) : Gen Tree := do match tree with
    | .text _ | .number _ => someTree 0
    | .list items => return .list (← items.mapM fun t => match t with | .text _ => someTree 0 | t => pure t)
    | _ => return tree

/-- A text with a few pieces that don't belong there, and others that are missing. -/
def damaged (s : Units) : Gen Units := do
  let mut s := s
  for _ in [0:1 + (← below 3)] do
    let at_ ← below (s.length + 1)
    let piece ← oneOf (["<p>", "</p>", "<b>", "</b>", "<td>", "<pre>", "<br/>", "<!-- -->", "&amp;", "&", ";", "<", ">", "\"", " ", "=", "/", "\n", "\r",
      "x", "A", "\u212A", " id=\"a\"", "-", ""] : List Units)
    s := s.take at_ ++ piece ++ s.drop (at_ + (← below 4))
  return s

/-- A page with up to three renders behind the first one. -/
def someVisit (depth : Nat) : Gen Visit := do
  let server ← someWritten ["div"] depth
  let client ← match ← below 6 with
    | 0 | 1 | 2 => pure server
    | 3 | 4 => nearly server
    | _ => changed server
  let mut later := []
  let mut last := client
  for _ in [0:← below 4] do
    last ← changed last
    later := later ++ [last]
  if server.isDescribed && (← below 8) == 0 then return written (← damaged (html server)) client later
  -- (a server that isn't described isn't asked)
  return rendered (if server.isDescribed then server else .nothing) client later

/-! ## The comparison -/

partial def itemText : Item → String
  | .text data => quoted data
  | .comment => "<!-- -->"
  | .element tag attributes children => ((nodeText (.element tag attributes [])).dropEnd 1).toString ++ ",".intercalate (children.map itemText) ++ "]"

/-- What is asked of the DOM, and what the container has then. -/
def after (page : Option Dom) (ops : List Op) (reported : String) : Option Dom × String :=
  let page := ops.foldl (fun d op => d.bind op.on) page
  let has := match page.map (·.item 100 0) with
    | some (.element _ _ children) => ",".intercalate (children.map itemText)
    | _ => "an error"
  (page, reported ++ ", ".intercalate (ops.map opText) ++ " => " ++ has)

/-- What is said of a page, and whether React finds a difference. -/
def Visit.said (v : Visit) : Option (String × Bool) := (parse v.html).map fun items =>
  let (root, ops, difference) := hydrateRoot items v.client
  let (page, first) := after (some (load items)) ops (match difference with | none => "" | some .text => "reports text " | some .html => "reports HTML " | some .update => "reports #424 ")
  let (_, _, out) := v.later.foldl (init := (root, page, [first])) fun (root, page, out) t =>
    let (root, ops) := root.render t
    let (page, said) := after page ops ""
    (root, page, out ++ [said])
  (" | ".intercalate (",".intercalate (items.map itemText) :: out), difference.isSome)

/-- Has React hydrate the pages by hand and `count` random ones, and says how often it does what is said here. -/
def checkHydrate (folder : String) (count seed : Nat) : IO UInt32 := do
  let some_ := ((List.range count).mapM fun i => someVisit (i % 6) : Gen (List Visit)).run (UInt64.ofNat (2 * seed + 1)) |>.1
  let all := byHand ++ notRead ++ some_.filter fun v => v.trees.all fun t => t.isDescribed && t.isOnPage
  let node ← IO.Process.spawn { cmd := "node", args := #["tests/react-dom/hydrate.js", folder], stdin := .piped, stdout := .piped }
  let (input, node) ← node.takeStdin
  let output ← IO.asTask node.stdout.readToEnd
  input.putStr ("\n".intercalate (all.map fun v => listed (v.json :: v.trees.map treeJson)) ++ "\n")
  input.flush
  drop input
  let text ← IO.ofExcept (← IO.wait output)
  let code ← node.wait
  let lines := text.splitOn "\n"
  if code != 0 || lines.head? != some client then IO.eprintln s!"React's file in {folder} isn't the one of 19.3.1"; return 2
  let both := (all.zip lines.tail).map fun (v, got) => (v, v.said, got)
  let said := both.filterMap fun (v, s, got) => s.map (v, ·, got)
  let wrong := (said.filter fun (_, s, got) => s.1 != got).mergeSort fun a b => a.1.html.length + (a.1.trees.map sizeOf).sum ≤ b.1.html.length + (b.1.trees.map sizeOf).sum
  for (v, s, got) in wrong.take 5 do IO.println s!"{listed (v.json :: v.trees.map treeJson)}\n  React: {got}\n  here:  {s.1}"
  let missing := (both.take byHand.length).filter (·.2.1.isNone)
  for (v, _, got) in missing do IO.println s!"nothing is said of {listed (v.json :: v.trees.map treeJson)}\n  React: {got}"
  let (same, other) := (said.filter fun (_, s, got) => s.1 == got).partition (!·.2.1.2)
  IO.println s!"{same.length + other.length} of {said.length} pages do the same, {other.length} of them with a difference, and of {all.length - said.length} more nothing is said"
  return if wrong.isEmpty && missing.isEmpty && lines.length == all.length + 2 then 0 else 1
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

end ReactDom.Page.Try
