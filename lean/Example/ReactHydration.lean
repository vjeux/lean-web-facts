import Example.ReactUpdates
import ReactDom.Differences

/-!
# What React does with the page of a server

A server renders a tree, a browser reads that, and `hydrateRoot` gets the same tree or another one. First come the same tree and a difference, then what React doesn't see, and then trees of which the
theorems say nothing, each with what happens there. All of these pages are among those that `lake exe react-dom-check hydrate` has React itself take over.
-/

namespace Example.ReactHydration

open ReactDom ReactDom.Page Example.ReactNodes Example.ReactUpdates EcmaEngine

mutual
/-- Nodes as a text that is easy to read: two texts beside each other have a bar between them. -/
def one : Item → String
  | .text s => shown.name s
  | .comment => "<!-- -->"
  | .element tag attributes children => s!"<{shown.name tag}{String.join (attributes.map fun a => s!" {shown.name a.name}='{shown.name a.value}'")}>{all false children}</{shown.name tag}>"
def all (afterText : Bool) : List Item → String
  | [] => ""
  | .text s :: is => (if afterText then "|" else "") ++ one (.text s) ++ all true is
  | i :: is => one i ++ all false is
end

def run (page : Option Dom) (ops : List Op) : Option Dom := ops.foldl (fun d op => d.bind op.on) page

/-- What is in the container. -/
def inside (page : Option Dom) : String := match page.map fun d => Dom.item d 100 0 with
  | some (Item.element _ _ children) => all false children
  | _ => "an error"

/-- A server renders the first tree, `hydrateRoot` gets the second one, and the others are rendered after that: the difference that React reports, what it asks of the DOM for the last one, and the
page after it. The nodes of the server have the numbers from 1 on, in the order of the document. -/
def visit (server client : Tree) (later : List Tree := []) : Option (String × List String × String) := (parse (html server)).map fun items =>
  let (root, ops, difference) := hydrateRoot items client
  let step := fun ((root, page, _) : Root × Option Dom × List Op) (t : Tree) => let (root, ops) := root.render t; (root, run page ops, ops)
  let (_, page, ops) := later.foldl step (root, run (some (load items)) ops, ops)
  (match difference with | none => "none" | some .text => "text" | some .html => "HTML" | some .update => "update", ops.map opText, inside page)

def same (t : Tree) (later : List Tree := []) : Option (String × List String × String) := visit t t later
def p (texts : List String) (attributes : List (String × Value) := []) : Tree := element "p" attributes (.list (texts.map text))

/-! ## The same tree -/

-- nothing is reported, and nothing is asked
#guard same (p ["a", "b"]) = some ("none", [], "<p>a<!-- -->b</p>")
#guard same (element "ul" [] (.list [item "a", item "b"])) = some ("none", [], "<ul><li>a</li><li>b</li></ul>")
-- a later render asks for what it asks for on a page of React's own. The text `b` has the number 4, since the comment has one, too. The comment stays
#guard same (p ["a", "b"]) [p ["a", "c", "d"]] = some ("none", ["5 = 'd'", "4 is 'c'", "5 to the end of 1"], "<p>a<!-- -->c|d</p>")
#guard last [p ["a", "b"], p ["a", "c", "d"]] = (["4 = 'd'", "2 is 'c'", "4 to the end of 3"], "<p>a|c|d</p>")
-- and it stays when both texts have gone
#guard same (p ["a", "b"]) [p []] = some ("none", ["2 out of 1", "4 out of 1"], "<p><!-- --></p>")

/-! ## A difference -/

-- all that the server has sent goes, and the tree is rendered as on a new page
#guard visit (element "div" [] (.list [p ["a"], p ["b"]])) (element "div" [] (.list [p ["a"], p ["c"]])) =
  some ("text", ["6 = 'a'", "7 = <p>", "6 to the end of 7", "8 = 'c'", "9 = <p>", "8 to the end of 9", "10 = <div>", "7 to the end of 10", "9 to the end of 10", "0 has ''", "10 to the end of 0"],
    "<div><p>a</p><p>c</p></div>")
-- another tag, a node too many, and one that is missing
#guard (visit (element "div" [] (p [])) (element "div" [] (element "i" [] .nothing))).map (·.1) = some "HTML"
#guard (visit (element "div" [] (.list [p [], p []])) (element "div" [] (p []))).map (·.1) = some "HTML"
#guard (visit (element "div" [] .nothing) (element "div" [] (p []))).map (·.1) = some "HTML"

/-! ## What React doesn't see

On each of these pages something else stays than the tree says. React reports nothing, and a later render of the same tree asks for nothing. `theorem server_none` says exactly when that is so. -/

/-- No difference, by `theorem server_none`. -/
theorem none_of {u t : Tree} (described : u.isDescribed = true) (fits : u.fits ["div"] = true) (proper : t.Proper) (number : t ≠ .number .nan) (h : t.Accepts true false (nodes u)) :
    ∃ items, parse (html u) = some items ∧ (hydrateRoot items t).2.2 = none := by
  obtain ⟨items, e, iff⟩ := server_none described fits proper
  exact ⟨items, e, iff.2 ⟨number, _, [], (List.append_nil _).symm, h⟩⟩

-- **other attributes.** The one of the server stays until the property changes
def titled (s : Units) : Tree := p [] [("title", .text s)]
#guard visit (titled "server") (titled "browser") [titled "browser"] = some ("none", [], "<p title='server'></p>")
#guard visit (titled "server") (titled "browser") [titled "later"] = some ("none", ["1: title='later'"], "<p title='later'></p>")
-- whatever they are
example (server browser : Units) : (titled browser).Accepts true false (nodes (titled server)) := by
  unfold titled p element nodes Tree.Accepts; exact ⟨[], _, _, rfl, nofun, by simp [onlyOf, Tree.Accepts, AllAccept, nodes, nodesOf]⟩

-- **elements in the place of a text**, when all texts together are the same
#guard visit (element "p" [] (.list [text "Hello ", element "b" [] (text "world")])) (element "p" [] (text "Hello world")) = some ("none", [], "<p>Hello <b>world</b></p>")
-- **elements at the top of the page that are there in addition.** They stay until React empties the container, as it does before a tree that comes after nothing. Further inside that is a difference,
-- and so is a text before an element
#guard visit (.list [element "b" [] .nothing, p []]) (p []) [element "i" [] .nothing] = some ("none", ["3 = <i>", "2 out of 0", "3 to the end of 0"], "<b></b><i></i>")
#guard visit (.list [element "b" [] .nothing, p []]) (p []) [.nothing, element "i" [] .nothing] = some ("none", ["3 = <i>", "0 has ''", "3 to the end of 0"], "<i></i>")
#guard (visit (.list [text "a", p []]) (p [])).map (·.1) = some "HTML"

-- **what is meant so:** another text right in an element with `suppressHydrationWarning`, and not further inside
def quiet (content : Tree) : Tree := element "p" [("suppressHydrationWarning", .bool true)] content
#guard visit (quiet (text "12:00")) (quiet (text "12:01")) [quiet (text "12:01")] = some ("none", [], "<p>12:00</p>")
#guard (visit (quiet (element "b" [] (text "12:00"))) (quiet (element "b" [] (text "12:01")))).map (·.1) = some "text"
-- for any two texts
example (server browser : Units) : (quiet (.text browser)).Accepts true false (nodes (quiet (.text server))) := by
  unfold quiet element nodes Tree.Accepts; exact ⟨[], _, _, rfl, nofun, .inl rfl⟩

/-! ## Trees of which the theorems say nothing -/

-- **elements that can't stand where they are.** Of a `<p>` in a `<p>` the parser makes three beside each other, and here it gives nothing
#guard (parse (html (element "p" [] (p ["a"])))).isNone && !(element "p" [] (p ["a"])).fits ["div"]
#guard (element "a" [] (element "div" [] (p ["a"]))).fits ["div"]
-- **elements with rules that aren't described.** Of two open `<details>` with the same name a browser closes one, and in a `<ruby>` it can close the last `<rt>`. And React passes over a hidden
-- `<input>`, and doesn't look at what is left over in a `<button>`
def open_ : Tree := element "details" [("name", .text "a"), ("open", .bool true)] .nothing
#guard open_.isDescribed && (parse (html open_)).isNone && !open_.fits ["div"]
#guard !(element "ruby" [] (.list [text "a", element "rt" [] (text "b")])).fits ["div"]
#guard (parse "<div><input type=\"hidden\"><b></b></div>").isNone && (parse "<button><b></b></button>").isNone
-- **capital letters.** React doesn't know that a `BR` has no content, and writes an end tag, of which the parser makes another `br`
#guard toString (shown.name (html (element "BR" [] .nothing))) = "<BR></BR>" && (parse (html (element "BR" [] .nothing))).isNone && !(element "BR" [] .nothing).fits ["div"]
-- **a `pre` with a line break first.** The server writes one more, but only where the content is one text. Otherwise React finds a difference on every page
def pre (content : Tree) : Tree := element "pre" [] content
#guard same (pre (text "\na")) = some ("none", [], "<pre>\na</pre>")
#guard (same (pre (.list [text "\na"]))).map (·.1) = some "text"
#guard (pre (text "\na")).fits ["div"] && !(pre (.list [text "\na"])).fits ["div"]
-- **line breaks of Windows.** React sees no difference, and the page has another text than after `createRoot`
#guard same (p ["a\r\nb"]) [p ["a\r\nb"]] = some ("none", [], "<p>a\nb</p>")
#guard !(p ["a\r\nb"]).fits ["div"] && !(titled "a\r").fits ["div"]
-- **attributes that only a server writes.** Nothing is reported, and the attribute stays when the property has gone
def video (muted : Bool) : Tree := element "video" [("muted", .bool muted)] .nothing
#guard same (video true) [video false] = some ("none", [], "<video muted=''></video>")
#guard (video true).fits ["div"] && !(video true).hasSameAttributes && (video false).hasSameAttributes
#guard page (video true) = "<video></video>"
-- **attributes with a namespace.** The parser gives them none in HTML. So when the property changes React sets another attribute beside the one of the server
def english : Tree := p [] [("xmlLang", .text "en")]
#guard same english [p [] [("xmlLang", .text "de")]] = some ("none", ["1: xml:lang='de' with a namespace"], "<p xml:lang='en' xml:lang='de'></p>")
def spaces : List Item → List (Option String)
  | [.element _ attributes _] => attributes.map (·.space)
  | _ => []
#guard (parse (html english)).map spaces = some [none] && spaces (withComments false (nodes english)) = [some xml]
#guard english.fits ["div"] && !english.hasSameAttributes
-- **two properties for one attribute.** The parser takes the first one, and React in a browser the last one
def twice : Tree := p [] [("className", .text "a"), ("class", .text "b")]
#guard same twice = some ("none", [], "<p class='a'></p>") && page twice = "<p class='b'></p>"
-- ***NaN* alone.** React asks with `!==` whether the tree is still the one that it was given, and `NaN !== NaN`. So it throws the page away, and says that there was an update before it began
#guard same (.number .nan) = some ("update", ["2 = 'NaN'", "0 has ''", "2 to the end of 0"], "NaN")
#guard same (.list [.number .nan]) = some ("none", [], "NaN")

/-! ## Wrong versions for which the theorems would be false -/

-- `parse_html`: without the comment two texts are one
#guard (parse "<p>ab</p>").map (all false) = some "<p>ab</p>" && page (p ["a", "b"]) = "<p>a|b</p>"
-- `server_none`: with another tag, or with another text, nothing else is taken
example : ¬ (element "i" [] .nothing).Accepts true false (nodes (element "b" [] .nothing)) := by
  unfold element nodes Tree.Accepts; rintro ⟨over, _, _, e, -⟩; cases over <;> simp at e; exact absurd e.1 (by decide)
example : ¬ (text "a").Accepts true false (nodes (text "b")) := by
  unfold text nodes Tree.Accepts; rintro ⟨over, s, e, -, h⟩
  have e : [Page.Node.text "b"] = over ++ [.text s] := e
  cases over with
  | nil => cases e; exact absurd h (by decide)
  | cons _ over => cases over <;> cases e
-- `hydrated_taken`: the text `b` is the node 4. When React doesn't count the comment before it, its fiber has the comment
def split : Dom := load [.element "p" [] [.text "a", .comment, .text "b"]]
def second (node : Nat) : Fiber := .text { index := 1, key := none, isPlaced := false } node "b" none
example : (second 4).Taken split 1 false := ⟨"b", rfl, .inr rfl⟩
example : ¬ (second 3).Taken split 1 false := fun ⟨_, h, _⟩ => nomatch (show some (⟨some 1, .comment⟩ : Page.Cell) = some ⟨some 1, .text _⟩ from h)
-- and a React that takes nothing and doesn't say so has no fibers of the tree, and not the nodes of the container (`server_right`). All that it renders later is right, since a root without fibers
-- empties the container
def idle (items : List Item) (_ : Tree) : Root × List Op × Option Difference := ({ next := 1 + sizeOfAll items }, [], none)
#guard (showsAll (idle [] (p [])).1.fibers).length = 0 && (nodes (p [])).length = 1
-- `hydrated_asks`: one that counts from 1 again gives a new node the number of an old one. It asks for the same as after `createRoot` all the same, but for the numbers
def taken : Root := (hydrateRoot [.element "p" [] []] (p [])).1
def again : Root := { taken with next := 1 }
def two : Tree := .list [p [], p []]
#guard taken.next = 1 + sizeOfAll [.element "p" [] []] && again.next ≠ 1 + sizeOfAll [.element "p" [] []]
#guard (taken.render two).2.map opText = ["2 = <p>", "2 to the end of 0"] && (again.render two).2.map opText = ["1 = <p>", "1 to the end of 0"]
-- `hydrated_renders`: and the DOM can't make that node
#guard inside (run (some (load [.element "p" [] []])) (taken.render two).2) = "<p></p><p></p>"
#guard inside (run (some (load [.element "p" [] []])) (again.render two).2) = "an error"
-- `difference_right`: one that changes the text of the server, and has no fiber for it. The page is right, and it's right after every later render. But this isn't what a new root does, and the node
-- in the container is none of its own
def fresh : Root × List Op := ({ next := 2 } : Root).render (text "b")
def patched : Root × List Op := ({ next := 2 }, [.data 1 "b"])
#guard inside (run (some (load [.text "a"])) fresh.2) = "b" && inside (run (some (load [.text "a"])) patched.2) = "b"
#guard inside (run (some (load [.text "a"])) (patched.2 ++ (patched.1.render (text "c")).2)) = "c"
#guard fresh.2.map opText = ["2 = 'b'", "0 has ''", "2 to the end of 0"] && patched.2.map opText = ["1 is 'b'"]
#guard hostsOf fresh.1.fibers = [2] && hostsOf patched.1.fibers = []
-- and when the container isn't emptied, both trees are there
#guard inside (run (some (load [.text "a"])) (fresh.2.filter fun op => !(op matches .content 0 _))) = "a|b"

end Example.ReactHydration
