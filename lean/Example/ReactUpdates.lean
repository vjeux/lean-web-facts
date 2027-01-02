import Example.ReactNodes
import ReactDom.Renders

/-!
# What React does to a page when it renders again

Some trees that are rendered into the same container, one after the other, with what `ReactDom.Page.Root.render` asks of the DOM for the last one, and what is on the page then.
-/

namespace Example.ReactUpdates

open ReactDom ReactDom.Page Example.ReactNodes

def opText : Op → String
  | .createElement n tag => s!"{n} = <{Facts.Source.toText tag}>"
  | .createText n s => s!"{n} = '{Facts.Source.toText s}'"
  | .append p n => s!"{n} to the end of {p}"
  | .insertBefore p n b => s!"{n} before {b} in {p}"
  | .remove p n => s!"{n} out of {p}"
  | .change n (.set name value) => s!"{n}: {Facts.Source.toText name}='{Facts.Source.toText value}'"
  | .change n (.setNS _ name value) => s!"{n}: {Facts.Source.toText name}='{Facts.Source.toText value}' with a namespace"
  | .change n (.remove name) => s!"{n}: no {Facts.Source.toText name}"
  | .content n s => s!"{n} has '{Facts.Source.toText s}'"
  | .data n s => s!"{n} is '{Facts.Source.toText s}'"

/-- What is asked for the last tree, and the page after it. -/
def last (ts : List Tree) : List String × String :=
  let step := fun ((root, page, _) : Root × Option Dom × List Op) (t : Tree) => let (root, ops) := root.render t; (root, ops.foldl (fun d op => d.bind op.on) page, ops)
  let (_, page, ops) := ts.foldl step ({}, some (container []), [])
  (ops.map opText, match page.map (fun d : Dom => d.look 100 0) with | some (.element _ _ children) => shown children | _ => "an error")

def item (key : String) : Tree := .element "li" (some key) [] (text key)
def list (keys : List String) : Tree := element "ul" [] (.list (keys.map item))

-- the first render makes each element after its children, and puts the whole into the container at the end
#guard last [list ["a", "b"]] =
  (["1 = <li>", "1 has 'a'", "2 = <li>", "2 has 'b'", "3 = <ul>", "1 to the end of 3", "2 to the end of 3", "0 has ''", "3 to the end of 0"], "<ul><li>a</li><li>b</li></ul>")
-- the same again asks for nothing
#guard last [list ["a", "b"], list ["a", "b"]] = ([], "<ul><li>a</li><li>b</li></ul>")
-- an element with a key stays the same one, wherever it goes
#guard last [list ["a", "b", "c"], list ["c", "a", "b"]] = (["1 to the end of 4", "2 to the end of 4"], "<ul><li>c</li><li>a</li><li>b</li></ul>")
#guard last [list ["a", "b", "c"], list ["b", "x", "c"]] = (["5 = <li>", "5 has 'x'", "1 out of 4", "5 before 3 in 4"], "<ul><li>b</li><li>x</li><li>c</li></ul>")
-- another tag makes another element, and a text stays and gets other data
#guard last [.list [element "b" [] .nothing, text "x"], .list [element "i" [] .nothing, text "y"]] = (["3 = <i>", "1 out of 0", "3 before 2 in 0", "2 is 'y'"], "<i></i>y")

/-! ## Where a page isn't what the last tree says

React asks for keys that are different, and two properties for the same attribute are a mistake, too. `theorem renders_right` leaves these trees out with `Tree.Proper`. Without that it would be false, as
each of them shows. -/

#guard decide (list ["a", "b", "c"]).Proper
#guard !decide (list ["a", "b", "b"]).Proper
#guard !decide (element "p" [("className", .text "a"), ("class", .text "b")] .nothing).Proper
-- the same key in two lists is no mistake, and neither are two children without one
#guard decide (Tree.list [list ["a"], list ["a"], text "x", text "x"]).Proper

-- of two with the same key, one stays on the page for ever
#guard (last [.list [item "a", item "b", item "b"], .list [item "z", item "b"]]).2 = "<li>b</li><li>z</li><li>b</li>"
-- `className` goes, and takes with it what `class` has said
#guard (last [element "p" [("className", .text "a"), ("class", .text "b")] .nothing, element "p" [("class", .text "b")] .nothing]).2 = "<p></p>"
#guard page (element "p" [("class", .text "b")] .nothing) = "<p class='b'></p>"
-- an attribute can be at another place than after a first render, which is no mistake
#guard (last [element "p" [("title", .text "a"), ("id", .text "b")] .nothing, element "p" [("id", .text "b")] .nothing, element "p" [("title", .text "a"), ("id", .text "b")] .nothing]).2 =
  "<p id='b' title='a'></p>"

end Example.ReactUpdates
