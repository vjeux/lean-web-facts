import ReactDom.Nodes

/-!
# What React puts on a page

Some trees with the nodes that `ReactDom.Page.nodes` has for them, and some that it doesn't speak of.
-/

namespace Example.ReactNodes

open ReactDom ReactDom.Page EcmaEngine

def element (tag : String) (attributes : List (String × Value)) (content : Tree) : Tree := .element tag none (attributes.map fun a => (a.1, a.2)) content
def text (s : String) : Tree := .text s
def number (n : Nat) : Tree := .number (.ofRat n)

/-- The nodes as a text that is easy to read: two texts beside each other have a bar between them. -/
partial def shown (ns : List Page.Node) : String := go ns
where
  go : List Page.Node → String
    | [] => ""
    | .text a :: .text b :: ns => name a ++ "|" ++ go (.text b :: ns)
    | .text a :: ns => name a ++ go ns
    | .element tag attributes children :: ns =>
      s!"<{name tag}{String.join (attributes.map fun a => s!" {name a.name}='{name a.value}'")}>{go children}</{name tag}>" ++ go ns
  name (s : Units) : String := Facts.Source.toText s

def page (t : Tree) : String := shown (nodes t)

-- each text has a node of its own, and an empty one has none
#guard page (element "p" [] (.list [text "a", text "", number 0, .bool true, .nothing, text "b"])) = "<p>a|0|b</p>"
-- a fragment and a list are only what is in them
#guard page (.list [.fragment none (text "a"), element "br" [] .nothing, .list [.list [text "b"]]]) = "a<br></br>b"
-- small letters, other names, and values that take an attribute away
#guard page (element "Main" [("className", .text "x"), ("viewBox", .number (.ofRat 5)), ("title", .bool true), ("aria-hidden", .bool true), ("onClick", .code), ("hidden", .text "")] .nothing) =
  "<main class='x' viewbox='5' aria-hidden='true'></main>"
-- two properties with the same attribute: the later one says what it is, and the first one where
#guard page (element "a" [("className", .text "x"), ("href", .text ""), ("class", .text "y")] .nothing) = "<a class='y' href=''></a>"
#guard page (element "a" [("className", .text "x"), ("class", .bool true)] .nothing) = "<a></a>"
-- a link runs no code
#guard page (element "a" [("href", .text " JAVA\nscript:f()")] .nothing) = "<a href='javascript:throw new Error('React has blocked a javascript: URL as a security precaution.')'></a>"

def isSpokenOf (t : Tree) : Bool := t.isDescribed && t.isOnPage
#guard isSpokenOf (element "p" [("title", .text "a")] (text "b"))
-- an error in React, a tag that isn't described, the same one for the browser, and a ref
#guard !isSpokenOf (element "br" [] (.bool false))
#guard !isSpokenOf (element "select" [] .nothing)
#guard !isSpokenOf (element "SELECT" [] .nothing)
#guard !isSpokenOf (element "p" [("ref", .code)] .nothing)

end Example.ReactNodes
