import ReactDom.Nodes

/-!
# What a browser makes of the HTML that a server has written

`parse` is the part of the parser of the HTML standard (§13.2) that the texts of `html` come through: start tags with their attributes, end tags, texts with the character references that React writes,
and the comment between two texts. It goes through the text one code unit after the other, as the standard does, and beside each rule stands its part there. Where the parser does something else than
to put a new element into the current one, as for a `<p>` in a `<p>`, this gives nothing. So it does for most of what `html` never writes, and it reads the rest as the standard does, such as `<p/>`.

`withComments` says which nodes that should be, and `Tree.fits` and `Tree.hasSameAttributes` for which trees they are. `lake exe react-dom-check hydrate` holds `parse` against the parser of jsdom
(spec 031 FR7).

Not here: a server sends bytes, and half of a surrogate pair is U+FFFD after that. Browsers have a limit for how many elements are inside each other, and WebKit makes several texts of a very long one.
And where the header of a page has a Content-Security-Policy, a browser empties the attribute `nonce` (§2.5.6).
-/

namespace ReactDom.Page

/-- A node that the parser makes. -/
inductive Item where
  | text (data : Units)
  /-- `<!-- -->` -/
  | comment
  | element (tag : Units) (attributes : List Attribute) (children : List Item)
deriving Inhabited

namespace Parser

/-! ## Where an element can stand -/

/-- Tags with rules of their own in §13.2.6.4.7 that aren't written here. And of two open `details` with the same name the browser closes one, §4.11.1. -/
def unread : List String := ["html", "head", "body", "basefont", "bgsound", "button", "details", "form", "frame", "frameset", "iframe", "image", "img", "input", "link", "math", "meta", "noembed",
  "noframes", "noscript", "object", "option", "plaintext", "rb", "rp", "rt", "rtc", "script", "select", "style", "svg", "template", "textarea", "title", "xmp"]

/-- What can stand in the parts of a table, §13.2.6.4.9 to 14. Around it the parser would add what is missing, and put everything else before the table. -/
def parts : List (List String × List String) :=
  [(["table"], ["caption", "colgroup", "tbody", "thead", "tfoot"]), (["tbody", "thead", "tfoot"], ["tr"]), (["tr"], ["td", "th"]), (["colgroup"], ["col"])]

def headings : List String := ["h1", "h2", "h3", "h4", "h5", "h6"]

/-- Before these a `p` is closed. -/
def blocks : List String := headings ++ ["address", "article", "aside", "blockquote", "center", "dd", "dialog", "dir", "div", "dl", "dt", "fieldset", "figcaption", "figure", "footer",
  "header", "hgroup", "hr", "li", "listing", "main", "menu", "nav", "ol", "p", "pre", "search", "section", "summary", "table", "ul"]

/-- Whether the parser puts an element with this tag into the current one and does nothing else, §13.2.6.4.7. `stack` has the tags of the elements that are open, the current one first. In a few places
the parser does no more, and this says no: where an `object` or a cell is between an `a` and the next one, for example. -/
def comesInto (stack : List Units) (tag : Units) : Bool :=
  let isIn (names : List String) := isOneOf (stack.headD []) names
  let isOpen (names : List String) := stack.any (isOneOf · names)
  !isOneOf tag unread && match parts.find? (isIn ·.1) with
  | some (_, inside) => isOneOf tag inside
  | none => !parts.any (isOneOf tag ·.2) && !(isOneOf tag blocks && isOpen ["p"]) && !(isOneOf tag headings && isIn headings) && !(isOneOf tag ["a"] && isOpen ["a"]) &&
    !(isOneOf tag ["nobr"] && isOpen ["nobr"]) && !(isOneOf tag ["li"] && isOpen ["li"] && !isIn ["ul", "ol", "menu"]) && !(isOneOf tag ["dd", "dt"] && isOpen ["dd", "dt"] && !isIn ["dl"])

/-- White space of HTML. Only this can stand between the parts of a table, §13.2.6.4.10. -/
def isSpace (u : Nat) : Bool := u == 0x20 || u == 0x09 || u == 0x0A || u == 0x0C

/-- Whether a character can stand in an element with this tag. -/
def holds (tag : Units) (u : Nat) : Bool := isSpace u || !parts.any (isOneOf tag ·.1)

/-! ## The states -/

/-- An element that is open. Of what is in it the last node stands first. -/
structure Open where
  tag : Units
  attributes : List Attribute := []
  children : List Item := []

/-- Where the tokenizer is, with what it has read there: the states of §13.2.5. -/
inductive At where
  /-- “data state”. A line break right behind `<pre>` is passed over. -/
  | data (skipsLine : Bool := false)
  /-- “tag open state” -/
  | tagOpen
  /-- “markup declaration open state” and those for a comment, with what has to come yet of `<!-- -->` -/
  | comment (rest : Units)
  /-- “tag name state” for an end tag -/
  | endTag (name : Units)
  /-- “tag name state” for a start tag -/
  | startTag (name : Units)
  /-- “before attribute name state”. Behind a value, in the “after attribute value (quoted) state”, the same happens. -/
  | beforeName (o : Open)
  /-- “attribute name state” -/
  | name (o : Open) (name : Units)
  /-- “before attribute value state” -/
  | beforeValue (o : Open) (name : Units)
  /-- “attribute value (double-quoted) state” -/
  | value (o : Open) (name value : Units)
  /-- “self-closing start tag state” -/
  | closing (o : Open)

structure State where
  at_ : At := .data
  /-- What has been read of a character reference, behind its `&`. -/
  reference : Option Units := none
  /-- The elements that are open, the current one first. -/
  stack : List Open

/-! ## The nodes -/

/-- A node for the current element. -/
def State.insert (s : State) (i : Item) : Option State := match s.stack with
  | [] => none
  | o :: os => some { stack := { o with children := i :: o.children } :: os }

/-- “insert a character”, §13.2.6.1: a text that is last gets it. -/
def addUnit (u : Nat) : List Item → List Item
  | .text s :: is => .text (s ++ [u]) :: is
  | is => .text [u] :: is

/-- A character that is no markup: one of an attribute's value, or one of a text, where U+0000 is left out. -/
def State.add (s : State) (u : Nat) : Option State := match s.at_, s.stack with
  | .value o name value, _ => some { s with at_ := .value o name (value ++ [if u == 0 then 0xFFFD else u]) }
  | .data skipsLine, o :: os =>
    if !holds o.tag u then none
    else if skipsLine && u == 0x0A || u == 0 then some { stack := o :: os }
    else some { stack := { o with children := addUnit u o.children } :: os }
  | _, _ => none

/-- A start tag. An element that has no content is closed at once. -/
def State.start (s : State) (o : Open) : Option State :=
  if !comesInto (s.stack.map (·.tag)) o.tag then none
  else if isOneOf o.tag voidTags then s.insert (.element o.tag o.attributes [])
  else some { at_ := .data (isOneOf o.tag ["pre", "listing"]), stack := o :: s.stack }

/-- An end tag closes the current element, when it's for that one. -/
def State.finish (s : State) (tag : Units) : Option State := match s.stack with
  | o :: p :: os => if o.tag == tag then some { stack := { p with children := .element o.tag o.attributes o.children.reverse :: p.children } :: os } else none
  | _ => none

/-- Of two attributes with the same name the first one counts, §13.2.5.33. -/
def Open.with (o : Open) (name value : Units) : Open := if o.attributes.any (·.name == name) then o else { o with attributes := o.attributes ++ [{ name, value }] }

/-! ## One code unit after the other -/

/-- The character references that React writes, §13.2.5.72 to 80. -/
def references : List (String × Nat) := [("quot", 0x22), ("amp", 0x26), ("#x27", 0x27), ("lt", 0x3C), ("gt", 0x3E)]

/-- What the tokenizer does with the next code unit. Of names only those are read that React writes. So a tag has no letters but those from A to Z: React compares tags with `toLowerCase`, which makes
a `k` of U+212A, too, and the parser doesn't. -/
def step (s : State) (u : Nat) : Option State :=
  let to (at_ : At) : Option State := some { s with at_ }
  match s.reference with
  | some r => if u == 0x3B then (references.find? fun a => r == (a.1 : Units)).bind fun a => { s with reference := none }.add a.2 else some { s with reference := some (r ++ [u]) }
  | none => match s.at_ with
    | .data _ => if u == 0x3C then to .tagOpen else if u == 0x26 then some { s with at_ := .data, reference := some [] } else s.add u
    | .tagOpen => if u == 0x21 then to (.comment "-- -->") else if u == 0x2F then to (.endTag []) else if isUpper u || isLower u then to (.startTag [small u]) else none
    | .comment (c :: rest) => if u != c then none else if rest.isEmpty then s.insert .comment else to (.comment rest)
    | .comment [] => none
    | .endTag name => if u == 0x3E then s.finish name else if isValidTag (name ++ [u]) then to (.endTag (name ++ [small u])) else none
    | .startTag name =>
      if u == 0x20 then to (.beforeName { tag := name }) else if u == 0x2F then to (.closing { tag := name }) else if u == 0x3E then s.start { tag := name }
      else if isValidTag (name ++ [u]) then to (.startTag (name ++ [small u])) else none
    | .beforeName o => if u == 0x20 then to (.beforeName o) else if u == 0x2F then to (.closing o) else if u == 0x3E then s.start o else if continuesName u then to (.name o [small u]) else none
    | .name o name => if u == 0x3D then to (.beforeValue o name) else if continuesName u then to (.name o (name ++ [small u])) else none
    | .beforeValue o name => if u == 0x22 then to (.value o name []) else none
    | .value o name value => if u == 0x22 then to (.beforeName (o.with name value)) else if u == 0x26 then some { s with reference := some [] } else s.add u
    | .closing o => if u == 0x3E then s.start o else none

/-- All code units of a text. U+000D, and U+000D with U+000A behind it, are U+000A for the parser, §13.2.3.5. -/
def run (s : State) : Units → Option State
  | [] => some s
  | 0x0D :: 0x0A :: us => (step s 0x0A).bind (run · us)
  | 0x0D :: us => (step s 0x0A).bind (run · us)
  | u :: us => (step s u).bind (run · us)

end Parser

open Parser in
/-- The nodes that the parser makes of a text in a `div` of a page. -/
def parse (us : Units) : Option (List Item) := match run { stack := [{ tag := "div" }] } us with
  | some { at_ := .data _, reference := none, stack := [o] } => some o.children.reverse
  | _ => none

/-! ## What it should make of `html` -/

mutual
def Node.item : Node → Item
  | .text s => .text s
  | .element tag attributes children => .element tag attributes (withComments false children)
/-- Nodes with a comment between two texts beside each other, which a server writes so that they stay two (`pushTextInstance`). `afterText` says whether a text stands before them. -/
def withComments (afterText : Bool) : List Node → List Item
  | [] => []
  | .text s :: ns => (if afterText then [.comment] else []) ++ .text s :: withComments true ns
  | n :: ns => n.item :: withComments false ns
end

/-- What the parser leaves as it is in a text or a value. -/
def isKept (s : Units) : Bool := s.all fun u => u != 0 && u != 0x0D

mutual
/-- For which trees `parse` gives the elements and the texts that the tree says: those whose elements can stand where they are. React doesn't know that `BR` is a `br`, and the parser does. In a `pre`
the parser takes the first line break away, and the server writes one more only where the content is one text. -/
def _root_.ReactDom.Tree.fits (stack : List Units) : Tree → Bool
  | .nothing | .bool _ => true
  | .text s => isKept s && s.all (Parser.holds (stack.headD []))
  | .number x => (numberText x).all (Parser.holds (stack.headD []))
  | .fragment _ content => content.fits stack
  | .list items => allFit stack items
  | .element tag _ attributes content => tag.map small == tag && Parser.comesInto stack tag && attributes.all (fun a => isKept (a.2.anyText?.getD [])) && content.fits (tag :: stack) &&
    !(isOneOf tag ["pre", "listing"] && !beginsWithLine content && (html content).head? == some 0x0A)
def allFit (stack : List Units) : List Tree → Bool
  | [] => true
  | t :: ts => t.fits stack && allFit stack ts
end

/-- What only a server writes as an attribute: in a browser React sets a property of the element, puts the focus there, or does nothing. -/
def onlyWritten : List String := ["multiple", "muted", "autoFocus", "innerText", "textContent"]

/-- Whether the parser gives an attribute as React sets it in a browser, or none is written. A namespace is lost in HTML. -/
def isSameAttribute (name : Units) (value : Value) : Bool := (attributeText name value).isEmpty || !isOneOf name onlyWritten && (wayOf name).all (·.space.isNone)

mutual
/-- Whether all attributes are those that React sets in a browser, too. -/
def _root_.ReactDom.Tree.hasSameAttributes : Tree → Bool
  | .nothing | .bool _ | .text _ | .number _ => true
  | .fragment _ content => content.hasSameAttributes
  | .list items => haveSameAttributes items
  | .element _ _ attributes content => attributes.all (fun a => isSameAttribute a.1 a.2) && content.hasSameAttributes
def haveSameAttributes : List Tree → Bool
  | [] => true
  | t :: ts => t.hasSameAttributes && haveSameAttributes ts
end

end ReactDom.Page
