import ReactDom.Html

/-!
# What is on the page after React DOM 19.3.1 has rendered a tree

`nodes` says which nodes the container has after `createRoot(container).render(tree)`, in a document of HTML. What was in the container before is gone (line 9922). Beside each rule stands where React
has it: the line in `react-dom-client.production.js` of version 19.3.1, as npm has it.

It speaks of the trees of `Html.lean`, but for two things that are about events and refs (`Tree.isOnPage`). What React keeps for itself isn't here: its listeners at the container, and the properties
that it gives to nodes, such as `onclick`.

`lake exe react-dom-check page` holds this against React itself with random trees (spec 031 FR7).
-/

namespace ReactDom.Page

open EcmaEngine

/-- An attribute of an element: its namespace when it has one, its name with the prefix, and its text. -/
structure Attribute where
  space : Option String := none
  name : Units
  value : Units
deriving DecidableEq

/-- A node of the page. -/
inductive Node where
  | text (data : Units)
  | element (tag : Units) (attributes : List Attribute) (children : List Node)
deriving Inhabited

/-! ## Attributes, as the DOM has them -/

/-- The list where the first attribute that `p` is true of has another text, or with `new` at the end. -/
def setFirst (p : Attribute → Bool) (new : Attribute) : List Attribute → List Attribute
  | [] => [new]
  | a :: as => if p a then { a with value := new.value } :: as else a :: setFirst p new as

/-- `element.setAttribute(name, value)` for an element of HTML: its name gets small letters. -/
def setAttribute (name value : Units) : List Attribute → List Attribute :=
  setFirst (·.name == name.map small) { name := name.map small, value }

/-- `element.setAttributeNS(space, name, value)` -/
def setAttributeNS (space : String) (name value : Units) : List Attribute → List Attribute :=
  setFirst (fun a => a.space == some space && a.name == name) { space := some space, name, value }

/-- `element.removeAttribute(name)` for an element of HTML -/
def removeAttribute (name : Units) (as : List Attribute) : List Attribute := as.eraseP (·.name == name.map small)

/-- What is asked of an element for one attribute. -/
inductive Change where
  | set (name value : Units)
  | setNS (space : String) (name value : Units)
  | remove (name : Units)

def Change.on : Change → List Attribute → List Attribute
  | .set name value => setAttribute name value
  | .setNS space name value => setAttributeNS space name value
  | .remove name => removeAttribute name

/-! ## Attributes, as React sets them -/

def xlink : String := "http://www.w3.org/1999/xlink"
def xml : String := "http://www.w3.org/XML/1998/namespace"

/-- The names that React writes with a namespace, line 14639. -/
def withSpace : List (String × String × String) := [
  ("xlinkActuate", xlink, "xlink:actuate"), ("xlinkArcrole", xlink, "xlink:arcrole"), ("xlinkRole", xlink, "xlink:role"), ("xlinkShow", xlink, "xlink:show"), ("xlinkTitle", xlink, "xlink:title"),
  ("xlinkType", xlink, "xlink:type"), ("xmlBase", xml, "xml:base"), ("xmlLang", xml, "xml:lang"), ("xmlSpace", xml, "xml:space")]

/-- The attribute that a property is for. This depends on the name of the property alone. -/
structure Way where
  space : Option String := none
  name : Units
  /-- What the text of the attribute is for an element with this tag and for this value, or nothing when the attribute goes. -/
  text : Units → Value → Option Units

/-- The text of an address, line 14438: an empty one stays on a link only. -/
def addressText (name tag : Units) (value : Value) : Option Units :=
  if value.isEmpty && !(tag == ("a" : Units) && name == ("href" : Units)) then none else value.text?.map safeUrl

/-- An attribute that is there or not. -/
def flagIf (value : Value) : Option Units := if value.isTrue && !value.isCode then some [] else none

/-- `cols` and its like, line 14613 -/
def positiveText : Value → Option Units
  | .number x => if Binary64.lt x (.ofRat 1) || x == .nan then none else some (numberText x)
  | _ => none

/-- `rowSpan` and `start`, line 14625 -/
def numberOnly : Value → Option Units
  | .number x => if x == .nan then none else some (numberText x)
  | _ => none

/-- The names in the `switch` of `setProp`, line 14406. For some of them React does nothing to the attributes: `multiple` and `muted` are properties of the node. -/
def wayOf (name : Units) : Option Way :=
  if name == ("className" : Units) then some { name := "class", text := fun _ v => v.text? }
  else if name == ("tabIndex" : Units) then some { name := "tabindex", text := fun _ v => v.text? }
  else if isOneOf name plainNames || name == ("data" : Units) then some { name, text := fun _ v => v.text? }
  else if isOneOf name sources then some { name, text := addressText name }
  else if isOneOf name urls then some { name, text := fun _ v => v.text?.map safeUrl }
  else if isOneOf name ["multiple", "muted", "autoFocus", "innerText", "textContent"] || isOneOf name unwritten then none
  else if name == ("xlinkHref" : Units) then some { space := xlink, name := "xlink:href", text := fun _ v => v.text?.map safeUrl }
  else if isOneOf name withBooleans then some { name, text := fun _ v => v.anyText? }
  else if isOneOf name flags then some { name, text := fun _ v => flagIf v }
  else if isOneOf name flagsOrTexts then some { name, text := fun _ v => match v with | .bool _ => flagIf v | _ => v.text? }
  else if isOneOf name positives then some { name, text := fun _ v => positiveText v }
  else if isOneOf name numbers then some { name, text := fun _ v => numberOnly v }
  else match withSpace.find? fun (n, _) => name == (n : Units) with
    | some (_, space, name) => some { space, name, text := fun _ v => v.text? }
    | none =>
      if isOfHandler name then none
      -- `setValueForAttribute`, line 1125
      else if !isSafeName (aliasOf name) then none
      else some { name := aliasOf name, text := fun _ v => if isOneOf (((aliasOf name).map small).take 5) dataOrAria then v.anyText? else v.text? }

/-- `setProp`, line 14406: what React asks of an element for one of its properties. Where there is no text, it takes the attribute away. -/
def setProp (tag name : Units) (value : Value) : Option Change :=
  (wayOf name).map fun w => match w.text tag value, w.space with
    | some s, none => .set w.name s
    | some s, some space => .setNS space w.name s
    | none, _ => .remove w.name

/-- *null* or *undefined* -/
def isNothing : Value → Bool
  | .nothing => true
  | _ => false

/-- `setInitialProperties`, line 14803: one property after the other, without those that are *null* or *undefined*. -/
def initialChanges (tag : Units) (properties : List (Units × Value)) : List Change :=
  properties.filterMap fun p => if isNothing p.2 then none else setProp tag p.1 p.2

def attributesOf (tag : Units) (properties : List (Units × Value)) : List Attribute := (initialChanges tag properties).foldl (fun as c => c.on as) []

/-! ## Nodes -/

/-- An empty text makes no node, line 3718. The same is so where a text is all that an element has: there React sets `textContent`, line 1432. -/
def textNode (s : Units) : List Node := if s.isEmpty then [] else [.text s]

mutual
/-- The nodes of a tree. Each text has a node of its own, also where two stand beside each other. `createElement` makes small letters of the tag, line 8523. -/
def nodes : Tree → List Node
  | .nothing | .bool _ => []
  | .text s => textNode s
  | .number x => textNode (numberText x)
  | .fragment _ content => nodes content
  | .list items => nodesOf items
  | .element tag _ attributes content => [.element (tag.map small) (attributesOf tag attributes) (nodes content)]
def nodesOf : List Tree → List Node
  | [] => []
  | t :: ts => nodes t ++ nodesOf ts
end

/-! ## Which trees are spoken of -/

/-- Tags that aren't described yet, in small letters: for React `SELECT` is a tag like any other, and the browser makes the same element of it as of `select`. A script would run, and of two open
`details` with the same name the browser closes one. -/
def notOnPage : List String := notYet ++ ["details", "iframe"]

/-- What isn't described yet of attributes: a `ref`, which React calls or sets, a function that runs when a form is sent, and an element that was made with `is`. With a property `hasOwnProperty` React
throws an error, since it calls that of the properties (line 15029). -/
def isAttributeOnPage (name : Units) (value : Value) : Bool :=
  name != ("hasOwnProperty" : Units) && match value with
  | .nothing => true
  | .code => !isOneOf name ["ref", "action", "formAction"]
  | _ => !isOneOf name ["ref", "is"]

/-- React focuses a button with `autoFocus` when it's on the page, line 9203, and that isn't described. -/
def isFocused (tag name : Units) (value : Value) : Bool := tag == ("button" : Units) && name == ("autoFocus" : Units) && value.isTrue

mutual
/-- Whether `nodes` speaks of a tree that `html` speaks of. -/
def _root_.ReactDom.Tree.isOnPage : Tree → Bool
  | .nothing | .bool _ | .text _ | .number _ => true
  | .fragment _ content => content.isOnPage
  | .list items => areOnPage items
  | .element tag _ attributes content => !isOneOf (tag.map small) notOnPage && attributes.all (fun a => isAttributeOnPage a.1 a.2 && !isFocused tag a.1 a.2) && content.isOnPage
def areOnPage : List Tree → Bool
  | [] => true
  | t :: ts => t.isOnPage && areOnPage ts
end

end ReactDom.Page
