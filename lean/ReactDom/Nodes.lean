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

/-- The names that React writes with a namespace, line 14668. -/
def withSpace : List (String × String × String) := [
  ("xlinkActuate", xlink, "xlink:actuate"), ("xlinkArcrole", xlink, "xlink:arcrole"), ("xlinkRole", xlink, "xlink:role"), ("xlinkShow", xlink, "xlink:show"), ("xlinkTitle", xlink, "xlink:title"),
  ("xlinkType", xlink, "xlink:type"), ("xmlBase", xml, "xml:base"), ("xmlLang", xml, "xml:lang"), ("xmlSpace", xml, "xml:space")]

/-- The attribute gets this text, or goes where there is none. -/
def setOrRemove (name : Units) : Option Units → Change
  | some s => .set name s
  | none => .remove name

/-- `setProp`, line 14406: what React asks of an element for one of its properties. Where a value can't be a text, it takes the attribute away. -/
def setProp (tag name : Units) (value : Value) : Option Change :=
  let flag : Change := setOrRemove name (if value.isTrue && !value.isCode then some [] else none)
  if name == ("className" : Units) then setOrRemove "class" value.text?
  else if name == ("tabIndex" : Units) then setOrRemove "tabindex" value.text?
  else if isOneOf name ["dir", "role", "viewBox", "width", "height", "data"] then setOrRemove name value.text?
  -- an empty address stays on a link only
  else if isOneOf name ["src", "href"] && value matches .text [] && !(tag == ("a" : Units) && name == ("href" : Units)) then Change.remove name
  else if isOneOf name ["src", "href", "action", "formAction"] then setOrRemove name (value.text?.map safeUrl)
  else if isOneOf name ["multiple", "muted"] then none -- a property of the node, and no attribute
  else if isOneOf name ["suppressContentEditableWarning", "suppressHydrationWarning", "defaultValue", "defaultChecked", "innerHTML", "ref", "autoFocus", "innerText", "textContent"] then none
  else if name == ("xlinkHref" : Units) then some (match value.text? with | some s => .setNS xlink "xlink:href" (safeUrl s) | none => .remove "xlink:href")
  else if isOneOf name ["contentEditable", "spellCheck", "draggable", "value", "autoReverse", "externalResourcesRequired", "focusable", "preserveAlpha"] then setOrRemove name value.anyText?
  else if isOneOf name ["inert", "allowFullScreen", "async", "autoPlay", "controls", "credentialless", "default", "defer", "disabled", "disablePictureInPicture", "disableRemotePlayback",
    "formNoValidate", "hidden", "loop", "noModule", "noValidate", "open", "playsInline", "readOnly", "required", "reversed", "scoped", "seamless", "itemScope"] then flag
  else if isOneOf name ["capture", "download"] then (match value with | .bool _ => flag | _ => setOrRemove name value.text?)
  else if isOneOf name ["cols", "rows", "size", "span"] then
    setOrRemove name (match value with | .number x => if Binary64.lt x (.ofRat 1) || x == .nan then none else value.text? | _ => none)
  else if isOneOf name ["rowSpan", "start"] then setOrRemove name (match value with | .number x => if x == .nan then none else value.text? | _ => none)
  else match withSpace.find? fun (n, _) => name == (n : Units) with
    | some (_, space, name) => some (match value.text? with | some s => .setNS space name s | none => .remove name)
    | none =>
      if isOfHandler name then none else
      -- `setValueForAttribute`, line 1125
      let name := aliasOf name
      if !isSafeName name then none
      else if isOneOf ((name.map small).take 5) ["data-", "aria-"] then setOrRemove name value.anyText?
      else setOrRemove name value.text?

/-- `setInitialProperties`, line 14803: one property after the other, without those that are *null* or *undefined*. -/
def initialChanges (tag : Units) (properties : List (Units × Value)) : List Change :=
  properties.filterMap fun (name, value) => if value matches .nothing then none else setProp tag name value

def attributesOf (tag : Units) (properties : List (Units × Value)) : List Attribute := (initialChanges tag properties).foldl (fun as c => c.on as) []

/-! ## Nodes -/

/-- An empty text makes no node, line 3716. The same is so where a text is all that an element has: there React sets `textContent`, line 1432. -/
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
throws an error, since it calls that of the properties (line 15028). -/
def isAttributeOnPage (name : Units) (value : Value) : Bool :=
  name != ("hasOwnProperty" : Units) && match value with
  | .nothing => true
  | .code => !isOneOf name ["ref", "action", "formAction"]
  | _ => !isOneOf name ["ref", "is"]

mutual
/-- Whether `nodes` speaks of a tree that `html` speaks of. -/
def _root_.ReactDom.Tree.isOnPage : Tree → Bool
  | .nothing | .bool _ | .text _ | .number _ => true
  | .fragment _ content => content.isOnPage
  | .list items => areOnPage items
  | .element tag _ attributes content => !isOneOf (tag.map small) notOnPage && attributes.all (fun a => isAttributeOnPage a.1 a.2) && content.isOnPage
def areOnPage : List Tree → Bool
  | [] => true
  | t :: ts => t.isOnPage && areOnPage ts
end

end ReactDom.Page
