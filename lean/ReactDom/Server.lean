import ReactDom.Node

/-!
# React DOM's own functions on a server

`html` is what a person means. Here is what React does for it: one function for each function of `react-dom-server-legacy.browser.production.js` of version 19.3.1 that runs for a tree without
components, with the same way through it, and with its line beside it. What one of them reads and writes of React's state is an argument and a part of its result. Where React does something that isn't
written down here, such as for a tag that isn't described, or where it throws an error, the function gives nothing. So it does where the calls inside each other are more than `room`.

These functions stand between two theorems (spec 031 DEC-3). That they give `html` is an induction over the tree, without any JavaScript (`ReactDom/Right.lean`). That React's code does what they say is
checked for each function by a run of its own text (`Facts.Pieces`).
-/

namespace ReactDom.Server

open EcmaEngine

/-- The texts that React has written so far, in an Array that it only pushes to. -/
abbrev Chunks := List Units

def textOf (chunks : Chunks) : Units := chunks.flatten

/-- What React keeps from one call to the next: which names it has looked at already, and the beginnings and the ends of tags. -/
structure Caches where
  /-- `validatedAttributeNameCache` and `illegalAttributeNameCache`, line 139, in one list -/
  names : List (Units × Bool) := []
  /-- `validatedTagCache`, line 938 -/
  starts : List (Units × Units) := []
  /-- `endTagCache`, line 2000 -/
  ends : List (Units × Units) := []

/-! ## Texts -/

/-- `escapeTextForBrowser`, line 237, of a text or a Number. Of a Number or a Boolean it gives the text as it is. -/
def escapeTextForBrowser : Node → Option Units
  | .bool b => some (if b then "true" else "false")
  | .number x => some (numberText x)
  | .text s => some (escape s)
  | _ => none

/-- `pushTextInstance`, line 2951. The result says whether the last thing written is a text now. -/
def pushTextInstance (target : Chunks) (text : Units) (textEmbedded : Bool) : Chunks × Bool :=
  match text with
  | [] => (target, textEmbedded)
  | _ => ((if textEmbedded then target ++ [("<!-- -->" : Units)] else target) ++ [escape text], true)

/-! ## Attributes -/

/-- `isAttributeNameSafe`, line 141 -/
def isAttributeNameSafe (names : List (Units × Bool)) (name : Units) : Bool × List (Units × Bool) :=
  match names.lookup name with
  | some b => (b, names)
  | none => let b := isSafeName name; (b, (name, b) :: names)

/-- `sanitizeURL`, line 282 -/
def sanitizeURL (url : Units) : Units := safeUrl url

/-- `"" + value` -/
def stringOf : Node → Option Units
  | .undefined => some "undefined"
  | .null => some "null"
  | .bool b => some (if b then "true" else "false")
  | .number x => some (numberText x)
  | .text s => some s
  | _ => none

/-- `if (value)` -/
def isTruthy : Node → Bool
  | .undefined | .null => false
  | .bool b => b
  | .number x => !(x == .nan || x == .zero false || x == .zero true)
  | .text s => !s.isEmpty
  | _ => true

/-- `"function" !== typeof value && "symbol" !== typeof value` -/
def isNoCode : Node → Bool
  | .code => false
  | _ => true

def isBoolean : Node → Bool
  | .bool _ => true
  | _ => false

/-- `"" === value` -/
def isEmptyText : Node → Bool
  | .text [] => true
  | _ => false

/-- `null == value` -/
def isNullish : Node → Bool
  | .undefined | .null => true
  | _ => false

/-- `target.push(" ", name, '="', escapeTextForBrowser(value), '"')` -/
def pushWritten (target : Chunks) (name : Units) (value : Node) : Option Chunks :=
  (escapeTextForBrowser value).map fun s => target ++ [(" " : Units), name, ("=\"" : Units), s, ("\"" : Units)]

/-- `target.push(" ", name, '=""')` -/
def pushEmpty (target : Chunks) (name : Units) : Chunks := target ++ [(" " : Units), name, ("=\"\"" : Units)]

/-- `pushBooleanAttribute`, line 507 -/
def pushBooleanAttribute (target : Chunks) (name : Units) (value : Node) : Chunks :=
  if isTruthy value && isNoCode value then pushEmpty target name else target

/-- `pushStringAttribute`, line 513 -/
def pushStringAttribute (target : Chunks) (name : Units) (value : Node) : Option Chunks :=
  if isNoCode value && !isBoolean value then pushWritten target name value else some target

/-- A URL under this name, line 602 and 627: nothing for what isn't a text or a Number. -/
def pushUrl (target : Chunks) (name : Units) (value : Node) : Option Chunks :=
  if isNullish value || !isNoCode value || isBoolean value then some target else (stringOf value).bind fun s => pushWritten target name (.text (sanitizeURL s))

/-- `capture` and `download`, line 677 -/
def pushFlagOrText (target : Chunks) (name : Units) (value : Node) : Option Chunks :=
  match value with
  | .bool true => some (pushEmpty target name)
  | .bool false | .code => some target
  | _ => pushWritten target name value

/-- `cols` and its like, line 687. Nothing is said of a text, which React reads as a Number. -/
def pushPositive (target : Chunks) (name : Units) (value : Node) : Option Chunks :=
  match value with
  | .code => some target
  | .number x => if x == .nan || Binary64.lt x (.ofRat 1) then some target else pushWritten target name value
  | _ => none

/-- `rowSpan` and `start`, line 697 -/
def pushNumber (target : Chunks) (name : Units) (value : Node) : Option Chunks :=
  match value with
  | .code => some target
  | .number x => if x == .nan then some target else pushWritten target name value
  | _ => none

/-- All other names, line 731, when the name isn't one of a handler. -/
def pushOther (target : Chunks) (names : List (Units × Bool)) (name : Units) (value : Node) : Option (Chunks × List (Units × Bool)) :=
  let (safe, names) := isAttributeNameSafe names name
  if !safe then some (target, names)
  else match value with
    | .code => some (target, names)
    | .bool _ => if isOneOf ((name.map small).take 5) dataOrAria then (pushWritten target name value).map (·, names) else some (target, names)
    | _ => (pushWritten target name value).map (·, names)

/-- `pushAttribute`, line 581. Nothing is said of `style`, and of a text where React wants a Number. -/
def pushAttribute (target : Chunks) (names : List (Units × Bool)) (name : Units) (value : Node) : Option (Chunks × List (Units × Bool)) :=
  let same (target : Option Chunks) := target.map (·, names)
  match renamed.find? fun a => name == (a.1 : Units) with
  | some a => same (pushStringAttribute target a.2 value)
  | none =>
  if name == ("style" : Units) then none
  else if isOneOf name plainNames then same (pushStringAttribute target name value)
  else if isOneOf name sources && isEmptyText value then same (some target)
  else if isOneOf name urls then same (pushUrl target name value)
  else if isOneOf name unwritten then same (some target)
  else if isOneOf name smallFlags then same (some (pushBooleanAttribute target (name.map small) value))
  else if name == ("xlinkHref" : Units) then same (pushUrl target "xlink:href" value)
  else if isOneOf name withBooleans then if isNoCode value then same (pushWritten target name value) else same (some target)
  else if isOneOf name flags then same (some (pushBooleanAttribute target name value))
  else if isOneOf name flagsOrTexts then same (pushFlagOrText target name value)
  else if isOneOf name positives then same (pushPositive target name value)
  else if isOneOf name numbers then same (pushNumber target name value)
  else if isOfHandler name then same (some target)
  else pushOther target names (aliasOf name) value

/-! ## Tags -/

/-- `startChunkForTag`, line 939 -/
def startChunkForTag (starts : List (Units × Units)) (tag : Units) : Option (Units × List (Units × Units)) :=
  match starts.lookup tag with
  | some chunk => some (chunk, starts)
  | none => if isValidTag tag then let chunk := ("<" : Units) ++ tag; some (chunk, (tag, chunk) :: starts) else none

/-- `endChunkForTag`, line 2001 -/
def endChunkForTag (ends : List (Units × Units)) (tag : Units) : Units × List (Units × Units) :=
  match ends.lookup tag with
  | some chunk => (chunk, ends)
  | none => let chunk := ("</" : Units) ++ tag ++ (">" : Units); (chunk, (tag, chunk) :: ends)

/-- The loop over the properties in `pushStartGenericElement` and its like: `children` is kept, and the others are written. `href=""` stays on a link. -/
def pushProps (isLink : Bool) : List (Units × Node) → Chunks → List (Units × Bool) → Node → Option (Chunks × List (Units × Bool) × Node)
  | [], target, names, children => some (target, names, children)
  | (name, value) :: ps, target, names, children =>
    if isNullish value then pushProps isLink ps target names children
    else if name == ("children" : Units) then pushProps isLink ps target names value
    else if name == ("dangerouslySetInnerHTML" : Units) then none
    else if isLink && name == ("href" : Units) && isEmptyText value then (pushStringAttribute target "href" (.text [])).bind fun target => pushProps isLink ps target names children
    else (pushAttribute target names name value).bind fun (target, names) => pushProps isLink ps target names children

/-- `pushSelfClosing`, line 807: an element without an end has no content. -/
def pushClosedProps : List (Units × Node) → Chunks → List (Units × Bool) → Option (Chunks × List (Units × Bool))
  | [], target, names => some (target, names)
  | (name, value) :: ps, target, names =>
    if isNullish value then pushClosedProps ps target names
    else if name == ("children" : Units) || name == ("dangerouslySetInnerHTML" : Units) then none
    else (pushAttribute target names name value).bind fun (target, names) => pushClosedProps ps target names

/-- `"string" === typeof children && "\n" === children[0]`, line 1764 -/
def beginsLine : Node → Bool
  | .text (0x0A :: _) => true
  | _ => false

/-- `pushStartInstance`, line 949, with `pushStartGenericElement`, line 911, and `pushSelfClosing`, line 807: writes the beginning of an element, and gives back what is still to be rendered in it. -/
def pushStartInstance (target : Chunks) (c : Caches) (tag : Units) (props : List (Units × Node)) : Option (Node × Chunks × Caches) :=
  if !isPlainTag tag then none else
  (startChunkForTag c.starts tag).bind fun (start, starts) =>
  let target := target ++ [start]
  if isOneOf tag voidTags then
    (pushClosedProps props target c.names).map fun (target, names) => (.null, target ++ [("/>" : Units)], { c with starts, names })
  else
    (pushProps (tag == ("a" : Units)) props target c.names .null).map fun (target, names, children) =>
      let target := target ++ [(">" : Units)]
      let c := { c with starts, names }
      if isOneOf tag ["pre", "listing"] then
        -- line 1764: the parser takes the first line break away
        (children, (if beginsLine children then target ++ [("\n" : Units)] else target), c)
      else match children with
        | .text s => (.null, target ++ [escape s], c)
        | _ => (children, target, c)

/-! ## Elements -/

/-- What the functions that call each other read and write: the chunks of the segment that is being filled, whether the last of them is a text, and the caches. What they write into the task for the time
of a call is as it was after it, and nothing that is written depends on it: the path of keys, the format, the tree context and the stack of components. -/
structure State where
  chunks : Chunks
  lastPushedText : Bool
  caches : Caches

mutual
/-- `renderNodeDestructive`, line 5029, with `retryNode`, line 5039, which it calls and nobody else does here but `performWork` -/
def renderNodeDestructive : (room : Nat) → State → Node → Option State
  | 0, _, _ => none
  | room + 1, s, node => match node with
    | .undefined | .null | .bool _ => some s
    | .code => some s
    | .text text => let (chunks, last) := pushTextInstance s.chunks text s.lastPushedText; some { s with chunks, lastPushedText := last }
    | .number x => let (chunks, last) := pushTextInstance s.chunks (numberText x) s.lastPushedText; some { s with chunks, lastPushedText := last }
    | .array items => renderChildrenArray room s items
    | .element type _ props => renderElement room s type props
/-- `renderChildrenArray`, line 5303 -/
def renderChildrenArray : (room : Nat) → State → List Node → Option State
  | 0, _, _ => none
  | _ + 1, s, [] => some s
  | room + 1, s, item :: items => (renderNode room s item).bind fun s => renderChildrenArray room s items
/-- `renderNode`, line 5534: the same as `renderNodeDestructive`, when nothing is thrown there -/
def renderNode : (room : Nat) → State → Node → Option State
  | 0, _, _ => none
  | room + 1, s, node => renderNodeDestructive room s node
/-- `renderElement`, line 4350 -/
def renderElement : (room : Nat) → State → Kind → List (Units × Node) → Option State
  | 0, _, _, _ => none
  | room + 1, s, .fragment, props => renderNodeDestructive room s ((props.lookup ("children" : Units)).getD .undefined)
  | room + 1, s, .tag tag, props =>
    (pushStartInstance s.chunks s.caches tag props).bind fun (children, chunks, caches) =>
    (renderNode room { chunks, caches, lastPushedText := false } children).map fun s =>
      if isOneOf tag voidTags then { s with lastPushedText := false }
      else
        let (chunk, ends) := endChunkForTag s.caches.ends tag
        { chunks := s.chunks ++ [chunk], lastPushedText := false, caches := { s.caches with ends } }
end

/-! ## The whole -/

/-- `renderToString`, line 6970, with all that it calls: `performWork` renders the node into one segment, and `flushCompletedQueues` joins its chunks. All other lists that it would write first, such as
preloads, are empty for such a tree. -/
def renderToString (room : Nat) (caches : Caches) (children : Node) : Option (Units × Caches) :=
  (renderNodeDestructive room { chunks := [], lastPushedText := false, caches } children).map fun s => (textOf s.chunks, s.caches)

end ReactDom.Server
