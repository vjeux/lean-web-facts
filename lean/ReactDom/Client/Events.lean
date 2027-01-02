import ReactDom.Client.Root

/-!
# Events (#45)

React has its listeners at the container and not at the elements: for each kind of event one on the way down to the node, and one on the way up. Such a listener looks for the handlers itself, in the fibers
from that of the node up to the root, and calls them one after the other.

What is said here is a click, as far as the browser does nothing else with it. Of other events, of `stopPropagation` and of listeners that a page adds itself nothing is said yet.
-/

namespace ReactDom.Client

section
variable {W : Type}

/-! ## Which handlers there are -/

/-- `getClosestInstanceFromNode`, line 1025, and `getNearestMountedFiber`, line 39: the fiber of a node, when it's still in the root. -/
def instanceOfNode (node : Nat) : React W (Option Nat) := do
  let some f := (← get).fiberOfNode.lookup node | return none
  return if ← getRootForUpdatedFiber.up (← get).nextFiber f then some f else none

/-- The tag of an element that React has made, and the properties that it has left there -/
def elementOf (node : Nat) : React W (Units × Val) := do
  let some f := (← get).fiberOfNode.lookup node | return ([], .null)
  let .text tag := (← read f).type | return ([], .null)
  return (tag, ((← get).propsOfNode.lookup node).getD .null)

/-- The nodes of the elements around a fiber, from the inside to the outside, with its own in front: `return` leads to them. -/
def elementsFrom : (room : Nat) → Option Nat → React W (List Nat)
  | _, none => return []
  | 0, _ => stops
  | room + 1, some f => do
    let w ← read f
    return (if w.tag = 5 then w.stateNode.toList else []) ++ (← elementsFrom room w.return_)

/-- A button or a field that is disabled -/
def isDisabled (type props : Val) : Bool :=
  (match type with | .text tag => isOneOf tag ["button", "input", "select", "textarea"] | _ => false) && Server.isTruthy (props.get "disabled").toNode

/-- `getListener`, line 1686: the handler that an element has now. A field or a button that is disabled has none for the mouse. Of a handler that is no function nothing is said (#45). -/
def getListener (node : Nat) (name : Units) : React W Val := do
  let (tag, props) ← elementOf node
  let isOfMouse := isOneOf name ["onClick", "onClickCapture", "onDoubleClick", "onDoubleClickCapture", "onMouseDown", "onMouseDownCapture", "onMouseMove", "onMouseMoveCapture", "onMouseUp", "onMouseUpCapture",
    "onMouseEnter"]
  if isOfMouse && isDisabled (.text tag) props then return .null
  let listener := props.get name
  if !listener.isNothing && !listener.isFunction then stops else return listener

/-- Line 14018: the handlers with this name from a fiber up to the root, each with the node that has it. -/
def listenersFrom (name : Units) (f : Option Nat) : React W (List (Nat × Val)) := do
  let mut listeners := []
  for node in ← elementsFrom (← get).nextFiber f do
    let listener ← getListener node name
    if !listener.isNothing then listeners := listeners ++ [(node, listener)]
  return listeners

/-! ## They are called -/

/-- `processDispatchQueue`, line 13748. What a handler throws doesn't keep the next one from running. -/
def processDispatchQueue (P : Page W) (event : Nat) : List (Nat × Val) → React W Unit
  | [] => return
  | (node, listener) :: rest => do
    setField event "currentTarget" (.node node)
    tryCatch (do let _ ← P.callVal listener [.obj event .event]) (reportGlobalError P)
    setField event "currentTarget" .null
    processDispatchQueue P event rest

/-- `dispatchEventForPluginEventSystem`, line 13884: what one of React's listeners at the container does. On the way down the outermost handler comes first. -/
def dispatchEventForPluginEventSystem (P : Page W) (name : Units) (isCapture : Bool) (node : Nat) : React W Unit := do
  let listeners ← listenersFrom (if isCapture then name ++ ("Capture" : Units) else name) (← instanceOfNode node)
  if listeners.isEmpty then return
  let .obj event _ ← newObject .event [("type", .text "click"), ("target", .node node), ("currentTarget", .null)] | stops
  processDispatchQueue P event (if isCapture then listeners.reverse else listeners)

/-- Whether an element has an attribute on the page, for one that React gives no other name. HTML knows no capital letters in it. -/
def hasAttribute (tag : Units) (props : Val) (name : String) : React W Bool := do
  let .obj _ (.object ps) := props | return false
  let some values := attributesOf (nodesOf (ps.filter (·.1.map small == (name : Units)))) | stops
  return !(Page.attributesOf tag values).isEmpty

/-- `dispatchDiscreteEvent`, line 17873, on the way down and on the way up. `window.event` is there as long as one of the two runs. When a person has clicked, all microtasks run after each of them, and so what
a handler has asked for is on the page before the next listener. When a script has called `node.click()`, they wait until the script is through, and a second such call for the same node does nothing in the
meantime (HTML, "click in progress flag"). Nothing is said of a click in a `label` or a `summary`, where the browser does more, nor in a `fieldset`, which can be disabled. For the browser these tags are the same
with capital letters, and its attributes, too.

Nobody hears of a click at a button that is disabled: a person hits nothing there, nor at what is in it (so Chrome 159 and Firefox 162 do it), and `click()` does nothing for the button itself. For
that the attribute counts, and for React the property (`isDisabled`). -/
def click (P : Page W) (node : Nat) (byPerson : Bool) : React W Unit := do
  for n in ← elementsFrom (← get).nextFiber (← instanceOfNode node) do
    let (tag, props) ← elementOf n
    if isOneOf (tag.map small) ["label", "summary", "fieldset"] then stops
    if tag.map small == ("button" : Units) then
      if ← hasAttribute tag props "disabled" then if byPerson || n = node then return
      -- (then the browser opens or closes something)
      if ← hasAttribute tag props "popovertarget" then stops
      if ← hasAttribute tag props "commandfor" then stops
  let { eventPriority, clicking, .. } ← get
  if !byPerson && clicking.contains node then return
  let back : React W Unit := modify ({ · with eventPriority, clicking })
  let listeners : React W Unit := do
    for isCapture in [true, false] do
      withPriority 2 (dispatchEventForPluginEventSystem P "onClick" isCapture node)
      if byPerson then runMicrotasks P
  modify ({ · with eventPriority := some 2, clicking := if byPerson then clicking else node :: clicking })
  tryCatch listeners fun thrown => do back; throw thrown
  back

/-! ## What isn't described yet -/

/-- Another event of the DOM. `related` is the node that the pointer or the focus comes from or goes to. -/
def fire (_P : Page W) (_node : Nat) (_type : Units) (_isBubbling : Bool) (_related : Option Nat) : React W Unit := stops
/-- Somebody types a text into a field, or chooses it. -/
def typeText (_P : Page W) (_node : Nat) (_text : Units) : React W Unit := stops
/-- `event.stopPropagation()`, line 1823, and `event.preventDefault()`, line 1814 -/
def stopPropagation (_event : Nat) : React W Unit := stops
def preventDefault (_event : Nat) : React W Unit := stops
/-- A listener that a page adds to a node itself -/
def addEventListener (_node : Nat) (_type : Units) (_listener : Val) : React W Unit := stops
def removeEventListener (_node : Nat) (_type : Units) (_listener : Val) : React W Unit := stops

end

end ReactDom.Client
