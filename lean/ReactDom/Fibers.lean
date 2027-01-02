import ReactDom.Client.Effects
import ReactDom.Client.Errors
import ReactDom.Client.Hydration
import ReactDom.Client.Memo
import ReactDom.Client.Refs
import ReactDom.Client.Suspense
import ReactDom.Client.Transitions

/-!
# React DOM's own functions for fibers in a browser

React changes its fibers in place, and keeps two for each part of a page: the one that is shown, and its `alternate`, which the next render writes to. So these functions work on a store of fibers
(`Client/React.lean`). Each stands beside its line in `react-dom-client.production.js` of version 19.3.1, with the same way through it. Where a loop has more rounds than `room`, they give nothing.

Here is what all fibers have in common: which of them stay, which are skipped, and the two passes of a render. What a component does by itself is in the files of `Client/`, one for each kind of thing.

For trees without components these ask for the same as `Page.Root.render`. That is compared by `lake exe react-dom-check fibers`, and not proved yet.
-/

namespace ReactDom.Client

open ReactDom.Page (Op)

section
variable {W : Type}

/-! ## `createChildReconciler`, line 3582 -/

/-- `deleteChild`, line 3583 -/
def deleteChild (tracks : Bool) (returnFiber child : Nat) : React W Unit := do
  if tracks then write returnFiber fun r => match r.deletions with
    | none => { r with deletions := some [child], flags := r.flags ||| 16 }
    | some ds => { r with deletions := some (ds ++ [child]) }

/-- `deleteRemainingChildren`, line 3591 -/
def deleteRemainingChildren (tracks : Bool) (returnFiber : Nat) : (room : Nat) → Option Nat → React W Unit
  | _, none => return
  | 0, _ => stops
  | room + 1, some f => do
    if !tracks then return
    deleteChild tracks returnFiber f
    deleteRemainingChildren tracks returnFiber room (← read f).sibling

/-- `mapRemainingChildren`, line 3598: a `Map` by key, or by index where there is none. -/
def remaining : (room : Nat) → Option Nat → List ((Nat ⊕ Units) × Nat) → React W (List ((Nat ⊕ Units) × Nat))
  | _, none, map => return map
  | 0, _, _ => stops
  | room + 1, some f, map => do
    let c ← read f
    let name := match c.key with | some k => .inr k | none => .inl c.index
    remaining room c.sibling (if map.any (·.1 == name) then map.map fun e => if e.1 == name then (name, f) else e else map ++ [(name, f)])

/-- `useFiber`, line 3606 -/
def useFiber (f : Nat) (pendingProps : Val) : React W Nat := do
  let f ← createWorkInProgress f pendingProps
  write f ({ · with index := 0, sibling := none })
  return f

/-- `placeChild`, line 3612 -/
def placeChild (tracks : Bool) (new last index : Nat) : React W Nat := do
  write new ({ · with index })
  if !tracks then write new (fun f => { f with flags := f.flags ||| 1048576 }); return last
  match (← read new).alternate with
  | some c => do
    let old := (← read c).index
    if old < last then write new (fun f => { f with flags := f.flags ||| 2 }); return last
    return old
  | none => write new (fun f => { f with flags := f.flags ||| 134217730 }); return last

/-- `placeSingleChild`, line 3627 -/
def placeSingleChild (tracks : Bool) (new : Nat) : React W Nat := do
  if tracks && (← read new).alternate.isNone then write new fun f => { f with flags := f.flags ||| 134217730 }
  return new

def fragment : Val := .symbol "react.fragment"

/-- What a child is made into: the tag of its fiber, and what the fiber gets. -/
structure Form where
  tag : Nat
  gets : Val
  key : Option Units := none
  type : Val := .null
  /-- `coerceRef`, line 3565, for an element. What is none leaves a fiber the ref that it has: so a list in the place of a fragment keeps the one of that. -/
  ref : Option Val := none

/-- The form of a child: nothing for what shows nothing, and no answer for what isn't described. -/
def formOf : Val → Option (Option Form)
  | .text s => some (if s.isEmpty then none else some { tag := 6, gets := .text s })
  | .number x => some (some { tag := 6, gets := .text (numberText x) })
  | v@(.obj _ (.list _)) => some (some { tag := 7, gets := v })
  | .obj _ (.element type key props) => (tagOf type).map fun tag =>
    let ref := some (if (props.get "ref").isNothing then .null else props.get "ref")
    some (if tag = 7 then { tag, gets := props.get children, key, ref } else { tag, gets := props, key, type, ref })
  | .undefined | .null | .bool _ | .symbol _ | .obj _ .function | .obj _ (.boundary ..) => some none
  | .node _ | .obj .. => none

/-- A new fiber with its parent, as in `createChild`, line 3716. -/
def newFiber (returnFiber : Nat) (form : Form) : React W Nat := do
  let f ← createFiber form.tag form.gets form.key form.type
  write f ({ · with return_ := some returnFiber, ref := form.ref.getD .null })
  return f

def reuseFiber (returnFiber f : Nat) (form : Form) : React W Nat := do
  let f ← useFiber f form.gets
  write f fun w => { w with return_ := some returnFiber, ref := form.ref.getD w.ref }
  return f

/-- Whether a fiber stays for something of this form. For an element only its type counts, line 3659, since a fiber for `memo` or for something lazy gets another tag when it's rendered. -/
def FiberNode.isFor (w : FiberNode) (form : Form) : Bool := objectIs w.elementType form.type && (w.tag == form.tag || !form.type.isNothing)

/-- `updateTextNode`, line 3633, `updateElement`, line 3644, and `updateFragment`, line 3700: the fiber of before when it has the same tag and type. -/
def updateSame (returnFiber : Nat) (current : Option Nat) (form : Form) : React W Nat := do
  match current with
  | some c => if (← read c).isFor form then reuseFiber returnFiber c form else newFiber returnFiber form
  | none => newFiber returnFiber form

/-- `createChild`, line 3716 -/
def createChild (returnFiber : Nat) (child : Val) : React W (Option Nat) := do
  match ← (formOf child : Option _) with
  | none => return none
  | some form => return some (← newFiber returnFiber form)

/-- `updateSlot`, line 3786: no fiber when the key is another one, or when nothing is shown. -/
def updateSlot (returnFiber : Nat) (old : Option Nat) (child : Val) : React W (Option Nat) := do
  let key ← match old with | some o => do pure (← read o).key | none => pure none
  match ← (formOf child : Option _) with
  | none => return none
  | some form => if form.key = key then return some (← updateSame returnFiber old form) else return none

/-- `updateFromMap`, line 3834 -/
def updateFromMap (map : List ((Nat ⊕ Units) × Nat)) (returnFiber index : Nat) (child : Val) : React W (Option Nat) := do
  match ← (formOf child : Option _) with
  | none => return none
  | some form => return some (← updateSame returnFiber (map.lookup (match form.key with | some k => .inr k | none => .inl index)) form)

/-- `null === previousNewFiber ? resultingFirstChild = newFiber : previousNewFiber.sibling = newFiber` -/
def chain (previous first : Option Nat) (new : Nat) : React W (Option Nat) := do
  match previous with
  | none => return some new
  | some p => write p ({ · with sibling := some new }); return first

/-- The second loop of `reconcileChildrenArray`, line 3951: there are no fibers of before any more. -/
def createRemaining (tracks : Bool) (returnFiber : Nat) : List Val → (index last : Nat) → (previous first : Option Nat) → React W (Option Nat)
  | [], _, _, _, first => return first
  | child :: rest, index, last, previous, first => do
    match ← createChild returnFiber child with
    | none => createRemaining tracks returnFiber rest (index + 1) last previous first
    | some new => do
      let last ← placeChild tracks new last index
      createRemaining tracks returnFiber rest (index + 1) last (some new) (← chain previous first new)

/-- The third loop, line 3967 -/
def updateRemaining (tracks : Bool) (returnFiber : Nat) : List Val → List ((Nat ⊕ Units) × Nat) → (index last : Nat) → (previous first : Option Nat) → React W (Option Nat)
  | [], map, _, _, _, first => do
    if tracks then for (_, f) in map do deleteChild tracks returnFiber f
    return first
  | child :: rest, map, index, last, previous, first => do
    match ← updateFromMap map returnFiber index child with
    | none => updateRemaining tracks returnFiber rest map (index + 1) last previous first
    | some new => do
      let map ← match tracks, (← read new).alternate with
        | true, some c => do
          let name := match (← read c).key with | some k => .inr k | none => .inl index
          pure (map.filter (·.1 != name))
        | _, _ => pure map
      let last ← placeChild tracks new last index
      updateRemaining tracks returnFiber rest map (index + 1) last (some new) (← chain previous first new)

/-- `reconcileChildrenArray`, line 3905 -/
def reconcileChildrenArray (tracks : Bool) (returnFiber : Nat) : List Val → (index last : Nat) → (old previous first : Option Nat) → React W (Option Nat)
  | [], _, _, old, _, first => do
    deleteRemainingChildren tracks returnFiber (← get).nextFiber old
    return first
  | children, index, last, none, previous, first => createRemaining tracks returnFiber children index last previous first
  | child :: rest, index, last, some o, previous, first => do
    let c ← read o
    let (old, next) := if c.index > index then (none, some o) else (some o, c.sibling)
    match ← updateSlot returnFiber old child with
    | none => updateRemaining tracks returnFiber (child :: rest) (← remaining (← get).nextFiber (some o) []) index last previous first
    | some new => do
      if let some o := old then if tracks && (← read new).alternate.isNone then deleteChild tracks returnFiber o
      let last ← placeChild tracks new last index
      reconcileChildrenArray tracks returnFiber rest (index + 1) last next (some new) (← chain previous first new)

/-- The loop for one element, line 4093: the fibers of before with another key go. -/
def reconcileSingle (tracks : Bool) (returnFiber : Nat) (form : Form) : (room : Nat) → Option Nat → React W Nat
  | _, none => newFiber returnFiber form
  | 0, _ => stops
  | room + 1, some c => do
    let old ← read c
    if old.key = form.key then
      if old.isFor form then
        deleteRemainingChildren tracks returnFiber room old.sibling
        reuseFiber returnFiber c form
      else
        deleteRemainingChildren tracks returnFiber (room + 1) (some c)
        newFiber returnFiber form
    else
      deleteChild tracks returnFiber c
      reconcileSingle tracks returnFiber form room old.sibling

/-- A child that stands for something else, as long as it does: a context for its value, and a promise or something lazy for what it's there for. At the top of what is in a fiber, line 4083, a
fragment without a key and a ref is only what is in it. -/
def unwrap (P : Page W) (returnFiber : Nat) (isTop : Bool) : (room : Nat) → (child : Val) → React W Val
  | 0, _ => stops
  | room + 1, child => do
    let child := match isTop, child with
      | true, .obj _ (.element type none props) => if objectIs type fragment && props.get "ref" matches .undefined then props.get children else child
      | _, _ => child
    match child with
    | .obj _ .context => unwrap P returnFiber isTop room (← readContextDuringReconciliation returnFiber child)
    | .obj _ .promise | .obj _ (.lazy _) => unwrap P returnFiber isTop room (← unwrapChild P child)
    | _ => return child

/-- `reconcileChildFibersImpl`, line 4078 -/
def reconcileChildFibers (P : Page W) (tracks : Bool) (returnFiber : Nat) (current : Option Nat) (child : Val) : React W (Option Nat) := do
  let room := (← get).nextFiber
  -- each thing that stands for another one is a new one, or this would go on without an end
  let things := (← get).nextObject + 1
  match ← unwrap P returnFiber true things child with
  | .obj _ (.list items) => reconcileChildrenArray tracks returnFiber (← items.mapM (unwrap P returnFiber false things)) 0 0 current none none
  | child => match ← (formOf child : Option _) with
    | none => deleteRemainingChildren tracks returnFiber room current; return none
    | some form => do
      let isText ← match current with | some c => do pure (decide ((← read c).tag = 6)) | none => pure false
      match form.tag, isText, current with
      | 6, true, some c =>
        deleteRemainingChildren tracks returnFiber room (← read c).sibling
        return some (← placeSingleChild tracks (← reuseFiber returnFiber c form))
      | 6, _, _ =>
        deleteRemainingChildren tracks returnFiber room current
        return some (← placeSingleChild tracks (← newFiber returnFiber form))
      | _, _, _ => return some (← placeSingleChild tracks (← reconcileSingle tracks returnFiber form room current))

/-! ## The first pass -/

/-- `shouldSetTextContent`, line 15482: whether a text or a Number is all that an element has. -/
def shouldSetTextContent (props : Val) : Bool := match props.get children with | .text _ | .number _ => true | _ => false

/-- `reconcileChildren`, line 6414 -/
def reconcileChildren (P : Page W) (current : Option Nat) (f : Nat) (next : Val) : React W Unit := do
  let child ← match current with
    | none => reconcileChildFibers P false f none next
    | some c => do reconcileChildFibers P true f (← read c).child next
  write f ({ · with child })

/-- `bailoutOnAlreadyFinishedWork`, line 7622: what is in a fiber stays as it is. When something below has an update, its children get their other fibers, with all that they had. -/
def bailoutOnAlreadyFinishedWork (current : Option Nat) (f : Nat) : React W (Option Nat) := do
  let lanes := (← get).entangledRenderLanes
  if let some c := current then
    let dependencies := (← read c).dependencies
    write f ({ · with dependencies })
    if !overlaps (← read f).childLanes lanes then propagateParentContextChanges c f
  if !overlaps (← read f).childLanes lanes then return none
  clone (← get).nextFiber (← read f).child none
  return (← read f).child
where
  clone : (room : Nat) → (child previous : Option Nat) → React W Unit
    | _, none, previous => do if let some p := previous then write p ({ · with sibling := none })
    | 0, _, _ => stops
    | room + 1, some c, previous => do
      let w ← read c
      let new ← createWorkInProgress c w.pendingProps
      write new ({ · with return_ := some f })
      match previous with
      | some p => write p ({ · with sibling := some new })
      | none => write f ({ · with child := some new })
      clone room w.sibling (some new)

/-- `processUpdateQueue`, line 4374, for the root: what `root.render` was called with last. (An update in another lane waits, and that isn't said here, #46.) -/
def processUpdateQueue (current f : Nat) : React W Unit := do
  let pending := (← readQueue 0).pending
  writeQueue 0 ({ · with pending := [] })
  for g in [current, f] do write g fun w => { w with baseUpdates := w.baseUpdates ++ pending }
  let updates := (← read f).baseUpdates
  let lanes := (← get).entangledRenderLanes
  if updates.all fun u => isWithin u.lane lanes then write f fun w => { w with state := (updates.getLast?.map (·.action)).getD w.state, baseUpdates := [] } else stops

/-- `beginWork` for the root, line 7880. The very element of before changes nothing. -/
def updateHostRoot (current : Option Nat) (f : Nat) : React W Next := do
  let some c := current | throwReactError 387
  let before := (← read f).state
  processUpdateQueue c f
  let next := (← read f).state
  return if isEqual next before then .bailout else .children next

/-- `beginWork` for an element, line 8031. Where a text was all that it had, and is no more, that goes in the commit (32 in the flags). -/
def updateHostComponent (current : Option Nat) (f : Nat) : React W Next := do
  let w ← read f
  let isText := shouldSetTextContent w.pendingProps
  let wasText ← match current with | some c => do pure (shouldSetTextContent (← read c).memoizedProps) | none => pure false
  if wasText && !isText then addFlags f 32
  markRef current f
  return .children (if isText then .null else w.pendingProps.get children)

/-- `attemptEarlyBailoutIfNoScheduledUpdate`, line 7658 -/
def skip (current f : Nat) : React W Next := do
  match (← read f).tag with
  | 10 => pushProviderOf f; return .bailout
  | 13 | 22 | 31 => skipSuspense current f
  | _ => return .bailout

/-- What is in a fiber now, line 7793, by its tag. -/
def updateFiber (P : Page W) (current : Option Nat) (f : Nat) : React W Next := do
  let w ← read f
  match w.tag with
  | 0 => updateFunctionComponent P current f w.type w.pendingProps
  | 1 => updateClassComponent P current f
  | 3 => updateHostRoot current f
  | 5 => updateHostComponent current f
  | 6 => return .fiber none
  | 7 => markRef current f; return .children w.pendingProps
  | 8 | 12 => return .children (w.pendingProps.get children)
  | 9 => updateContextConsumer P current f
  | 10 => updateContextProvider current f
  | 11 => updateForwardRef P current f
  | 13 => updateSuspenseComponent current f
  | 14 => updateMemoComponent P current f
  | 15 => updateSimpleMemoComponent P current f
  | 16 => mountLazyComponent P current f
  | 22 => updateOffscreenComponent current f
  | 31 => updateActivityComponent current f
  | _ => stops

/-- `beginWork`, line 7768: the first fiber of what is in a fiber. One with the very properties of before, without an update and without a context that has changed, is skipped. -/
def beginWork (P : Page W) (current : Option Nat) (f : Nat) : React W (Option Nat) := do
  let w ← read f
  let (received, skips) ← match current with
    | none => pure (false, false)
    | some c => do
      let old ← read c
      if !isEqual old.memoizedProps w.pendingProps then pure (true, false)
      else if !(← checkScheduledUpdateOrContext c) && !overlaps w.flags 128 then pure (false, true)
      else pure (overlaps old.flags 131072, false)
  modify ({ · with didReceiveUpdate := received })
  let next ← match skips, current with
    | true, some c => skip c f
    | _, _ => do write f ({ · with lanes := 0 }); updateFiber P current f
  match next with
  | .children v => reconcileChildren P current f v; return (← read f).child
  | .anew v => do
    if let some c := current then deleteRemainingChildren true f (← get).nextFiber (← read c).child
    let child ← reconcileChildFibers P true f none v
    write f ({ · with child })
    return child
  | .bailout => bailoutOnAlreadyFinishedWork current f
  | .fiber next => return next

/-- The nodes of the page in a fiber that are children of the element around it, line 8528. -/
def hostNodes : (room : Nat) → Option Nat → React W (List Nat)
  | _, none => return []
  | 0, _ => stops
  | room + 1, some f => do
    let w ← read f
    let here ← if w.tag = 5 ∨ w.tag = 6 then (do return [← (w.stateNode : Option Nat)]) else hostNodes room w.child
    return here ++ (← hostNodes room w.sibling)

/-- `bubbleProperties`, line 8335: a fiber knows what is to be done in it, and in which lanes updates wait there. What a fiber that was skipped has in it was done long ago. -/
def bubbleProperties (f : Nat) : React W Unit := do
  let w ← read f
  let didBailout ← match w.alternate with | some a => do pure ((← read a).child == w.child) | none => pure false
  let (flags, lanes) ← sum (if didBailout then 1206910976 else 4294967295) (← get).nextFiber w.child (0, 0)
  write f fun w => { w with subtreeFlags := w.subtreeFlags ||| flags, childLanes := lanes }
where
  sum (mask : Nat) : (room : Nat) → Option Nat → Nat × Lanes → React W (Nat × Lanes)
    | _, none, all => return all
    | 0, _, _ => stops
    | room + 1, some c, (flags, lanes) => do
      write c ({ · with return_ := some f })
      let w ← read c
      sum mask room w.sibling (flags ||| (w.subtreeFlags ||| w.flags) &&& mask, lanes ||| w.lanes ||| w.childLanes)

/-- A new node of the page for a fiber. The node knows the fiber, and its properties, where React finds the handlers (line 8526). -/
def newNode (f : Nat) (props : Val) : React W Nat := do
  let node := (← get).nextNode
  modify fun s => { s with nextNode := node + 1, fiberOfNode := (node, f) :: s.fiberOfNode, propsOfNode := (node, props) :: s.propsOfNode }
  write f ({ · with stateNode := some node })
  return node

def setNames (r : Option (List Op × Names)) : React W Unit := do
  let (ops, names) ← (r : Option _)
  modify fun s => { s with names }
  ask ops

/-- `markUpdate`, line 8254, for an element or a text that stayed, when it has got something else -/
def markUpdate (current f : Nat) : React W Unit := do if !isEqual (← read current).memoizedProps (← read f).pendingProps then addFlags f 4

/-- Whether it's described what React does with an element: one with a plain tag, without a content when it can't have one, and with properties that are attributes or handlers, or nothing. These are the lists
of `Tree.isDescribed` and `Tree.isOnPage`, without `ref`, which is in `Client/Refs.lean`, and with `multiple` and `muted`, which are properties of the node. (#43) A button with `autoFocus` isn't. -/
def isDescribed (tag : Units) (props : List (Units × Val)) : Bool :=
  isPlainTag tag && !isOneOf (tag.map small) Page.notOnPage && (!isOneOf tag voidTags || ((props.lookup children).getD .null).isNothing) && props.all fun (name, v) =>
    !isOneOf name ["hasOwnProperty", "__proto__"] && !Page.isFocused tag name (.bool (Server.isTruthy v.toNode)) &&
      (v.isNothing || !isOneOf name ["style", "dangerouslySetInnerHTML", "multiple", "muted"] && (name != ("is" : Units) || v.toNode matches .code))

/-- `completeWork`, line 8359: a new element gets its children first, and then its properties. A fiber comes back when it has to begin once more, as the one around something that waits. -/
def completeWork (current : Option Nat) (f : Nat) : React W (Option Nat) := do
  let w ← read f
  let stayed := if w.stateNode.isSome then current else none
  match w.tag, w.type, w.pendingProps with
  | 3, _, _ => match current with
    | some c => if (← read c).child.isNone then addFlags f 1024
    | none => stops
  | 5, .text tag, .obj _ (.object ps) =>
    if !isDescribed tag ps then stops -- (#43)
    match stayed with
    | some c => markUpdate c f
    | none => do
      let node ← newNode f w.pendingProps
      ask [.createElement node tag]
      ask ((← hostNodes (← get).nextFiber w.child).map (.append node))
      setNames (setInitialProperties (← get).names node tag (nodesOf ps))
  | 6, _, .text s => match stayed with
    | some c => markUpdate c f
    | none => do
      let node ← newNode f .null
      ask [.createText node s]
  | 10, _, _ => popProvider f
  | 13, _, _ | 22, _, _ | 31, _, _ => return ← completeSuspense current f
  | 0, _, _ | 1, _, _ | 7, _, _ | 8, _, _ | 9, _, _ | 11, _, _ | 12, _, _ | 14, _, _ | 15, _, _ | 16, _, _ => pure ()
  | _, _, _ => stops
  bubbleProperties f
  return none

/-- `completeUnitOfWork`, line 12815: up to the next fiber that isn't done. Behind the root everything is there. What is above something that was thrown is done in another way (32768 in the flags). -/
def completeUnitOfWork : (room : Nat) → Nat → React W (Option Nat)
  | 0, _ => stops
  | room + 1, f => do
    modify ({ · with workInProgress := some f })
    if overlaps (← read f).flags 32768 then return ← unwindUnitOfWork f
    if let some next ← completeWork (← read f).alternate f then return some next
    let w ← read f
    match w.sibling, w.return_ with
    | some next, _ => return some next
    | none, some up => completeUnitOfWork room up
    | none, none => do modify fun s => { s with exitStatus := if s.exitStatus = 0 then 5 else s.exitStatus }; return none

/-- `performUnitOfWork`, line 12706 -/
def performUnitOfWork (P : Page W) (room f : Nat) : React W (Option Nat) := do
  let next ← beginWork P (← read f).alternate f
  write f fun w => { w with memoizedProps := w.pendingProps }
  if next.isSome then return next else completeUnitOfWork room f

/-- `workLoopSync`, line 12583, and what `renderRootSync`, line 12522, does with something that is thrown -/
def workLoop (P : Page W) : (room : Nat) → Option Nat → React W Unit
  | _, none => modify ({ · with workInProgress := none })
  | 0, _ => stops
  | room + 1, some f => do
    modify ({ · with workInProgress := some f })
    workLoop P room (← tryCatch (performUnitOfWork P room f) fun thrown => do handleThrow P (← (← get).workInProgress) thrown)

/-! ## The second pass -/

def isHostParent (w : FiberNode) : Bool := w.tag == 5 || w.tag == 3

/-- The closest element around a fiber, or the root, line 10913. -/
def hostParent : (room : Nat) → Option Nat → React W Nat
  | _, none | 0, _ => stops
  | room + 1, some f => do let w ← read f; if isHostParent w then return f else hostParent room w.return_

/-- `getHostSibling`, line 9236: up to the next fiber behind, and down in it to the first node that is at its place already. On the way each fiber gets the one that it is in, since a render that has been
given up can have left another one there. -/
def getHostSibling : (room : Nat) → Nat → React W (Option Nat)
  | 0, _ => stops
  | room + 1, f => do
    let w ← read f
    match w.sibling with
    | none => match w.return_ with
      | none => return none
      | some up => if isHostParent (← read up) then return none else getHostSibling room up
    | some next => do write next ({ · with return_ := w.return_ }); down room next
where
  down : (room : Nat) → Nat → React W (Option Nat)
    | 0, _ => stops
    | room + 1, f => do
      let w ← read f
      if w.tag = 5 ∨ w.tag = 6 then if w.flags &&& 2 = 0 then return w.stateNode else getHostSibling room f
      else if w.flags &&& 2 ≠ 0 then getHostSibling room f
      else match w.child with
        | none => getHostSibling room f
        | some c => do write c ({ · with return_ := some f }); down room c

/-- The number of the node that children of a fiber come into. -/
def nodeOf (f : Nat) : React W Nat := do
  let w ← read f
  if w.tag = 3 then return 0 else (w.stateNode : Option Nat)

/-- `insertOrAppendPlacementNode`, line 9314 -/
def insertOrAppend (before : Option Nat) (parent f : Nat) : React W Unit := do
  let w ← read f
  let nodes ← if w.tag = 5 ∨ w.tag = 6 then (do return [← (w.stateNode : Option Nat)]) else hostNodes (← get).nextFiber w.child
  ask (nodes.map (Page.putOp parent before))

/-- `commitReconciliationEffects`, line 10909 -/
def commitReconciliationEffects (f : Nat) : React W Unit := do
  let w ← read f
  if w.flags &&& 2 ≠ 0 then
    let room := (← get).nextFiber
    let parent ← hostParent room w.return_
    let node ← nodeOf parent
    if (← read parent).tag = 5 ∧ (← read parent).flags &&& 32 ≠ 0 then
      ask [.content node []]
      write parent fun p => { p with flags := p.flags &&& (4294967295 - 32) }
    insertOrAppend (← getHostSibling (2 * room * room + 2) f) node f
    write f fun w => { w with flags := w.flags &&& (4294967295 - 2) }

/-- `commitDeletionEffectsOnFiber`, line 10201, for all that is in a fiber that goes, from the top down. Only its topmost nodes are taken away: for what is in them there is no `parent` any more. -/
def commitDeletion (P : Page W) (ancestor : Nat) : (room : Nat) → (parent : Option Nat) → Nat → React W Unit
  | 0, _, _ => stops
  | room + 1, parent, f => do
    let w ← read f
    match w.tag with
    | 0 | 11 | 14 | 15 =>
      commitHookEffectListUnmount P 2 f (some ancestor)
      commitHookEffectListUnmount P 4 f (some ancestor)
      below room parent w.child
    | 5 | 6 =>
      if w.tag = 5 then safelyDetachRef P f (some ancestor)
      below room none w.child
      if let some parent := parent then ask [.remove parent (← (w.stateNode : Option Nat))]
    | 1 | 7 => safelyDetachRef P f (some ancestor); below room parent w.child
    | 4 => stops
    | 22 => commitOffscreenDeletion f (below room parent w.child)
    | _ => below room parent w.child
where
  below : (room : Nat) → (parent child : Option Nat) → React W Unit
    | _, _, none => return
    | 0, _, _ => stops
    | room + 1, parent, some f => do commitDeletion P ancestor room parent f; below room parent (← read f).sibling

/-- Goes through a fiber and all that is in it, as each pass of a commit does (`recursivelyTraverseMutationEffects`, line 10454, and its like). `on` says what happens at a fiber. It gets `below`,
which goes through the fibers in it, one after the other. -/
def through (on : Nat → (below : React W Unit) → React W Unit) : (room : Nat) → Nat → React W Unit
  | 0, _ => stops
  | room + 1, f => do on f (siblings room (← read f).child)
where
  siblings : (room : Nat) → Option Nat → React W Unit
    | _, none => return
    | 0, _ => stops
    | room + 1, some f => do through on room f; siblings room (← read f).sibling

/-- `commitMutationEffectsOnFiber`, line 10497 -/
def commitMutationEffectsOnFiber (P : Page W) (f : Nat) (below : React W Unit) : React W Unit := do
    let w ← read f
    let below := traverse w
    match w.tag with
    | 0 | 11 | 14 | 15 =>
      if overlaps w.flags 4 then commitEvents f
      below
      if overlaps w.flags 4 then
        commitHookEffectListUnmount P 3 f w.return_
        commitHookEffectListMount P 3 f
        commitHookEffectListUnmount P 5 f w.return_
    | 5 =>
      below
      if overlaps w.flags 512 then detachRef w
      let node ← (w.stateNode : Option Nat)
      if overlaps (← read f).flags 32 then ask [.content node []]
      if overlaps w.flags 4 then
        let old ← match w.alternate with | some c => do pure (← read c).memoizedProps | none => pure w.memoizedProps
        match w.type, old, w.memoizedProps with
        | .text tag, .obj _ (.object last), .obj _ (.object next) => let (last, next) := nodesOfBoth last next; setNames (updateProperties (← get).names node tag last next)
        | _, _, _ => stops
        modify fun s => { s with propsOfNode := (node, w.memoizedProps) :: s.propsOfNode.filter (·.1 != node) }
    | 6 =>
      below
      if overlaps w.flags 4 then
        let .text s := w.memoizedProps | stops
        ask [.data (← (w.stateNode : Option Nat)) s]
    | 1 => below; if overlaps w.flags 512 then detachRef w
    | 7 => if overlaps w.flags 512 then detachRef w
           below
    | 3 | 8 | 9 | 10 | 12 | 16 => below
    | 13 | 22 | 31 => commitSuspenseMutation P f below
    | _ => stops
where
  detachRef (w : FiberNode) : React W Unit := do if let some c := w.alternate then safelyDetachRef P c (← read c).return_
  /-- What goes, what is in the fiber, and then the place of the fiber itself. A fiber that has gone is in no other one any more (line 10487). -/
  traverse (w : FiberNode) : React W Unit := do
      for d in w.deletions.getD [] do
        let all := (← get).nextFiber
        commitDeletion P f (2 * all + 1) (some (← nodeOf (← hostParent all (some f)))) d
        for g in d :: (← read d).alternate.toList do write g ({ · with return_ := none })
      if overlaps w.subtreeFlags 13886 then below
      commitReconciliationEffects f

def commitMutationEffects (P : Page W) : (room : Nat) → Nat → React W Unit := through (commitMutationEffectsOnFiber P)

/-! ## A render -/

/-- `createRoot`, line 18577: a fiber for the root, which nothing is in yet. -/
def createRoot (page : W) : Store W := { page, fibers := #[{ tag := 3 }] }

mutual
/-- A value without components, as a page makes it: each object in it is a new one. -/
def newVal : Node → React W Val
  | .undefined => return .undefined
  | .null => return .null
  | .bool b => return .bool b
  | .text s => return .text s
  | .number x => return .number x
  | .code => newObject .function
  | .array items => do newObject (.list (← newVals items))
  | .element type key props => do newObject (.element (match type with | .tag tag => .text tag | .fragment => fragment) key (← newObject (.object (← newProps props))))
  | .component .. | .provider .. => stops
def newVals : List Node → React W (List Val)
  | [] => return []
  | n :: ns => return (← newVal n) :: (← newVals ns)
def newProps : List (Units × Node) → React W (List (Units × Val))
  | [] => return []
  | (name, n) :: ps => return (name, ← newVal n) :: (← newProps ps)
end

end

end ReactDom.Client
