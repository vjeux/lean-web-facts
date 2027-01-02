import ReactDom.Client.React

/-!
# React DOM's own functions for fibers in a browser

React changes its fibers in place, and keeps two for each part of a page: the one that is shown, and its `alternate`, which the next render writes to. So these functions work on a store of fibers.
Each stands beside its line in `react-dom-client.production.js` of version 19.3.1, with the same way through it, for trees without components. Where React throws an error, or where a loop has more
rounds than `room`, they give nothing.

Left out are the lanes, and what React does to fibers that are gone: it empties them when it has the time.

That `render` asks for the same as `Page.Root.render` is compared by `lake exe react-dom-check fibers`, and not proved yet.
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

/-- The form of a child: nothing for what shows nothing, and no answer for what isn't described. -/
def formOf : Val → Option (Option Form)
  | .text s => some (if s.isEmpty then none else some { tag := 6, gets := .text s })
  | .number x => some (some { tag := 6, gets := .text (numberText x) })
  | v@(.obj _ (.list _)) => some (some { tag := 7, gets := v })
  | .obj _ (.element type key props) => match type with
    | .text _ => some (some { tag := 5, gets := props, key, type })
    | _ => if objectIs type fragment then some (some { tag := 7, gets := props.get children, key }) else none
  | .undefined | .null | .bool _ | .symbol _ | .obj _ .function => some none
  | .obj .. => none

/-- A new fiber with its parent, as in `createChild`, line 3716. -/
def newFiber (returnFiber : Nat) (form : Form) : React W Nat := do
  let f ← createFiber form.tag form.gets form.key form.type
  write f ({ · with return_ := some returnFiber })
  return f

def reuseFiber (returnFiber f : Nat) (form : Form) : React W Nat := do
  let f ← useFiber f form.gets
  write f ({ · with return_ := some returnFiber })
  return f

/-- Whether a fiber stays for something of this form. -/
def FiberNode.isFor (w : FiberNode) (form : Form) : Bool := objectIs w.type form.type && w.tag == form.tag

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

/-- `reconcileChildFibersImpl`, line 4078. A fragment without a key at the top is only what is in it. -/
def reconcileChildFibers (tracks : Bool) (returnFiber : Nat) (current : Option Nat) (child : Val) : React W (Option Nat) := do
  let room := (← get).nextFiber
  match match child with | .obj _ (.element type none props) => if objectIs type fragment then props.get children else child | _ => child with
  | .obj _ (.list items) => reconcileChildrenArray tracks returnFiber items 0 0 current none none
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
def reconcileChildren (current : Option Nat) (f : Nat) (next : Val) : React W Unit := do
  let child ← match current with
    | none => reconcileChildFibers false f none next
    | some c => do reconcileChildFibers true f (← read c).child next
  write f ({ · with child })

/-- `beginWork`, line 7768: the fibers of what is in a fiber. The root is the only one that gets something by an update (line 7880). -/
def beginWork (current : Option Nat) (f : Nat) (update : Val) : React W (Option Nat) := do
  let w ← read f
  match w.tag with
  | 3 => reconcileChildren current f update
  | 5 => do
    let old ← match current with | some c => do pure (some (← read c).memoizedProps) | none => pure none
    let next ← if shouldSetTextContent w.pendingProps then pure Val.null else do
      if old.any shouldSetTextContent then write f fun w => { w with flags := w.flags ||| 32 }
      pure (w.pendingProps.get children)
    reconcileChildren current f next
  | 6 => return none
  | 7 => reconcileChildren current f w.pendingProps
  | _ => stops
  return (← read f).child

/-- The nodes of the page in a fiber that are children of the element around it, line 8528. -/
def hostNodes : (room : Nat) → Option Nat → React W (List Nat)
  | _, none => return []
  | 0, _ => stops
  | room + 1, some f => do
    let w ← read f
    let here ← if w.tag = 5 ∨ w.tag = 6 then (do return [← (w.stateNode : Option Nat)]) else hostNodes room w.child
    return here ++ (← hostNodes room w.sibling)

/-- `bubbleProperties`, line 8335: a fiber knows what is to be done in it. -/
def bubbleProperties (f : Nat) : React W Unit := do
  let flags ← sum (← get).nextFiber (← read f).child 0
  write f fun w => { w with subtreeFlags := w.subtreeFlags ||| flags }
where
  sum : (room : Nat) → Option Nat → Nat → React W Nat
    | _, none, flags => return flags
    | 0, _, _ => stops
    | room + 1, some c, flags => do
      write c ({ · with return_ := some f })
      let w ← read c
      sum room w.sibling (flags ||| w.subtreeFlags ||| w.flags)

def newNode : React W Nat := modifyGet fun s => (s.nextNode, { s with nextNode := s.nextNode + 1 })

def setNames (r : Option (List Op × Names)) : React W Unit := do
  let (ops, names) ← (r : Option _)
  modify fun s => { s with names }
  ask ops

/-- `markUpdate`, line 8254, for an element or a text that stayed, when it has got something else -/
def markUpdate (current f : Nat) : React W Unit := do
  if !isEqual (← read current).memoizedProps (← read f).pendingProps then write f fun w => { w with flags := w.flags ||| 4 }

/-- `completeWork`, line 8359: a new element gets its children first, and then its properties. -/
def completeWork (current : Option Nat) (f : Nat) : React W Unit := do
  let w ← read f
  let stayed := if w.stateNode.isSome then current else none
  match w.tag, w.type, w.pendingProps with
  | 3, _, _ => match current with
    | some c => if (← read c).child.isNone then write f fun w => { w with flags := w.flags ||| 1024 }
    | none => stops
  | 5, .text tag, .obj _ (.object ps) => match stayed with
    | some c => markUpdate c f
    | none => do
      let node ← newNode
      ask [.createElement node tag]
      ask ((← hostNodes (← get).nextFiber w.child).map (.append node))
      write f ({ · with stateNode := some node })
      setNames (setInitialProperties (← get).names node tag (nodesOf ps))
  | 6, _, .text s => match stayed with
    | some c => markUpdate c f
    | none => do
      let node ← newNode
      ask [.createText node s]
      write f ({ · with stateNode := some node })
  | 7, _, _ => pure ()
  | _, _, _ => stops
  bubbleProperties f

/-- `completeUnitOfWork`, line 12815: up to the next fiber that isn't done. -/
def completeUnitOfWork : (room : Nat) → Nat → React W (Option Nat)
  | 0, _ => stops
  | room + 1, f => do
    completeWork (← read f).alternate f
    let w ← read f
    match w.sibling, w.return_ with
    | some next, _ => return some next
    | none, some up => completeUnitOfWork room up
    | none, none => return none

/-- `workLoopSync`, line 12583, with `performUnitOfWork`, line 12706 -/
def workLoop (update : Val) : (room : Nat) → Option Nat → React W Unit
  | _, none => return
  | 0, _ => stops
  | room + 1, some f => do
    let next ← beginWork (← read f).alternate f update
    write f fun w => { w with memoizedProps := w.pendingProps }
    match next with
    | some next => workLoop update room (some next)
    | none => workLoop update room (← completeUnitOfWork room f)

/-! ## The second pass -/

def isHostParent (w : FiberNode) : Bool := w.tag == 5 || w.tag == 3

/-- The closest element around a fiber, or the root, line 10913. -/
def hostParent : (room : Nat) → Option Nat → React W Nat
  | _, none | 0, _ => stops
  | room + 1, some f => do let w ← read f; if isHostParent w then return f else hostParent room w.return_

/-- `getHostSibling`, line 9236: up to the next fiber behind, and down in it to the first node that is at its place already. -/
def getHostSibling : (room : Nat) → Nat → React W (Option Nat)
  | 0, _ => stops
  | room + 1, f => do
    let w ← read f
    match w.sibling with
    | none => match w.return_ with
      | none => return none
      | some up => if isHostParent (← read up) then return none else getHostSibling room up
    | some next => down room next
where
  down : (room : Nat) → Nat → React W (Option Nat)
    | 0, _ => stops
    | room + 1, f => do
      let w ← read f
      if w.tag = 5 ∨ w.tag = 6 then if w.flags &&& 2 = 0 then return w.stateNode else getHostSibling room f
      else if w.flags &&& 2 ≠ 0 then getHostSibling room f
      else match w.child with
        | none => getHostSibling room f
        | some c => down room c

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

/-- `commitDeletionEffectsOnFiber`, line 10201: of what goes only the topmost nodes are taken away. -/
def commitDeletion (returnFiber f : Nat) : React W Unit := do
  let room := (← get).nextFiber
  let node ← nodeOf (← hostParent room (some returnFiber))
  let w ← read f
  let nodes ← if w.tag = 5 ∨ w.tag = 6 then (do return [← (w.stateNode : Option Nat)]) else hostNodes room w.child
  ask (nodes.map (.remove node))

/-- `commitMutationEffectsOnFiber`, line 10497, and `recursivelyTraverseMutationEffects`, line 10454 -/
def commitMutationEffects : (room : Nat) → Nat → React W Unit
  | 0, _ => stops
  | room + 1, f => do
    let w ← read f
    for d in w.deletions.getD [] do commitDeletion f d
    if w.subtreeFlags &&& 13886 ≠ 0 then siblings room w.child
    commitReconciliationEffects f
    let now ← read f
    match now.tag, now.type, now.memoizedProps with
    | 5, .text tag, .obj _ (.object ps) => do
      let node ← (now.stateNode : Option Nat)
      if now.flags &&& 32 ≠ 0 then ask [.content node []]
      if w.flags &&& 4 ≠ 0 then
        let old ← match now.alternate with | some c => do pure (← read c).memoizedProps | none => pure now.memoizedProps
        match old with
        | .obj _ (.object last) => let (last, next) := nodesOfBoth last ps; setNames (updateProperties (← get).names node tag last next)
        | _ => stops
    | 6, _, .text s => if w.flags &&& 4 ≠ 0 then ask [.data (← (now.stateNode : Option Nat)) s]
    | 3, _, _ | 7, _, _ => pure ()
    | _, _, _ => stops
where
  siblings : (room : Nat) → Option Nat → React W Unit
    | _, none => return
    | 0, _ => stops
    | room + 1, some f => do commitMutationEffects room f; siblings room (← read f).sibling

/-! ## A render -/

/-- `createRoot`, line 18577: a fiber for the root, which nothing is in yet. -/
def createRoot (page : W) : Store W × Nat := ({ page, fibers := #[{ tag := 3 }] }, 0)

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

/-- `root.render(next)`: the fibers of the next page, and what is asked for it. The other fibers of the root are the ones that are shown then (line 13106). -/
def render (current : Nat) (next : Node) : React W Nat := do
  let f ← createWorkInProgress current .null
  let room := 2 ^ 20
  workLoop (← newVal next) room (some f)
  -- `commitBeforeMutationEffects`, line 9756
  if (← read f).flags &&& 1024 ≠ 0 then ask [.content 0 []]
  commitMutationEffects room f
  return f

end

end ReactDom.Client
