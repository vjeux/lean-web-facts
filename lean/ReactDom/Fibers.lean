import ReactDom.Client

/-!
# React DOM's own functions for fibers in a browser

React changes its fibers in place, and keeps two for each part of a page: the one that is shown, and its `alternate`, which the next render writes to. So these functions work on a store of fibers.
Each stands beside its line in `react-dom-client.production.js` of version 19.3.1, with the same way through it, for trees without components. Where React throws an error, or where a loop has more
rounds than `room`, they give nothing.

Left out are the lanes, and what React does to fibers that are gone: it empties them when it has the time. Every element counts as another object than before, as in `Update.lean`.

That `render` asks for the same as `Page.Root.render` is compared by `lake exe react-dom-check fibers`, and not proved yet.
-/

namespace ReactDom.Client

open Page (Op)

/-! ## The store -/

/-- What a fiber is made for: the properties of an element, or the text or the content of the others. -/
inductive Given where
  | props (ps : List (Units × Node))
  | value (n : Node)

/-- `FiberNode`, line 2637. The tags are 3 for the root, 5 for an element, 6 for a text and 7 for a fragment. -/
structure FiberNode where
  tag : Nat := 0
  key : Option Units := none
  type : Units := []
  /-- The node of the page, by its number. -/
  stateNode : Option Nat := none
  return_ : Option Nat := none
  child : Option Nat := none
  sibling : Option Nat := none
  index : Nat := 0
  pendingProps : Given := .value .null
  memoizedProps : Given := .value .null
  flags : Nat := 0
  subtreeFlags : Nat := 0
  deletions : Option (List Nat) := none
  alternate : Option Nat := none

structure Store where
  /-- Each fiber has the number of its place here. -/
  fibers : Array FiberNode := #[]
  nextNode : Nat := 1
  ops : List Op := []
  names : Names := []

/-- The number of the next fiber. No list of fibers is longer. -/
def Store.nextFiber (s : Store) : Nat := s.fibers.size

abbrev M := StateT Store Option

def read (f : Nat) : M FiberNode := do (← get).fibers[f]?
def write (f : Nat) (change : FiberNode → FiberNode) : M Unit := modify fun s => { s with fibers := s.fibers.modify f change }
def ask (ops : List Op) : M Unit := modify fun s => { s with ops := s.ops ++ ops }

/-- `createFiberImplClass`, line 2661 -/
def createFiber (tag : Nat) (pendingProps : Given) (key : Option Units) (type : Units := []) : M Nat := do
  let f := (← get).nextFiber
  modify fun s => { s with fibers := s.fibers.push { tag, pendingProps, key, type } }
  return f

/-- `createWorkInProgress`, line 2668 -/
def createWorkInProgress (current : Nat) (pendingProps : Given) : M Nat := do
  let c ← read current
  let f ← match c.alternate with
    | none => do
      let f ← createFiber c.tag pendingProps c.key c.type
      write f ({ · with stateNode := c.stateNode, alternate := some current })
      write current ({ · with alternate := some f })
      pure f
    | some f => do
      write f ({ · with pendingProps, type := c.type, flags := 0, subtreeFlags := 0, deletions := none })
      pure f
  write f ({ · with flags := c.flags &&& 1206910976, child := c.child, memoizedProps := c.memoizedProps, sibling := c.sibling, index := c.index })
  return f

/-! ## `createChildReconciler`, line 3582 -/

/-- `deleteChild`, line 3583 -/
def deleteChild (tracks : Bool) (returnFiber child : Nat) : M Unit := do
  if tracks then write returnFiber fun r => match r.deletions with
    | none => { r with deletions := some [child], flags := r.flags ||| 16 }
    | some ds => { r with deletions := some (ds ++ [child]) }

/-- `deleteRemainingChildren`, line 3591 -/
def deleteRemainingChildren (tracks : Bool) (returnFiber : Nat) : (room : Nat) → Option Nat → M Unit
  | _, none => return
  | 0, _ => failure
  | room + 1, some f => do
    if !tracks then return
    deleteChild tracks returnFiber f
    deleteRemainingChildren tracks returnFiber room (← read f).sibling

/-- `mapRemainingChildren`, line 3598: a `Map` by key, or by index where there is none. -/
def remaining : (room : Nat) → Option Nat → List ((Nat ⊕ Units) × Nat) → M (List ((Nat ⊕ Units) × Nat))
  | _, none, map => return map
  | 0, _, _ => failure
  | room + 1, some f, map => do
    let c ← read f
    let name := match c.key with | some k => .inr k | none => .inl c.index
    remaining room c.sibling (if map.any (·.1 == name) then map.map fun e => if e.1 == name then (name, f) else e else map ++ [(name, f)])

/-- `useFiber`, line 3606 -/
def useFiber (f : Nat) (pendingProps : Given) : M Nat := do
  let f ← createWorkInProgress f pendingProps
  write f ({ · with index := 0, sibling := none })
  return f

/-- `placeChild`, line 3612 -/
def placeChild (tracks : Bool) (new last index : Nat) : M Nat := do
  write new ({ · with index })
  if !tracks then write new (fun f => { f with flags := f.flags ||| 1048576 }); return last
  match (← read new).alternate with
  | some c => do
    let old := (← read c).index
    if old < last then write new (fun f => { f with flags := f.flags ||| 2 }); return last
    return old
  | none => write new (fun f => { f with flags := f.flags ||| 134217730 }); return last

/-- `placeSingleChild`, line 3627 -/
def placeSingleChild (tracks : Bool) (new : Nat) : M Nat := do
  if tracks && (← read new).alternate.isNone then write new fun f => { f with flags := f.flags ||| 134217730 }
  return new

/-- A new fiber with its parent, as in `createChild`, line 3716. -/
def newFiber (returnFiber tag : Nat) (gets : Given) (key : Option Units) (type : Units := []) : M Nat := do
  let f ← createFiber tag gets key type
  write f ({ · with return_ := some returnFiber })
  return f

def reuseFiber (returnFiber f : Nat) (gets : Given) : M Nat := do
  let f ← useFiber f gets
  write f ({ · with return_ := some returnFiber })
  return f

/-- `updateTextNode`, line 3633, and `updateFragment`, line 3700: the fiber of before when it has the same tag. -/
def updateSame (returnFiber : Nat) (current : Option Nat) (tag : Nat) (gets : Given) (key : Option Units) (type : Units := []) : M Nat := do
  match current with
  | some c => if (← read c).tag = tag ∧ (← read c).type = type then reuseFiber returnFiber c gets else newFiber returnFiber tag gets key type
  | none => newFiber returnFiber tag gets key type

/-- What a child is made into: the tag of its fiber, what the fiber gets, its key and its type. Nothing for what shows nothing, and no answer for what isn't described. -/
def formOf : Node → Option (Option (Nat × Given × Option Units × Units))
  | .text s => some (if s.isEmpty then none else some (6, .value (.text s), none, []))
  | .number x => some (some (6, .value (.text (numberText x)), none, []))
  | .array items => some (some (7, .value (.array items), none, []))
  | .element .fragment key props => some (some (7, .value ((props.lookup children).getD .undefined), key, []))
  | .element (.tag type) key props => some (some (5, .props props, key, type))
  | .undefined | .null | .bool _ | .code => some none
  | .component .. | .provider .. => none

/-- `createChild`, line 3716 -/
def createChild (returnFiber : Nat) (child : Node) : M (Option Nat) := do
  match ← (formOf child : Option _) with
  | none => return none
  | some (tag, gets, key, type) => return some (← newFiber returnFiber tag gets key type)

/-- `updateSlot`, line 3786: no fiber when the key is another one, or when nothing is shown. -/
def updateSlot (returnFiber : Nat) (old : Option Nat) (child : Node) : M (Option Nat) := do
  let key ← match old with | some o => do pure (← read o).key | none => pure none
  match ← (formOf child : Option _) with
  | none => return none
  | some (tag, gets, k, type) => if k = key then return some (← updateSame returnFiber old tag gets k type) else return none

/-- `updateFromMap`, line 3834 -/
def updateFromMap (map : List ((Nat ⊕ Units) × Nat)) (returnFiber index : Nat) (child : Node) : M (Option Nat) := do
  match ← (formOf child : Option _) with
  | none => return none
  | some (tag, gets, k, type) => return some (← updateSame returnFiber (map.lookup (match k with | some k => .inr k | none => .inl index)) tag gets k type)

/-- `null === previousNewFiber ? resultingFirstChild = newFiber : previousNewFiber.sibling = newFiber` -/
def chain (previous first : Option Nat) (new : Nat) : M (Option Nat) := do
  match previous with
  | none => return some new
  | some p => write p ({ · with sibling := some new }); return first

/-- The second loop of `reconcileChildrenArray`, line 3951: there are no fibers of before any more. -/
def createRemaining (tracks : Bool) (returnFiber : Nat) : List Node → (index last : Nat) → (previous first : Option Nat) → M (Option Nat)
  | [], _, _, _, first => return first
  | child :: rest, index, last, previous, first => do
    match ← createChild returnFiber child with
    | none => createRemaining tracks returnFiber rest (index + 1) last previous first
    | some new => do
      let last ← placeChild tracks new last index
      createRemaining tracks returnFiber rest (index + 1) last (some new) (← chain previous first new)

/-- The third loop, line 3967 -/
def updateRemaining (tracks : Bool) (returnFiber : Nat) : List Node → List ((Nat ⊕ Units) × Nat) → (index last : Nat) → (previous first : Option Nat) → M (Option Nat)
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
def reconcileChildrenArray (tracks : Bool) (returnFiber : Nat) : List Node → (index last : Nat) → (old previous first : Option Nat) → M (Option Nat)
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
def reconcileSingle (tracks : Bool) (returnFiber tag : Nat) (gets : Given) (key : Option Units) (type : Units) : (room : Nat) → Option Nat → M Nat
  | _, none => newFiber returnFiber tag gets key type
  | 0, _ => failure
  | room + 1, some c => do
    let old ← read c
    if old.key = key then
      if old.tag = tag ∧ old.type = type then
        deleteRemainingChildren tracks returnFiber room old.sibling
        reuseFiber returnFiber c gets
      else
        deleteRemainingChildren tracks returnFiber (room + 1) (some c)
        newFiber returnFiber tag gets key type
    else
      deleteChild tracks returnFiber c
      reconcileSingle tracks returnFiber tag gets key type room old.sibling

/-- `reconcileChildFibersImpl`, line 4078. A fragment without a key at the top is only what is in it. -/
def reconcileChildFibers (tracks : Bool) (returnFiber : Nat) (current : Option Nat) (child : Node) : M (Option Nat) := do
  let room := (← get).nextFiber
  let child := match child with | .element .fragment none props => (props.lookup children).getD .undefined | c => c
  match child with
  | .array items => reconcileChildrenArray tracks returnFiber items 0 0 current none none
  | _ => match ← (formOf child : Option _) with
    | none => deleteRemainingChildren tracks returnFiber room current; return none
    | some (6, gets, _, _) => do
      let first ← match current with | some c => do pure ((← read c).tag = 6 : Bool) | none => pure false
      match first, current with
      | true, some c => do
        deleteRemainingChildren tracks returnFiber room (← read c).sibling
        return some (← placeSingleChild tracks (← reuseFiber returnFiber c gets))
      | _, _ => do
        deleteRemainingChildren tracks returnFiber room current
        return some (← placeSingleChild tracks (← newFiber returnFiber 6 gets none))
    | some (tag, gets, key, type) => return some (← placeSingleChild tracks (← reconcileSingle tracks returnFiber tag gets key type room current))

/-! ## The first pass -/

/-- `shouldSetTextContent`, line 15482: whether a text or a Number is all that an element has. -/
def shouldSetTextContent : Given → Bool
  | .props ps => match ps.lookup children with | some (.text _) | some (.number _) => true | _ => false
  | .value _ => false

/-- `reconcileChildren`, line 6414 -/
def reconcileChildren (current : Option Nat) (f : Nat) (next : Node) : M Unit := do
  let child ← match current with
    | none => reconcileChildFibers false f none next
    | some c => do reconcileChildFibers true f (← read c).child next
  write f ({ · with child })

/-- `beginWork`, line 7768: the fibers of what is in a fiber. The root is the only one that gets something by an update (line 7880). -/
def beginWork (current : Option Nat) (f : Nat) (update : Node) : M (Option Nat) := do
  let w ← read f
  match w.tag, w.pendingProps with
  | 3, _ => reconcileChildren current f update
  | 5, .props ps => do
    let old ← match current with | some c => do pure (some (← read c).memoizedProps) | none => pure none
    let next ← if shouldSetTextContent (.props ps) then pure Node.null else do
      if old.any shouldSetTextContent then write f fun w => { w with flags := w.flags ||| 32 }
      pure ((ps.lookup children).getD .undefined)
    reconcileChildren current f next
  | 6, _ => return none
  | 7, .value content => reconcileChildren current f content
  | _, _ => failure
  return (← read f).child

/-- The nodes of the page in a fiber that are children of the element around it, line 8528. -/
def hostNodes : (room : Nat) → Option Nat → M (List Nat)
  | _, none => return []
  | 0, _ => failure
  | room + 1, some f => do
    let w ← read f
    let here ← if w.tag = 5 ∨ w.tag = 6 then (do return [← (w.stateNode : Option Nat)]) else hostNodes room w.child
    return here ++ (← hostNodes room w.sibling)

/-- `bubbleProperties`, line 8335: a fiber knows what is to be done in it. -/
def bubbleProperties (f : Nat) : M Unit := do
  let flags ← sum (← get).nextFiber (← read f).child 0
  write f fun w => { w with subtreeFlags := w.subtreeFlags ||| flags }
where
  sum : (room : Nat) → Option Nat → Nat → M Nat
    | _, none, flags => return flags
    | 0, _, _ => failure
    | room + 1, some c, flags => do
      write c ({ · with return_ := some f })
      let w ← read c
      sum room w.sibling (flags ||| w.subtreeFlags ||| w.flags)

def newNode : M Nat := modifyGet fun s => (s.nextNode, { s with nextNode := s.nextNode + 1 })

def setNames (r : Option (List Op × Names)) : M Unit := do
  let (ops, names) ← (r : Option _)
  modify fun s => { s with names }
  ask ops

/-- `completeWork`, line 8359: a new element gets its children first, and then its properties. -/
def completeWork (current : Option Nat) (f : Nat) : M Unit := do
  let w ← read f
  -- (two objects are never the same here, so an element that stayed always has others than before)
  let stayed := current.isSome && w.stateNode.isSome
  match w.tag, w.pendingProps with
  | 3, _ => match current with
    | some c => if (← read c).child.isNone then write f fun w => { w with flags := w.flags ||| 1024 }
    | none => failure
  | 5, .props ps =>
    if stayed then write f fun w => { w with flags := w.flags ||| 4 } else do
      let node ← newNode
      ask [.createElement node w.type]
      ask ((← hostNodes (← get).nextFiber w.child).map (.append node))
      write f ({ · with stateNode := some node })
      setNames (setInitialProperties (← get).names node w.type ps)
  | 6, .value (.text s) =>
    if stayed then do
      let old := match (← read (current.getD 0)).memoizedProps with | .value (.text t) => t | _ => []
      if old != s then write f fun w => { w with flags := w.flags ||| 4 }
    else do
      let node ← newNode
      ask [.createText node s]
      write f ({ · with stateNode := some node })
  | 7, _ => pure ()
  | _, _ => failure
  bubbleProperties f

/-- `completeUnitOfWork`, line 12815: up to the next fiber that isn't done. -/
def completeUnitOfWork : (room : Nat) → Nat → M (Option Nat)
  | 0, _ => failure
  | room + 1, f => do
    completeWork (← read f).alternate f
    let w ← read f
    match w.sibling, w.return_ with
    | some next, _ => return some next
    | none, some up => completeUnitOfWork room up
    | none, none => return none

/-- `workLoopSync`, line 12583, with `performUnitOfWork`, line 12706 -/
def workLoop (update : Node) : (room : Nat) → Option Nat → M Unit
  | _, none => return
  | 0, _ => failure
  | room + 1, some f => do
    let next ← beginWork (← read f).alternate f update
    write f fun w => { w with memoizedProps := w.pendingProps }
    match next with
    | some next => workLoop update room (some next)
    | none => workLoop update room (← completeUnitOfWork room f)

/-! ## The second pass -/

def isHostParent (w : FiberNode) : Bool := w.tag == 5 || w.tag == 3

/-- The closest element around a fiber, or the root, line 10913. -/
def hostParent : (room : Nat) → Option Nat → M Nat
  | _, none | 0, _ => failure
  | room + 1, some f => do let w ← read f; if isHostParent w then return f else hostParent room w.return_

/-- `getHostSibling`, line 9236: up to the next fiber behind, and down in it to the first node that is at its place already. -/
def getHostSibling : (room : Nat) → Nat → M (Option Nat)
  | 0, _ => failure
  | room + 1, f => do
    let w ← read f
    match w.sibling with
    | none => match w.return_ with
      | none => return none
      | some up => if isHostParent (← read up) then return none else getHostSibling room up
    | some next => down room next
where
  down : (room : Nat) → Nat → M (Option Nat)
    | 0, _ => failure
    | room + 1, f => do
      let w ← read f
      if w.tag = 5 ∨ w.tag = 6 then if w.flags &&& 2 = 0 then return w.stateNode else getHostSibling room f
      else if w.flags &&& 2 ≠ 0 then getHostSibling room f
      else match w.child with
        | none => getHostSibling room f
        | some c => down room c

/-- The number of the node that children of a fiber come into. -/
def nodeOf (f : Nat) : M Nat := do
  let w ← read f
  if w.tag = 3 then return 0 else (w.stateNode : Option Nat)

/-- `insertOrAppendPlacementNode`, line 9314 -/
def insertOrAppend (before : Option Nat) (parent f : Nat) : M Unit := do
  let w ← read f
  let nodes ← if w.tag = 5 ∨ w.tag = 6 then (do return [← (w.stateNode : Option Nat)]) else hostNodes (← get).nextFiber w.child
  ask (nodes.map (Page.putOp parent before))

/-- `commitReconciliationEffects`, line 10909 -/
def commitReconciliationEffects (f : Nat) : M Unit := do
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
def commitDeletion (returnFiber f : Nat) : M Unit := do
  let room := (← get).nextFiber
  let node ← nodeOf (← hostParent room (some returnFiber))
  let w ← read f
  let nodes ← if w.tag = 5 ∨ w.tag = 6 then (do return [← (w.stateNode : Option Nat)]) else hostNodes room w.child
  ask (nodes.map (.remove node))

/-- `commitMutationEffectsOnFiber`, line 10497, and `recursivelyTraverseMutationEffects`, line 10454 -/
def commitMutationEffects : (room : Nat) → Nat → M Unit
  | 0, _ => failure
  | room + 1, f => do
    let w ← read f
    for d in w.deletions.getD [] do commitDeletion f d
    if w.subtreeFlags &&& 13886 ≠ 0 then siblings room w.child
    commitReconciliationEffects f
    let now ← read f
    match now.tag, now.memoizedProps with
    | 5, .props ps => do
      let node ← (now.stateNode : Option Nat)
      if now.flags &&& 32 ≠ 0 then ask [.content node []]
      if w.flags &&& 4 ≠ 0 then
        let old ← match now.alternate with | some c => do pure (← read c).memoizedProps | none => pure now.memoizedProps
        match old with
        | .props last => setNames (updateProperties (← get).names node now.type last ps)
        | _ => failure
    | 6, .value (.text s) => if w.flags &&& 4 ≠ 0 then ask [.data (← (now.stateNode : Option Nat)) s]
    | 3, _ | 7, _ => pure ()
    | _, _ => failure
where
  siblings : (room : Nat) → Option Nat → M Unit
    | _, none => return
    | 0, _ => failure
    | room + 1, some f => do commitMutationEffects room f; siblings room (← read f).sibling

/-! ## A render -/

/-- `createRoot`, line 18577: a fiber for the root, which nothing is in yet. -/
def createRoot : Store × Nat := (((createFiber 3 (.value .null) none).run {}).map fun (f, s) => (s, f)).getD ({}, 0)

/-- `root.render(next)`: the fibers of the next page, and what is asked for it. The other fibers of the root are the ones that are shown then (line 13106). -/
def render (current : Nat) (next : Node) : M Nat := do
  let f ← createWorkInProgress current (.value .null)
  let room := 2 ^ 20
  workLoop next room (some f)
  -- `commitBeforeMutationEffects`, line 9756
  if (← read f).flags &&& 1024 ≠ 0 then ask [.content 0 []]
  commitMutationEffects room f
  return f

end ReactDom.Client
