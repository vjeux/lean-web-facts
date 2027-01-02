import ReactDom.Fibers

/-!
# The phases of a commit

What a render has made comes to the page in a commit. It goes through the fibers several times, one after the other:

1. before anything changes (`commitBeforeMutationEffects`),
2. the changes of the DOM, and what has to be gone before the next effects run (`commitMutationEffects` in `Fibers.lean`). From then on the new fibers are the ones that are shown.
3. layout effects and refs (`commitLayoutEffects`),
4. and later, most often in a task of its own, the effects of `useEffect`: first what those of before have left behind (`commitPassiveUnmountEffects`), and then the new ones (`commitPassiveMountEffects`).

All but the first go through the fibers in the same way (`through` in `Fibers.lean`), and each has a function that says what happens at a fiber. A phase only goes where a fiber has one of its flags
somewhere in it. What a component has to do in each phase is in `Effects.lean` and `Refs.lean`. `Root.lean` says when the phases run.
-/

namespace ReactDom.Client

section
variable {W : Type}

/-- `commitBeforeMutationEffects`, line 9756: a container that had something else in it is emptied (1024 in the flags of the root). -/
def commitBeforeMutationEffects (f : Nat) : React W Unit := do if overlaps (← read f).flags 1024 then ask [.content 0 []]

/-! ## Layout effects -/

/-- `commitLayoutEffectOnFiber`, line 9962: what is in a fiber comes first, and only a fragment has its ref before that. -/
def commitLayoutEffectOnFiber (P : Page W) (f : Nat) (below : React W Unit) : React W Unit := do
    let w ← read f
    let below := if overlaps w.subtreeFlags 8772 then below else return
    match w.tag with
    | 0 | 11 | 15 => do
      below
      if overlaps w.flags 4 then commitHookEffectListMount P 5 f
    | 1 | 3 => do
      below
      if overlaps w.flags 64 then commitCallbacks P f
    | 5 => do
      below
      -- `commitHostMount`, line 9197, for `autoFocus` and images (#43)
      if overlaps w.flags 4 && w.alternate.isNone then stops
      if overlaps w.flags 512 then safelyAttachRef P f w.return_
    | 7 => do
      if overlaps w.flags 512 then safelyAttachRef P f w.return_
      below
    | 22 => commitOffscreenLayout P f below
    | _ => below

def commitLayoutEffects (P : Page W) : (room : Nat) → Nat → React W Unit := through (commitLayoutEffectOnFiber P)

/-! ## The effects of `useEffect` -/

/-- Which flags say that there is something to do in the last phase: after a transition also those of a new place and of an update, line 12928. -/
def passiveMask (lanes : Lanes) : Nat := if isWithin lanes 335544064 then 10262 else 10256

/-- `detachFiberAfterEffects`, line 10171: a fiber that has gone forgets everything but its lanes. -/
def detachFiber (f : Nat) : React W Unit := do
  let w ← read f
  if let (5, some node) := (w.tag, w.stateNode) then modify fun s => { s with propsOfNode := s.propsOfNode.filter (·.1 != node), fiberOfNode := s.fiberOfNode.filter (·.1 != node) }
  for g in f :: w.alternate.toList do write g fun w =>
    { w with
      alternate := none, child := none, deletions := none, sibling := none, stateNode := none, return_ := none, dependencies := [], pendingProps := .null, memoizedProps := .null, hooks := [], state := .null
      hidden := none, updateQueue := none, baseUpdates := [] }

/-- `commitPassiveUnmountEffectsInsideOfDeletedTree_begin`, line 11912: what the effects of a component that has gone have left behind, and then that of the components in it. -/
def commitPassiveUnmountOfDeleted (P : Page W) (ancestor : Nat) : (room : Nat) → Nat → React W Unit
  | 0, _ => stops
  | room + 1, f => do
    let w ← read f
    if w.tag = 0 ∨ w.tag = 11 ∨ w.tag = 15 then commitHookEffectListUnmount P 8 f (some ancestor)
    siblings room w.child
    detachFiber f
where
  siblings : (room : Nat) → Option Nat → React W Unit
    | _, none => return
    | 0, _ => stops
    | room + 1, some f => do
      let next := (← read f).sibling
      commitPassiveUnmountOfDeleted P ancestor room f
      siblings room next

/-- `detachAlternateSiblings`, line 11816: the fibers of before aren't a list any more. -/
def detachAlternateSiblings (f : Nat) : React W Unit := do
  if let some c := (← read f).alternate then
    let child := (← read c).child
    write c ({ · with child := none })
    cut (← get).nextFiber child
where
  cut : (room : Nat) → Option Nat → React W Unit
    | _, none => return
    | 0, _ => stops
    | room + 1, some f => do
      let next := (← read f).sibling
      write f ({ · with sibling := none })
      cut room next

/-- `commitPassiveUnmountOnFiber`, line 11849, and `recursivelyTraversePassiveUnmountEffects`, line 11830 -/
def commitPassiveUnmountOnFiber (P : Page W) (f : Nat) (below : React W Unit) : React W Unit := do
    let w ← read f
    let below := do
      if overlaps w.flags 16 then
        for d in w.deletions.getD [] do commitPassiveUnmountOfDeleted P f (2 * (← get).nextFiber + 1) d
        detachAlternateSiblings f
      if overlaps w.subtreeFlags 10256 then below
    match w.tag with
    | 0 | 11 | 15 => do
      below
      if overlaps w.flags 2048 then commitHookEffectListUnmount P 9 f w.return_
    | 22 => commitOffscreenPassiveUnmount P f below
    | _ => below

def commitPassiveUnmountEffects (P : Page W) : (room : Nat) → Nat → React W Unit := through (commitPassiveUnmountOnFiber P)

/-- `commitPassiveMountOnFiber`, line 11411 -/
def commitPassiveMountOnFiber (P : Page W) (lanes : Lanes) (f : Nat) (below : React W Unit) : React W Unit := do
    let w ← read f
    let below := if overlaps w.subtreeFlags (passiveMask lanes) then below else return
    match w.tag with
    | 0 | 11 | 15 => do
      below
      if overlaps w.flags 2048 then commitHookEffectListMount P 9 f
    | 22 => commitOffscreenPassiveMount P f below
    | _ => below

def commitPassiveMountEffects (P : Page W) (lanes : Lanes) : (room : Nat) → Nat → React W Unit := through (commitPassiveMountOnFiber P lanes)

end

end ReactDom.Client
