import ReactDom.Client.React

/-!
# Lanes, and updates that wait

Each update is in a lane, and each render takes some lanes. A fiber knows the lanes of the updates in it, and those of the updates below it. So a render finds its way to the components that have
something to do, and skips the others. An update doesn't change anything at once: it waits in `concurrentQueues` until a render begins or ends, and asks for a microtask that looks for what is to be done.
-/

namespace ReactDom.Client

/-! ## Lanes -/

/-- `a & ~b` -/
def minus (a b : Nat) : Nat := a ^^^ (a &&& b)
/-- `0 !== (a & b)` -/
def overlaps (a b : Nat) : Bool := a &&& b != 0
/-- `(a & b) === a` -/
def isWithin (a b : Nat) : Bool := a &&& b == a
/-- `lanes & -lanes`: the first one of some lanes -/
def lowest (lanes : Lanes) : Lanes := lanes &&& (lanes ^^^ (lanes - 1))

/-- `getHighestPriorityLanes`, line 695: the lanes that are rendered together with the first one. Those of a click and of everything outside of a transition are (42 is 2, 8 and 32). -/
def getHighestPriorityLanes (lanes : Lanes) : Lanes :=
  let first := lowest lanes
  if overlaps lanes 42 then lanes &&& 42
  else if first < 262144 then first
  else if first < 4194304 then lanes &&& 3932160
  else if first < 67108864 then lanes &&& 62914560
  else if first < 1073741824 then first
  else 0

/-- `getNextLanes`, line 750: what is to be rendered next. `wipLanes` is what is rendered already, and goes on when nothing is more urgent. -/
def getNextLanes (root : Root) (wipLanes : Lanes) (rootHasPendingCommit : Bool := false) : Lanes :=
  let first (all pinged : Lanes) : Lanes :=
    let free := minus all root.suspendedLanes
    let cold := minus all root.warmLanes
    if free ≠ 0 then getHighestPriorityLanes free
    else if pinged ≠ 0 then getHighestPriorityLanes pinged
    else if !rootHasPendingCommit && cold ≠ 0 then getHighestPriorityLanes cold
    else 0
  let nonIdle := root.pendingLanes &&& 134217727
  let next := if nonIdle ≠ 0 then first nonIdle (root.pingedLanes &&& nonIdle) else first root.pendingLanes root.pingedLanes
  if next = 0 then 0
  else if wipLanes ≠ 0 ∧ wipLanes ≠ next ∧ !overlaps wipLanes root.suspendedLanes ∧ (lowest wipLanes ≤ lowest next ∨ lowest next = 32 ∧ overlaps (lowest wipLanes) 4194048) then wipLanes
  else next

/-- `checkIfRootIsPrerendering`, line 790 -/
def checkIfRootIsPrerendering (root : Root) (renderLanes : Lanes) : Bool := !overlaps (minus root.pendingLanes (minus root.suspendedLanes root.pingedLanes)) renderLanes

/-- `lanesToEventPriority`, line 985 -/
def lanesToEventPriority (lanes : Lanes) : Lanes :=
  let first := lowest lanes
  if first ≤ 2 then 2 else if first ≤ 8 then 8 else if overlaps first 134217727 then 32 else 268435456

section
variable {W : Type}

/-- `getEntangledLanes`, line 798: the lanes that a render takes in addition, since some transitions have to come together (#46) -/
def getEntangledLanes (lanes : Lanes) : React W Lanes := do if overlaps (← get).root.entangledLanes lanes then stops else return lanes

/-- `requestTransitionLane`, line 13588 (#46) -/
def requestTransitionLane : React W Lanes := stops

/-- `requestUpdateLane`, line 12008, with `resolveUpdatePriority`, line 995: the lane of an update that is made now. In a render it's that of the render. In a handler of a click it's 2, and 32 where nobody
says anything else. -/
def requestUpdateLane : React W Lanes := do
  let s ← get
  if overlaps s.executionContext 2 ∧ s.workInProgressRootRenderLanes ≠ 0 then return lowest s.workInProgressRootRenderLanes
  if s.isInTransition then return ← requestTransitionLane
  return if s.updatePriority ≠ 0 then s.updatePriority else s.eventPriority.getD 32

/-! ## Updates come into their queues -/

/-- Lanes come to a fiber and to its alternate, since nobody knows which of them is shown. -/
def addLanes (f : Nat) (lanes : Lanes) : React W Unit := do
  write f fun w => { w with lanes := w.lanes ||| lanes }
  if let some a := (← read f).alternate then write a fun w => { w with lanes := w.lanes ||| lanes }

/-- `enqueueUpdate$1`, line 2580 -/
def enqueueConcurrentUpdate (f : Nat) (queue : Option Nat) (update : Option Update) (lane : Lanes) : React W Unit := do
  modify fun s => { s with concurrentQueues := s.concurrentQueues ++ [(f, queue, update, lane)], concurrentlyUpdatedLanes := s.concurrentlyUpdatedLanes ||| lane }
  addLanes f lane

/-- `markUpdateLaneFromFiberToRoot`, line 2598: all fibers around it learn that there is something to do below them. (What is below something hidden waits in another way, #46.) -/
def markUpdateLaneFromFiberToRoot (f : Nat) (lane : Lanes) : React W Unit := do
  addLanes f lane
  up (← get).nextFiber (← read f).return_
where
  up : (room : Nat) → Option Nat → React W Unit
    | _, none => return
    | 0, _ => stops
    | room + 1, some p => do
      let w ← read p
      for f in p :: w.alternate.toList do write f fun w => { w with childLanes := w.childLanes ||| lane }
      up room w.return_

/-- `finishQueueingConcurrentUpdates`, line 2555 -/
def finishQueueingConcurrentUpdates : React W Unit := do
  let all := (← get).concurrentQueues
  modify ({ · with concurrentQueues := [], concurrentlyUpdatedLanes := 0 })
  for (f, queue, update, lane) in all do
    if let (some q, some u) := (queue, update) then modify fun s => { s with queues := s.queues.modify q fun q => { q with pending := q.pending ++ [u] } }
    if lane ≠ 0 then markUpdateLaneFromFiberToRoot f lane

/-- `getRootForUpdatedFiber`, line 2625: whether a fiber is in the root. That of a component that has gone isn't. When each of 50 commits has begun the next render, it's an error. -/
def getRootForUpdatedFiber (f : Nat) : React W Bool := do
  if 50 < (← get).nestedUpdateCount then
    modify ({ · with nestedUpdateCount := 0, hasNestedUpdates := false })
    throwReactError 185
  up (← get).nextFiber f
where
  up : (room : Nat) → Nat → React W Bool
    | 0, _ => stops
    | room + 1, f => do
      let w ← read f
      match w.return_ with
      | some p => up room p
      | none => return w.tag == 3

/-! ## A render is asked for -/

/-- `ensureRootIsScheduled`, line 13398 -/
def ensureRootIsScheduled : React W Unit := do
  modify ({ · with isScheduled := true, mightHavePendingSyncWork := true })
  if !(← get).didScheduleMicrotask then modify fun s => { s with didScheduleMicrotask := true, microtasks := s.microtasks ++ [.schedule] }

/-- `markRootUpdated$1`, line 865 -/
def markRootUpdated (lane : Lanes) : React W Unit := modify fun s =>
  let root := { s.root with pendingLanes := s.root.pendingLanes ||| lane }
  { s with root := if lane = 268435456 then root else { root with suspendedLanes := 0, pingedLanes := 0, warmLanes := 0 } }

/-- `scheduleUpdateOnFiber`, line 12041. An update from within a render only leaves its lane. (What a render that waits for a promise makes of it isn't said here, #46.) -/
def scheduleUpdateOnFiber (lane : Lanes) : React W Unit := do
  markRootUpdated lane
  if !overlaps (← get).executionContext 2 then ensureRootIsScheduled

/-- `entangleTransitionUpdate`, line 5747: for the lanes of a transition only (#46) -/
def entangleTransitionUpdate (_queue : Nat) (lane : Lanes) : React W Unit := if overlaps lane 4194048 then stops else return

end

end ReactDom.Client
