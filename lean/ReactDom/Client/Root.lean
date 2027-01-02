import ReactDom.Client.Commit

/-!
# When something is rendered

An update only says that there is something to do. Who finds it is a microtask, as soon as no function of the page is running any more (`processRootScheduleInMicrotask`). What a click has asked for it
renders at once (`flushSyncWork`), and for everything else it asks the Scheduler for a task. So all updates of a handler are in one render, but for those that it has `flushSync` render at once.

Each render that comes to its end is followed by its commit (`commitRoot`), and after that React looks again, since the page may have asked for more in between. `flushSyncWork` sets `isFlushingWork`, and a
call of it that finds this set does nothing (`flushSyncWork_again` in `Skips.lean`). So in all that it calls, which gets it as the argument `flush`, this is `return`, and no function here is in itself. That
it stays set until the end, whatever the page does in between, is read off React's code, where nobody else changes it (lines 13410 and 13450), and isn't proved.
-/

namespace ReactDom.Client

section
variable {W : Type}

/-- How often a loop goes round at most for which nobody knows a bound. After that nothing is said. -/
def rounds : Nat := 2 ^ 20

/-! ## The Scheduler -/

/-- `unstable_scheduleCallback`, line 272 in `scheduler.production.js`. Within `timeout` milliseconds the job can wait for a better moment. -/
def scheduleCallback (timeout : Nat) (job : Job) : React W Nat := modifyGet fun s =>
  (s.nextTask, { s with nextTask := s.nextTask + 1, tasks := s.tasks ++ [{ number := s.nextTask, expirationTime := s.now + timeout, job }] })

/-- `unstable_cancelCallback`, line 219 there -/
def cancelCallback (number : Option Nat) : React W Unit := modify fun s => { s with tasks := s.tasks.filter fun t => some t.number != number }

/-- The task that comes next: the one that can wait for the shortest time, and of several the first one -/
def nextTask : List Task → Option Task
  | [] => none
  | t :: ts => match nextTask ts with
    | some u => if u.expirationTime < t.expirationTime then some u else some t
    | none => some t

/-! ## A commit -/

/-- Something that runs with a priority of its own. What the code around it has comes back then, also after an error. -/
def withPriority {α : Type} (priority : Lanes) (x : React W α) : React W α := do
  let s ← get
  let back : React W Unit := modify ({ · with updatePriority := s.updatePriority, isInTransition := s.isInTransition })
  modify ({ · with updatePriority := priority, isInTransition := false })
  let a ← tryCatch x fun thrown => do back; throw thrown
  back
  return a

/-- A phase of a commit. Its updates are as urgent as those of a click, and nothing is rendered until it's over. -/
def phase (priority : Lanes) (x : React W Unit) : React W Unit := withPriority priority do
  let before := (← get).executionContext
  modify ({ · with executionContext := before ||| 4 })
  x
  modify ({ · with executionContext := before })

/-- No way down from a fiber to another one has more steps: each function of a commit takes one for a fiber, and two more for what is in it. -/
def depth : React W Nat := return 3 * (← get).nextFiber + 3

/-- `flushPassiveEffects`, line 13229: the last phase of a commit, if that is still to come. Updates in it are as urgent as those from outside of any event. -/
def flushPassiveEffects (P : Page W) (flush : React W Unit) : React W Bool := do
  let s ← get
  if s.pendingEffectsStatus ≠ 5 then return false
  if overlaps s.executionContext 6 then throwReactError 331
  modify ({ · with pendingEffectsStatus := 0, pendingEffectsLanes := 0 })
  let priority := max 32 (lanesToEventPriority s.pendingEffectsLanes)
  phase priority do
    commitPassiveUnmountEffects P (← depth) s.root.current
    commitPassiveMountEffects P s.pendingEffectsLanes (← depth) s.root.current
  withPriority priority flush
  return true

/-- `markRootFinished`, line 870 -/
def markRootFinished (remaining : Lanes) : React W Unit := modify fun s =>
  let root := { s.root with pendingLanes := remaining, suspendedLanes := 0, pingedLanes := 0, warmLanes := 0 }
  { s with root := { root with expiredLanes := root.expiredLanes &&& remaining, entangledLanes := root.entangledLanes &&& remaining } }

/-- `flushSpawnedWork`, line 13134: the end of a commit. After a click its last phase comes at once, and otherwise in a task. When each commit asks for the next one, React counts how often. -/
def flushSpawnedWork (P : Page W) (flush : React W Unit) (hasPassiveEffects : Bool) (lanes : Lanes) : React W Unit := do
  modify ({ · with needsPaint := true, pendingEffectsStatus := if hasPassiveEffects then 5 else 0, pendingEffectsLanes := lanes })
  if overlaps lanes 3 then let _ ← flushPassiveEffects P flush
  ensureRootIsScheduled
  modify fun s =>
    let isNested := overlaps lanes 261930 && overlaps s.root.pendingLanes 42
    { s with hasNestedUpdates := isNested, nestedUpdateCount := if isNested && s.hasNestedUpdates then s.nestedUpdateCount + 1 else 0 }
  flush

/-- `commitRoot`, line 12906, with `flushMutationEffects`, line 12986, and `flushLayoutEffects`, line 13110: what a render has made comes to the page, one phase after the other. -/
def commitRoot (P : Page W) (flush : React W Unit) (finishedWork : Nat) (lanes : Lanes) : React W Unit := do
  let w ← read finishedWork
  let flags := w.flags ||| w.subtreeFlags
  let hasPassiveEffects := overlaps flags (passiveMask lanes)
  markRootFinished (w.lanes ||| w.childLanes ||| (← get).concurrentlyUpdatedLanes)
  modify fun s => { s with root := { s.root with callbackNode := none, callbackPriority := 0 } }
  if hasPassiveEffects then let _ ← scheduleCallback 5000 .passiveEffects
  if overlaps flags 13878 then
    phase 2 (commitBeforeMutationEffects finishedWork)
    phase 2 do commitMutationEffects P (← depth) finishedWork
  modify fun s => { s with root := { s.root with current := finishedWork } }
  if overlaps flags 8772 then phase 2 do commitLayoutEffects P (← depth) finishedWork
  flushSpawnedWork P flush hasPassiveEffects lanes

/-- `completeRoot`, line 12867. Before a commit the one before it has to come to its end. -/
def completeRoot (P : Page W) (flush : React W Unit) (finishedWork : Nat) (lanes : Lanes) : React W Unit := do
  let _ ← flushPassiveEffects P flush
  if (← get).pendingEffectsStatus ≠ 0 then stops
  commitRoot P flush finishedWork lanes

/-! ## A render -/

/-- `prepareFreshStack`, line 12424: a render begins at the root, and the updates that have come since the last one come into their queues. -/
def prepareFreshStack (lanes : Lanes) : React W Unit := do
  let f ← createWorkInProgress (← get).root.current .null
  let entangled ← getEntangledLanes lanes
  modify ({ · with workInProgress := some f, workInProgressRootRenderLanes := lanes, entangledRenderLanes := entangled, exitStatus := 0 })
  finishQueueingConcurrentUpdates

/-- `renderRootSync`, line 12522. A render in the same lanes that isn't through goes on. -/
def renderRootSync (P : Page W) (lanes : Lanes) : React W Unit := do
  let before := (← get).executionContext
  modify ({ · with executionContext := before ||| 2 })
  if (← get).workInProgressRootRenderLanes ≠ lanes then prepareFreshStack lanes
  workLoop P rounds (← get).workInProgress
  modify ({ · with executionContext := before, workInProgressRootRenderLanes := 0 })
  finishQueueingConcurrentUpdates

/-- `performWorkOnRoot`, line 12069: a render and its commit. In lanes that nobody has to wait for it lets others work in between (#46). -/
def performWorkOnRoot (P : Page W) (flush : React W Unit) (lanes : Lanes) (forceSync : Bool) : React W Unit := do
  let s ← get
  if overlaps s.executionContext 6 then throwReactError 327
  let finishedWork : React W Nat := do (← read (← get).root.current).alternate
  if !forceSync && !overlaps lanes (127 ||| s.root.expiredLanes) || checkIfRootIsPrerendering s.root lanes then
    renderRootConcurrent prepareFreshStack (performUnitOfWork P rounds) lanes
    if !(← isRenderConsistentWithExternalStores P (← finishedWork)) then renderRootSync P lanes
  else renderRootSync P lanes
  let lanes ← if (← get).exitStatus = 2 then recoverFromConcurrentError (renderRootSync P) lanes else pure lanes
  let complete := do completeRoot P flush (← finishedWork) lanes
  let status := (← get).exitStatus
  if status = 2 ∨ status = 5 ∧ !isWithin lanes 62914560 then complete else finishSuspendedRender lanes complete
  ensureRootIsScheduled

/-- What is to be rendered next, where a render that isn't through has its say. -/
def nextLanes : React W Lanes := return getNextLanes (← get).root (← get).workInProgressRootRenderLanes

/-- `flushSyncWorkAcrossRoots_impl`, line 13408, with `performSyncWorkOnRoot`, line 13574: renders as long as there is something that can't wait. -/
def flushSyncWork (P : Page W) : React W Unit := do
  if (← get).isFlushingWork || !(← get).mightHavePendingSyncWork then return
  modify ({ · with isFlushingWork := true })
  work rounds
  modify ({ · with isFlushingWork := false })
where
  work : (room : Nat) → React W Unit
    | 0 => stops
    | room + 1 => do
      let lanes ← nextLanes
      if !(← get).isScheduled || !overlaps lanes 3 || checkIfRootIsPrerendering (← get).root lanes then return
      if !(← flushPassiveEffects P (return)) then performWorkOnRoot P (return) lanes true
      work room

/-! ## Who renders -/

/-- `scheduleTaskForRootDuringMicrotask`, line 13483: what can wait gets a task of the Scheduler, unless it has one already. What comes back is the lane of what is to be done next. -/
def scheduleTaskForRoot : React W Lanes := do
  let (root, lanes) := ((← get).root, ← nextLanes)
  let set (callbackNode : Option Nat) (callbackPriority : Lanes) : React W Lanes := do
    modify fun s => { s with root := { s.root with callbackNode, callbackPriority } }
    return callbackPriority
  if lanes ≠ 0 && (!overlaps lanes 3 || checkIfRootIsPrerendering root lanes) then
    if lowest lanes = root.callbackPriority then return root.callbackPriority
    cancelCallback root.callbackNode
    set (← scheduleCallback (match lanesToEventPriority lanes with | 2 | 8 => 250 | 32 => 5000 | _ => 1073741823) .render) (lowest lanes)
  else
    cancelCallback root.callbackNode
    set none (if lanes = 0 then 0 else 2)

/-- `processRootScheduleInMicrotask`, line 13456 -/
def processRootScheduleInMicrotask (P : Page W) : React W Unit := do
  modify ({ · with didScheduleMicrotask := false, mightHavePendingSyncWork := false })
  if (← get).isScheduled then
    let lane ← scheduleTaskForRoot
    modify ({ · with isScheduled := lane != 0, mightHavePendingSyncWork := overlaps lane 3 })
  flushSyncWork P

/-- All that waits until no function of the page is running any more -/
def runMicrotasks (P : Page W) : (room : Nat := rounds) → React W Unit
  | 0 => stops
  | room + 1 => do
    match (← get).microtasks with
    | [] => return
    | m :: ms => do
      modify ({ · with microtasks := ms })
      match m with
      | .schedule => processRootScheduleInMicrotask P
      | .call .. => stops
      runMicrotasks P room

/-- `performWorkOnRootViaSchedulerTask`, line 13555 -/
def performWorkOnRootViaSchedulerTask (P : Page W) (didTimeout : Bool) : React W Unit := do
  let before := (← get).root.callbackNode
  if ← flushPassiveEffects P (flushSyncWork P) then if (← get).root.callbackNode ≠ before then return
  let lanes ← nextLanes
  if lanes = 0 then return
  performWorkOnRoot P (flushSyncWork P) lanes didTimeout
  let _ ← scheduleTaskForRoot
  -- it goes on in the next task (#46)
  if before.isSome && (← get).root.callbackNode = before then stops

/-- `performWorkUntilDeadline`, line 121 in `scheduler.production.js`: a task of the browser. The Scheduler does one thing after the other until something is to be painted, or 5 milliseconds are over. -/
def performWorkUntilDeadline (P : Page W) : React W Unit := do
  modify ({ · with needsPaint := false })
  work (← get).now rounds
where
  work (start : Nat) : (room : Nat) → React W Unit
    | 0 => stops
    | room + 1 => do
      let s ← get
      let some task := nextTask s.tasks | return
      if s.now < task.expirationTime && (s.needsPaint || 5 ≤ s.now - start) then return
      cancelCallback (some task.number)
      match task.job with
      | .render => performWorkOnRootViaSchedulerTask P (task.expirationTime ≤ s.now)
      | .passiveEffects => let _ ← flushPassiveEffects P (flushSyncWork P)
      work start room

/-! ## What the page calls -/

/-- `updateContainerImpl`, line 17824 -/
def updateContainer (element : Val) (lane : Lanes) : React W Unit := do
  let root := (← get).root.current
  -- (in a render it would come into the queue at once, line 4296)
  if overlaps (← get).executionContext 2 then stops
  enqueueConcurrentUpdate root (some 0) (some { lane, action := element }) lane
  if ← getRootForUpdatedFiber root then
    scheduleUpdateOnFiber lane
    entangleTransitionUpdate 0 lane

/-- `root.render(element)`, line 18491 -/
def render (element : Val) : React W Unit := do
  if (← get).root.isUnmounted then throwReactError 409
  updateContainer element (← requestUpdateLane)

/-- `flushSyncWork$1`, line 12402: in a render and in a commit it does nothing. -/
def flushSyncWorkNow (P : Page W) : React W Unit := do if !overlaps (← get).executionContext 6 then flushSyncWork P

/-- `root.unmount()`, line 18499 -/
def unmount (P : Page W) : React W Unit := do
  if (← get).root.isUnmounted then return
  modify fun s => { s with root := { s.root with isUnmounted := true } }
  updateContainer .null 2
  flushSyncWorkNow P

/-- `flushSync(f)`, line 89 in `react-dom.production.js`: what `f` asks for is rendered before it returns, also when `f` throws an error. In a component, while React renders, it
has to wait. -/
def flushSync {α : Type} (P : Page W) (f : React W α) : React W α := do
  let a ← tryCatch (withPriority 2 f) fun thrown => do flushSyncWorkNow P; throw thrown
  flushSyncWorkNow P
  return a

/-- What the functions do that React has made. -/
def callMade (P : Page W) (args : List Val) : Made → React W Val
  | .setState f q => do dispatchSetState P f q (args.headD .undefined); return .undefined
  | .dispatch f q => do dispatchReducerAction f q (args.headD .undefined); return .undefined
  | .start f q => do callStart P f q (args.headD .undefined); return .undefined
  | .setOptimistic f q => do dispatchOptimisticSetState f q (args.headD .undefined); return .undefined
  | .act f q pending state => do dispatchActionState P f q pending state (args.headD .undefined); return .undefined
  | .effectEvent ref => callEffectEvent P ref args
  | .storeChanged f inst => do storeChanged P f inst; return .undefined
  | .setCaught f caught => do setCaught f caught; return .undefined
  | .ping promise lanes => do pingSuspendedRoot promise lanes; return .undefined
  | .retry f promise => do resolveRetryWakeable f promise; return .undefined

/-- A page whose functions do what `says` says. They can call each other and the functions that React has made, as deep as `calls`, and behind that nothing is said. -/
def pageOf (says : Page W → (f : Nat) → List Val → React W Val) (report : Report → Val → React W Unit) : (calls : Nat) → Page W
  | 0 => { call := fun _ _ => stops, report }
  | calls + 1 =>
    let P := pageOf says report calls
    { call := fun f args => do match (← get).made.lookup f with | some made => callMade P args made | none => says P f args, report }

end

end ReactDom.Client
