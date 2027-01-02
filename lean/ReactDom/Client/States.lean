import ReactDom.Client.Hooks

/-!
# States (#39)

`useState` and `useReducer`, and the setters. An update can run already in the setter, when nothing else waits in the component. When it changes nothing there, nothing is rendered. Otherwise it runs in the
next render, in its turn.

Updates that a component makes while it renders are left to say.
-/

namespace ReactDom.Client

section
variable {W : Type}

def Reducer.reduce (P : Page W) : Reducer → (state action : Val) → React W Val
  | .basic, state, action => if action.isFunction then P.callVal action [state] else return action
  | .of f, state, action => P.callVal f [state, action]
  | .last, _, action => return action

def readQueue (q : Nat) : React W Queue := do (← get).queues[q]?
def writeQueue (q : Nat) (change : Queue → Queue) : React W Unit := modify fun s => { s with queues := s.queues.modify q change }

def Hook.state (hook : Hook) : Val := match hook.memoizedState with | .value v => v | _ => .null

/-! ## In a render -/

/-- The queue of a new hook, with its setter, line 5070 and 5838. -/
def mountQueue (i : Nat) (state : Val) (reducer : Reducer) (made : (fiber queue : Nat) → Made) : React W (Val × Val) := do
  let q := (← get).queues.size
  let setter ← newFunction (made (← renderingFiber) q)
  modify fun s => { s with queues := s.queues.push { dispatch := setter, lastRenderedReducer := some reducer, lastRenderedState := state } }
  writeHook i ({ · with memoizedState := .value state, baseState := state, queue := some q })
  return (state, setter)

/-- The loop of `updateReducerImpl`, line 4870: the updates that wait, in the order in which they were made. One that is in another lane than this render is left out, and so the component has to run once more in
that lane. Then all those behind it run again, too, from the state that it has found. `left` is that state with these updates, and what comes back is the state for now and `left`. -/
def runUpdates (P : Page W) (reducer : Reducer) : List Update → (state : Val) → (left : Option (Val × List Update)) → React W (Val × Option (Val × List Update))
  | [], state, left => return (state, left)
  | u :: us, state, left => do
    if u.revertLane ≠ 0 then stops -- of `useOptimistic` (#46)
    if isWithin u.lane (← get).renderLanes then
      let next ← match u.eagerState with | some next => pure next | none => reducer.reduce P state u.action
      runUpdates P reducer us next (left.map fun (base, waiting) => (base, waiting ++ [{ u with lane := 0 }]))
    else
      write (← renderingFiber) fun w => { w with lanes := w.lanes ||| u.lane }
      let (base, waiting) := left.getD (state, [])
      runUpdates P reducer us state (some (base, waiting ++ [u]))

/-- `updateReducerImpl`, line 4852: the state with the updates that wait. -/
def updateReducerImpl (P : Page W) (i : Nat) (reducer : Reducer) : React W (Val × Val) := do
  let hook ← readHook i
  let some q := hook.queue | throwReactError 311
  let queue ← readQueue q
  let updates := hook.baseQueue ++ queue.pending
  writeQueue q ({ · with lastRenderedReducer := some reducer, pending := [] })
  -- when this render comes to nothing, the next one finds them in the hook of before (line 4864)
  if let (some c, some old) := ((← read (← renderingFiber)).alternate, (← get).currentHook) then write c fun w => { w with hooks := w.hooks.modify old ({ · with baseQueue := updates }) }
  if updates.isEmpty then
    writeHook i fun hook => { hook with memoizedState := .value hook.baseState }
    writeQueue q ({ · with lanes := 0 }) -- no transition waits in it any more, line 4957
    return (hook.baseState, queue.dispatch)
  let (state, left) ← runUpdates P reducer updates hook.baseState none
  if !objectIs state hook.state then modify ({ · with didReceiveUpdate := true })
  let (baseState, baseQueue) := left.getD (state, [])
  writeHook i ({ · with memoizedState := .value state, baseState, baseQueue })
  writeQueue q ({ · with lastRenderedState := state })
  return (state, queue.dispatch)

/-- `rerenderReducer`, line 4960: when a component runs once more, with the updates that it has made itself (#39) -/
def rerenderReducer (_P : Page W) (_reducer : Reducer) : React W (Val × Val) := stops

/-- `useState`, line 5858 and 5996: the state and its setter, which is the same function in each render. -/
def useState (P : Page W) (initialState : Val) : React W (Val × Val) := dispatch
  (do
    let i ← mountWorkInProgressHook
    let state ← if initialState.isFunction then P.callVal initialState [] else pure initialState
    mountQueue i state .basic .setState)
  (do updateReducerImpl P (← updateWorkInProgressHook) .basic)
  (rerenderReducer P .basic)

/-- `useReducer`, line 5824 and 4848 -/
def useReducer (P : Page W) (reducer initialArg init : Val) : React W (Val × Val) := dispatch
  (do
    let i ← mountWorkInProgressHook
    let state ← match init with | .undefined => pure initialArg | _ => P.callVal init [initialArg]
    mountQueue i state (.of reducer) .dispatch)
  (do updateReducerImpl P (← updateWorkInProgressHook) (.of reducer))
  (rerenderReducer P (.of reducer))

/-! ## The setters -/

/-- `isRenderPhaseUpdate`, line 5731 -/
def isRenderPhaseUpdate (f : Nat) : React W Bool := do
  match (← get).currentlyRenderingFiber with
  | some c => return f == c || (← read f).alternate == some c
  | none => return false

/-- `enqueueRenderPhaseUpdate`, line 5738 (#39) -/
def enqueueRenderPhaseUpdate (_queue : Nat) (_update : Update) : React W Unit := stops

/-- An update that waits for a render, line 5699 -/
def enqueueUpdate (f q : Nat) (update : Update) : React W Unit := do
  enqueueConcurrentUpdate f (some q) (some update) update.lane
  if ← getRootForUpdatedFiber f then
    scheduleUpdateOnFiber update.lane
    entangleTransitionUpdate q update.lane

/-- Line 5680: what the next state is, when nothing waits in this component, and whether that's the state of now. Where the function of the page throws an error, the render finds out again. -/
def computeEagerState (P : Page W) (f q : Nat) (action : Val) : React W (Option (Val × Bool)) := do
  let w ← read f
  let waiting ← match w.alternate with | some a => do pure (← read a).lanes | none => pure 0
  let queue ← readQueue q
  match queue.lastRenderedReducer, w.lanes ||| waiting with
  | some reducer, 0 => tryCatch (do let next ← reducer.reduce P queue.lastRenderedState action; return some (next, objectIs next queue.lastRenderedState)) fun _ => return none
  | _, _ => return none

/-- `dispatchSetStateInternal`, line 5667. An update that changes nothing asks for no render, but stays in the queue: the next render of the component takes it. -/
def dispatchSetState (P : Page W) (f q : Nat) (action : Val) : React W Unit := do
  let update : Update := { lane := ← requestUpdateLane, action }
  if ← isRenderPhaseUpdate f then return ← enqueueRenderPhaseUpdate q update
  match ← computeEagerState P f q action with
  | some (next, true) =>
    enqueueConcurrentUpdate f (some q) (some { update with eagerState := some next }) 0
    if (← get).workInProgress.isNone then finishQueueingConcurrentUpdates
  | eager => enqueueUpdate f q { update with eagerState := eager.map (·.1) }

/-- `dispatchReducerAction`, line 5645: the reducer runs only in the next render. -/
def dispatchReducerAction (f q : Nat) (action : Val) : React W Unit := do
  let update : Update := { lane := ← requestUpdateLane, action }
  if ← isRenderPhaseUpdate f then enqueueRenderPhaseUpdate q update else enqueueUpdate f q update

end

end ReactDom.Client
