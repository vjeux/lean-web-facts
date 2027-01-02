import ReactDom.Client

/-!
# What React keeps in a browser

The values that a page and React hand to each other, what React keeps of a page (fibers with their hooks, updates that wait, the root and the tasks of the Scheduler), and the functions that read and
change it. The functions of `Fibers.lean` and of `Client/` are made of these. Each stands beside its line in `react-dom-client.production.js` of version 19.3.1.

What belongs to effects, contexts, transitions and the like has its place here from the start, also where nothing is said of it yet.
-/

namespace ReactDom.Client

open EcmaEngine
open ReactDom.Page (Op)

/-! ## The values of a page -/

mutual
/-- A value, as React sees it. Each object has a number of its own, and beside it stands what React sees in it. So two values can be compared as `Object.is` does, which decides whether a component is
skipped, whether a state has changed, and whether an effect runs again. -/
inductive Val where
  | undefined
  | null
  | bool (b : Bool)
  | text (s : Units)
  | number (x : Binary64)
  /-- `Symbol.for(name)` -/
  | symbol (name : String)
  /-- a node of the document -/
  | node (number : Nat)
  | obj (number : Nat) (what : What)
/-- What React sees in an object. What changes in one, such as `current` of a ref, isn't here, but in `Store.objects`. -/
inductive What where
  | function
  | list (items : List Val)
  /-- an object with these properties, such as those of an element -/
  | object (ps : List (Units × Val))
  /-- what `jsx` and `createElement` return. The type is a tag, one of React's Symbols, or a component. -/
  | element (type : Val) (key : Option Units) (props : Val)
  | portal (children : Val) (into : Nat) (key : Option Units)
  | context
  /-- `Context.Consumer` -/
  | consumer (context : Nat)
  | memo (type compare : Val)
  | forwardRef (render : Val)
  | lazy (load : Val)
  /-- A class that catches errors. A call of it is one of a method, whose name comes first: `getDerivedStateFromError` with the error, which gives what the class has caught then, `componentDidCatch` with the
  error, and `render` with its properties, what it has caught or *null*, and a function that forgets that again. -/
  | boundary
  | promise
  /-- an error of React's own, with its number -/
  | error (code : Nat)
  /-- what a listener gets from React -/
  | event
  /-- an object of which React only has to know which one it is -/
  | other
end

instance : Inhabited Val := ⟨.undefined⟩

/-- `Object.is(a, b)` -/
def objectIs : Val → Val → Bool
  | .undefined, .undefined | .null, .null => true
  | .bool a, .bool b => a == b
  | .text s, .text t => s == t
  | .number x, .number y => x == y
  | .symbol s, .symbol t => s == t
  | .node n, .node m => n == m
  | .obj n _, .obj m _ => n == m
  | _, _ => false

/-- `a === b`. Only for Numbers that's something else: *NaN* isn't the same as itself, and the two zeros are. -/
def isEqual : Val → Val → Bool
  | .number x, .number y => Page.isSame (.number x) (.number y)
  | a, b => objectIs a b

/-- `"function" === typeof v`. A class is one, too. -/
def Val.isFunction : Val → Bool
  | .obj _ .function | .obj _ (.boundary ..) => true
  | _ => false

/-- *null* or *undefined* -/
def Val.isNothing : Val → Bool
  | .undefined | .null => true
  | _ => false

/-- `v.name`, for an object whose properties are known -/
def Val.get (v : Val) (name : Units) : Val := match v with
  | .obj _ (.object ps) => (ps.lookup name).getD .undefined
  | _ => .undefined

/-! ## The properties of an element, for the functions of `Client.lean` -/

/-- What these functions see in a value. They treat all objects but functions alike. -/
def Val.toNode : Val → Node
  | .undefined => .undefined
  | .null => .null
  | .bool b => .bool b
  | .text s => .text s
  | .number x => .number x
  | .symbol _ | .obj _ .function | .obj _ (.boundary ..) => .code
  | .node _ | .obj .. => .array []

def nodesOf (ps : List (Units × Val)) : List (Units × Node) := ps.map fun (name, v) => (name, v.toNode)

/-- The properties before and now. Where both have the very same value, there is nothing to do, and it's as if it weren't there. (Of two objects and of two Symbols these functions don't see it.) -/
def nodesOfBoth (last next : List (Units × Val)) : List (Units × Node) × List (Units × Node) :=
  let stays (name : Units) : Bool := match last.lookup name, next.lookup name with
    | some v, some w => isEqual v w
    | _, _ => false
  let of := fun ((name, v) : Units × Val) => (name, if stays name then .undefined else v.toNode)
  (last.map of, next.map of)

/-! ## Updates and hooks -/

/-- In which render an update takes part, as bits, line 692: 2 for what a click or `flushSync` does, 8 for a moving pointer, 32 for everything else, 256 to 2097152 for transitions, 4194304 to 33554432 for
what a promise has held up, and 536870912 for what is hidden. -/
abbrev Lanes := Nat

/-- What makes the next state of a hook. -/
inductive Reducer where
  /-- `basicStateReducer`, line 4845: a function gets the state, and anything else is the next state. -/
  | basic
  | of (f : Val)
  /-- `actionStateReducer`, line 5200 -/
  | last

/-- An update that waits, line 5668. -/
structure Update where
  lane : Lanes
  /-- for `useOptimistic`: with these lanes it's forgotten again -/
  revertLane : Lanes := 0
  action : Val
  /-- what the setter has computed already -/
  eagerState : Option Val := none

/-- What a hook shares with its setter, `queue` in line 5070. Here the first update that waits is in front. -/
structure Queue where
  pending : List Update := []
  lanes : Lanes := 0
  dispatch : Val := .null
  lastRenderedReducer : Option Reducer := none
  lastRenderedState : Val := .null

/-- The dependencies of a hook, when there are any -/
abbrev Deps := Option (List Val)

/-- Who runs as an effect: a function of the page, or one that React has made for another hook. -/
inductive Create where
  | of (f : Val)
  /-- `subscribeToStore`, line 5036, for the object `inst` of the hook -/
  | subscribe (fiber inst : Nat) (subscribe : Val)
  /-- `updateStoreInstance`, line 5031 -/
  | updateStore (fiber inst : Nat) (next getSnapshot : Val)
  /-- `imperativeHandleEffect`, line 5423 -/
  | handle (create ref : Val)
  /-- `actionStateActionEffect`, line 5330 -/
  | action (queue : Nat) (action : Val)

/-- What is to be called before an effect runs again, and when its component goes. -/
inductive Cleanup where
  | of (f : Val)
  /-- `ref.current = null`, line 5436 -/
  | clear (ref : Val)
  /-- `ref(null)`, line 5428 -/
  | callWithNull (ref : Val)

/-- An effect of a component, line 5346. Its tag has 1 when it runs in this commit, and 2, 4 or 8 for `useInsertionEffect`, `useLayoutEffect` and `useEffect`. -/
structure Effect where
  tag : Nat
  create : Create
  deps : Deps
  /-- the place in `Store.cleanups`, which the effects of the same hook share from render to render -/
  inst : Nat

/-- What a hook keeps, `memoizedState`. -/
inductive Kept where
  /-- a state, an object of `useRef`, a name of `useId`, … -/
  | value (v : Val)
  /-- of `useMemo` and `useCallback` -/
  | memo (v : Val) (deps : Deps)
  | effect (e : Effect)

/-- A hook of a component, line 4737. -/
structure Hook where
  memoizedState : Kept := .value .null
  /-- the state before the first update that was left out, and the updates from there on, line 4933 -/
  baseState : Val := .null
  baseQueue : List Update := []
  /-- the place in `Store.queues`, or the number of an object of the hook -/
  queue : Option Nat := none

/-- What a component leaves for the commit, `updateQueue` in line 4784. -/
structure UpdateQueue where
  /-- from `lastEffect.next` on -/
  effects : List Effect := []
  /-- of `useEffectEvent`: an object, and the function that it has from the commit on -/
  events : List (Nat × Val) := []
  /-- of `useSyncExternalStore`: the function that asks, and what it has said -/
  stores : List (Val × Val) := []
  /-- of `useMemoCache`: its Arrays, which are in `Store.objects`, and which of them is next -/
  memoCache : Option (List Nat × Nat) := none

/-! ## Fibers -/

/-- `FiberNode`, line 2637. The tags are 0 for a component, 3 for the root, 5 for an element, 6 for a text and 7 for a fragment. (1 is for a class, 4 for a portal, 9 and 10 for a context, 11 for
`forwardRef`, 13 for `Suspense`, 14 and 15 for `memo`, 16 for `lazy`, 22 for what can be hidden, and 31 for `Activity`.) -/
structure FiberNode where
  tag : Nat := 0
  key : Option Units := none
  /-- The type of its element, and *null* for what has none. -/
  elementType : Val := .null
  /-- The same, but for `memo` and `lazy`, where it's the component. -/
  type : Val := .null
  /-- The node of the page, by its number. -/
  stateNode : Option Nat := none
  return_ : Option Nat := none
  child : Option Nat := none
  sibling : Option Nat := none
  index : Nat := 0
  ref : Val := .null
  refCleanup : Val := .null
  /-- What a fiber is made for: the properties of an element, or the text or the content of the others. -/
  pendingProps : Val := .null
  memoizedProps : Val := .null
  /-- `memoizedState` of a component -/
  hooks : List Hook := []
  /-- `memoizedState` of the root, which is what was rendered last, and of a class, which is what it has caught -/
  state : Val := .null
  /-- `memoizedState` of what can be hidden, when it is: the lanes that wait until it's shown -/
  hidden : Option Lanes := none
  updateQueue : Option UpdateQueue := none
  /-- `updateQueue` of the root and of a class: the updates that what is shown doesn't have yet -/
  baseUpdates : List Update := []
  /-- the contexts that it has read, and what it got -/
  dependencies : List (Nat × Val) := []
  flags : Nat := 0
  subtreeFlags : Nat := 0
  deletions : Option (List Nat) := none
  /-- the updates that wait in it, and those somewhere below it -/
  lanes : Lanes := 0
  childLanes : Lanes := 0
  alternate : Option Nat := none

instance : Inhabited FiberNode := ⟨{}⟩

/-! ## The root and the Scheduler -/

/-- `FiberRootNode`, line 17733 -/
structure Root where
  /-- the fiber of the root that is shown -/
  current : Nat := 0
  pendingLanes : Lanes := 0
  suspendedLanes : Lanes := 0
  pingedLanes : Lanes := 0
  warmLanes : Lanes := 0
  expiredLanes : Lanes := 0
  entangledLanes : Lanes := 0
  /-- the task that is going to render it, and for which lane -/
  callbackNode : Option Nat := none
  callbackPriority : Lanes := 0
  /-- `root.unmount()` was called. -/
  isUnmounted : Bool := false

/-- What the Scheduler does in a task. -/
inductive Job where
  /-- `performWorkOnRootViaSchedulerTask`, line 13555 -/
  | render
  /-- `flushPassiveEffects`, line 12936 -/
  | passiveEffects

structure Task where
  number : Nat
  /-- From when on it doesn't wait for a better moment. The task with the smallest one comes first. -/
  expirationTime : Nat
  job : Job

/-- What runs as soon as no function is running any more. -/
inductive Microtask where
  /-- `processRootScheduleInMicrotask`, line 13456 -/
  | schedule
  /-- a function that was given to `then` -/
  | call (f : Val) (args : List Val)

/-- Which functions the hooks are at the moment, `ReactSharedInternals.H`: none of them outside of a component, and others in the first render, in a later one, and when a component runs once more. -/
inductive Dispatcher where
  | contextOnly | onMount | onUpdate | onRerender
deriving DecidableEq

/-- A function that React has made and that the page calls. -/
inductive Made where
  /-- `dispatchSetState`, line 5663, for a fiber and a queue -/
  | setState (fiber queue : Nat)
  /-- `dispatchReducerAction`, line 5645 -/
  | dispatch (fiber queue : Nat)
  /-- `startTransition`, line 5504 -/
  | start (fiber queue : Nat)
  /-- `dispatchOptimisticSetState`, line 5709 -/
  | setOptimistic (fiber queue : Nat)
  /-- `dispatchActionState`, line 5087 -/
  | act (fiber queue pending state : Nat)
  /-- what `useEffectEvent` returns, line 5977, for its object -/
  | effectEvent (ref : Nat)
  /-- what a store calls when it has changed, line 5037 -/
  | storeChanged (fiber inst : Nat)
  /-- `setState` of a class that catches errors -/
  | setCaught (fiber : Nat) (caught : Val)
  /-- what a promise gets that has held up a render in these lanes: `pingSuspendedRoot`, line 13335 -/
  | ping (promise : Nat) (lanes : Lanes)
  /-- what a promise gets when something is shown in the place of a fiber: `resolveRetryWakeable`, line 13368 -/
  | retry (fiber promise : Nat)

/-! ## The monad -/

/-- React's variables, and what the page has of its own. -/
structure Store (W : Type) where
  page : W
  /-- Each fiber has the number of its place here. -/
  fibers : Array FiberNode := #[]
  nextNode : Nat := 1
  nextObject : Nat := 0
  /-- what is asked of the DOM -/
  ops : List Op := []
  names : Names := []
  /-- what changes in some objects, by their numbers -/
  objects : List (Nat × List (Units × Val)) := []
  /-- the functions that React has made, by their numbers -/
  made : List (Nat × Made) := []
  /-- the properties that an element of the DOM has, and the fiber that made it, by its number (line 8526) -/
  propsOfNode : List (Nat × Val) := []
  fiberOfNode : List (Nat × Nat) := []
  /-- the elements whose `click()` a script has called, as long as it's at work -/
  clicking : List Nat := []
  /-- The first one is that of the root, whose updates are what `root.render` was called with. -/
  queues : Array Queue := #[{}]
  cleanups : Array (Option Cleanup) := #[]
  root : Root := {}
  /-- `concurrentQueues`, line 2552: updates that come into their queues when a render begins or ends -/
  concurrentQueues : List (Nat × Option Nat × Option Update × Lanes) := []
  concurrentlyUpdatedLanes : Lanes := 0
  /-- a render, line 11972: 2 in `executionContext` while components run, and 4 while a commit does -/
  executionContext : Nat := 0
  workInProgress : Option Nat := none
  workInProgressRootRenderLanes : Lanes := 0
  entangledRenderLanes : Lanes := 0
  /-- how a render has come to its end: 5 when everything is there, 1 and 2 after an error, and 3, 4 and 6 when something waits -/
  exitStatus : Nat := 0
  didReceiveUpdate : Bool := false
  /-- `valueStack`, line 373: what the contexts had around the providers that are being rendered -/
  valueStack : List Val := []
  /-- `globalClientIdCounter`, line 4617 -/
  nextId : Nat := 0
  /-- a component, line 4607 -/
  dispatcher : Dispatcher := .contextOnly
  renderLanes : Lanes := 0
  currentlyRenderingFiber : Option Nat := none
  /-- the places of these hooks among those of the fiber and of its alternate -/
  workInProgressHook : Option Nat := none
  currentHook : Option Nat := none
  didScheduleRenderPhaseUpdate : Bool := false
  didScheduleRenderPhaseUpdateDuringThisPass : Bool := false
  /-- a commit, line 11996. 5 is what it leaves when effects of `useEffect` have to run later, and 0 when everything is done. -/
  pendingEffectsStatus : Nat := 0
  pendingEffectsLanes : Lanes := 0
  nestedUpdateCount : Nat := 0
  hasNestedUpdates : Bool := false
  /-- when what is to be done, line 13392 -/
  isScheduled : Bool := false
  didScheduleMicrotask : Bool := false
  mightHavePendingSyncWork : Bool := false
  isFlushingWork : Bool := false
  microtasks : List Microtask := []
  /-- the Scheduler -/
  tasks : List Task := []
  nextTask : Nat := 1
  needsPaint : Bool := false
  now : Nat := 10000
  /-- `ReactDOMSharedInternals.p`, the lane of an update when the code around it says so, the one for `window.event`, and whether the code around it is a transition (`ReactSharedInternals.T`) -/
  updatePriority : Lanes := 0
  eventPriority : Option Lanes := none
  isInTransition : Bool := false

/-- The number of the next fiber. No list of fibers is longer. -/
def Store.nextFiber {W : Type} (s : Store W) : Nat := s.fibers.size

/-- What is thrown. -/
inductive Thrown where
  /-- an error, or any other value of the page -/
  | error (v : Val)

/-- Something that happens to all this. It comes to its end with a value, or something is thrown, and what has happened until then stays. Or nothing is said (`stops`). -/
abbrev React (W α : Type) := ExceptT Thrown (StateT (Store W) Option) α

/-- Of what the page is told about an error: by `reportError` of the browser, or by the functions `onUncaughtError`, `onCaughtError` and `onRecoverableError` of the root. -/
inductive Report where
  | reported | uncaught | caught | recoverable

/-- What the functions of a page do. -/
structure Page (W : Type) where
  /-- A call of the function with this number. When React has made it, that has to be `callMade` of `Client/Root.lean`. -/
  call : (f : Nat) → (args : List Val) → React W Val
  report : Report → Val → React W Unit := fun _ _ => return

/-- Nothing is said here. -/
def stops {W α : Type} : React W α := ExceptT.mk fun _ => none

/-- How `beginWork` goes on with a fiber. -/
inductive Next where
  /-- `reconcileChildren`: this is in it now. -/
  | children (v : Val)
  /-- The same, and no fiber of before stays (`forceUnmountCurrentAndReconcile`). -/
  | anew (v : Val)
  /-- `bailoutOnAlreadyFinishedWork`: it's skipped, and only what is below it can have something to do. -/
  | bailout
  /-- This fiber is the next one, or there is none. -/
  | fiber (f : Option Nat)

section
variable {W : Type}

/-! ## Fibers and objects -/

def read (f : Nat) : React W FiberNode := do (← get).fibers[f]?
def write (f : Nat) (change : FiberNode → FiberNode) : React W Unit := modify fun s => { s with fibers := s.fibers.modify f change }
def ask (ops : List Op) : React W Unit := modify fun s => { s with ops := s.ops ++ ops }
def addFlags (f flags : Nat) : React W Unit := write f fun w => { w with flags := w.flags ||| flags }

/-- `createFiberImplClass`, line 2661. A new fiber has the lanes of the render that it's made in (line 2838). -/
def createFiber (tag : Nat) (pendingProps : Val) (key : Option Units) (type : Val := .null) : React W Nat := do
  let f := (← get).nextFiber
  modify fun s => { s with fibers := s.fibers.push { tag, pendingProps, key, elementType := type, type, lanes := s.entangledRenderLanes } }
  return f

/-- `createFiberFromTypeAndProps`, line 2737: which tag a fiber has for an element of this type. Of a type that isn't one, which is an error, nothing is said. -/
def tagOf : Val → Option Nat
  | .text _ => some 5
  | .symbol name => [("react.fragment", 7), ("react.strict_mode", 8), ("react.profiler", 12), ("react.suspense", 13), ("react.activity", 31)].lookup name
  | .obj _ what => match what with
    | .function => some 0
    | .boundary => some 1
    | .consumer _ => some 9
    | .context => some 10
    | .forwardRef _ => some 11
    | .memo .. => some 14
    | .lazy _ => some 16
    | _ => none
  | _ => none

/-- `createWorkInProgress`, line 2668 -/
def createWorkInProgress (current : Nat) (pendingProps : Val) : React W Nat := do
  let c ← read current
  let f ← match c.alternate with
    | none => do
      let f ← createFiber c.tag pendingProps c.key c.elementType
      write f ({ · with type := c.type, stateNode := c.stateNode, alternate := some current })
      write current ({ · with alternate := some f })
      pure f
    | some f => do
      write f ({ · with pendingProps, type := c.type, flags := 0, subtreeFlags := 0, deletions := none })
      pure f
  write f ({ · with
    flags := c.flags &&& 1206910976, lanes := c.lanes, childLanes := c.childLanes, child := c.child, memoizedProps := c.memoizedProps, hooks := c.hooks, state := c.state, hidden := c.hidden
    updateQueue := c.updateQueue, baseUpdates := c.baseUpdates, dependencies := c.dependencies, sibling := c.sibling, index := c.index, ref := c.ref, refCleanup := c.refCleanup })
  return f

/-- A new object. What changes in it is in `fields`. -/
def newObject (what : What) (fields : List (Units × Val) := []) : React W Val := modifyGet fun s =>
  (.obj s.nextObject what, { s with nextObject := s.nextObject + 1, objects := if fields.isEmpty then s.objects else (s.nextObject, fields) :: s.objects })

/-- `o.name` of an object that changes -/
def field (o : Nat) (name : Units) : React W Val := return ((((← get).objects.lookup o).getD []).lookup name).getD .undefined

/-- `o.name = v` -/
def setField (o : Nat) (name : Units) (v : Val) : React W Unit := modify fun s =>
  let set (fields : List (Units × Val)) := (name, v) :: fields.filter (·.1 != name)
  { s with objects := if s.objects.any (·.1 == o) then s.objects.map fun e => if e.1 == o then (o, set e.2) else e else (o, [(name, v)]) :: s.objects }

/-- A function that React makes for the page. -/
def newFunction (made : Made) : React W Val := do
  let n := (← get).nextObject
  modify fun s => { s with made := (n, made) :: s.made }
  newObject .function

/-- `throw Error(formatProdErrorMessage(code))` -/
def throwReactError {α : Type} (code : Nat) : React W α := do throw (.error (← newObject (.error code)))

/-- `f(…args)`. Of a call of something else, and of a class, which is an error in JavaScript, nothing is said. -/
def Page.callVal (P : Page W) (f : Val) (args : List Val) : React W Val := match f with
  | .obj n .function => P.call n args
  | _ => stops

end

end ReactDom.Client
