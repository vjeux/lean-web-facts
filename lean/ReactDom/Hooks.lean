import ReactDom.Elements

/-!
# What hooks do on a server

React DOM's own functions for a component that is a function, one here for each of `react-dom-server-legacy.browser.production.js` of version 19.3.1, with its line beside it. React keeps some
variables while it renders a component: the list of its hooks, which one was called last, and how many ids it has used. They are a `State`, and what a function does to them is `React`.

A function of the page, such as the component itself or what `useMemo` is given, can call hooks, too, and set states. `Page` says what a call of it does. Where React throws an error, or where
nothing is said here, nothing comes back. Nothing is said of `useActionState`, of `use` with a promise, of `useEffectEvent`, `useCacheRefresh` and `useHostTransitionStatus`. And nothing is said
when a component runs again and a hook finds what another kind of hook has kept, which breaks the rules of hooks.

`lake exe react-dom-check hooks` holds each of these against React itself, with random components (spec 031 FR7).
-/

namespace ReactDom.Hooks

open Ecma Ecma.Machine EcmaEngine Facts.Pieces Elements

/-! ## What React keeps while a component is rendered -/

/-- What a hook keeps, `memoizedState`. -/
inductive Kept where
  /-- *null*, as in a new one -/
  | nothing
  | state (d : Data)
  /-- what `useMemo` has returned, and for which dependencies, if it was given any -/
  | memo (value : Data) (deps : Option (List Data))
  /-- the object of `useRef` with this number -/
  | ref (number : Nat)

/-- The function that `useState` and `useReducer` hand out, line 3313: `dispatchAction` with two arguments that are given already, the component and the queue of the hook. -/
structure Setter where
  component : Nat
  queue : Nat
deriving DecidableEq

/-- A hook of the component, line 3251. Its `queue` has the function that sets the state. -/
structure Hook where
  memoizedState : Kept := .nothing
  queue : Option Setter := none

/-- React's variables from line 3187 on, and what the page has of its own. -/
structure State (W : Type) where
  page : W
  /-- `_currentValue2` of each context, `currentResumableState.idPrefix`, and `currentlyRenderingTask.treeContext` -/
  place : Place := {}
  /-- `currentlyRenderingComponent`. Each time a component is rendered that's a new object, and here a new number. -/
  component : Option Nat := none
  /-- the hooks from `firstWorkInProgressHook` on, each in `next` of the one before -/
  hooks : List Hook := []
  /-- the place of `workInProgressHook` among them -/
  workInProgressHook : Option Nat := none
  isReRender : Bool := false
  didScheduleRenderPhaseUpdate : Bool := false
  localIdCounter : Nat := 0
  /-- `renderPhaseUpdates`: for a queue, what its setter was called with, the first call in front -/
  renderPhaseUpdates : Option (List (Nat × List Data)) := none
  numberOfReRenders : Nat := 0
  /-- how many components and queues there were so far, so that the next one gets a number of its own -/
  components : Nat := 0
  queues : Nat := 0
  /-- `current` of each object that `useRef` has made. The page can change it. -/
  refs : List Data := []

/-- Something that happens to all this, and what it returns. -/
abbrev React (W α : Type) := StateT (State W) Option α

/-- What the functions of a page do. -/
structure Page (W : Type) where
  /-- whether `typeof` says so -/
  isFunction : Data → Bool
  call : (f : Data) → (args : List Data) → React W Data

/-- An error is thrown here, or nothing is said. -/
def stops {W α : Type} : React W α := fun _ => none

section
variable {W : Type}

/-! ## The list of hooks -/

/-- `resolveCurrentlyRenderingComponent`, line 3244: an error outside of a component -/
def resolveCurrentlyRenderingComponent : React W Nat := do
  match (← get).component with
  | some c => return c
  | none => stops

/-- `createWorkInProgressHook`, line 3253, with `createHook`, line 3249: goes on to the next hook. The first time the component runs each one is new. When it runs again, it has to find them all. -/
def createWorkInProgressHook : React W Unit := do
  let s ← get
  let next := match s.workInProgressHook with
    | none => 0
    | some i => i + 1
  if next < s.hooks.length then set { s with workInProgressHook := some next, isReRender := true }
  else if 0 < s.numberOfReRenders then stops
  else set { s with hooks := s.hooks ++ [({} : Hook)], workInProgressHook := some next, isReRender := false }

/-- `workInProgressHook`, when it isn't *null* -/
def currentHook : React W Hook := do
  let s ← get
  match s.workInProgressHook with
  | some i => match s.hooks[i]? with
    | some h => return h
    | none => stops
  | none => stops

/-- Changes `workInProgressHook`. -/
def changeHook (f : Hook → Hook) : React W Unit := do
  let s ← get
  match s.workInProgressHook with
  | some i => set { s with hooks := s.hooks.modify i f }
  | none => stops

/-- `resetHooksState`, line 3270 -/
def resetHooksState : React W Unit := modify fun s =>
  { s with component := none, hooks := [], workInProgressHook := none, didScheduleRenderPhaseUpdate := false, renderPhaseUpdates := none, numberOfReRenders := 0 }

/-! ## States -/

/-- `dispatchAction`, line 3344: a call of a setter. It changes something only while its own component is rendered, which runs again then, but no more than 25 times. -/
def dispatchAction (setter : Setter) (action : Data) : React W Unit := do
  let s ← get
  if 25 ≤ s.numberOfReRenders then stops
  if s.component = some setter.component then
    let all := s.renderPhaseUpdates.getD []
    let all := match all.lookup setter.queue with
      | some _ => all.map fun q => if q.1 = setter.queue then (q.1, q.2 ++ [action]) else q
      | none => all ++ [(setter.queue, [action])]
    set { s with didScheduleRenderPhaseUpdate := true, renderPhaseUpdates := some all }

/-- What makes the next state: `basicStateReducer`, line 3281, for `useState`, or a function of the page. -/
inductive Reducer where
  | basic
  | of (f : Data)

def Reducer.reduce (P : Page W) : Reducer → (state action : Data) → React W Data
  | .basic, state, action => if P.isFunction action then P.call action [state] else return action
  | .of f, state, action => P.call f [state, action]

/-- `useReducer`, line 3284. What it returns is an Array with the state and its setter. -/
def useReducer (P : Page W) (reducer : Reducer) (initialArg init : Data) : React W (Data × Setter) := do
  let component ← resolveCurrentlyRenderingComponent
  createWorkInProgressHook
  let hook ← currentHook
  if (← get).isReRender then
    match hook.queue, hook.memoizedState with
    | some setter, .state state => match ((← get).renderPhaseUpdates.getD []).lookup setter.queue with
      | some actions => do
        modify fun s => { s with renderPhaseUpdates := s.renderPhaseUpdates.map (·.filter (·.1 ≠ setter.queue)) }
        let state ← actions.foldlM (reducer.reduce P) state
        changeHook ({ · with memoizedState := .state state })
        return (state, setter)
      | none => return (state, setter)
    | _, _ => stops
  else
    let state ← match reducer with
      | .basic => if P.isFunction initialArg then P.call initialArg [] else pure initialArg
      | .of _ => if isUndefined init then pure initialArg else P.call init [initialArg]
    let s ← get
    let setter : Setter := ⟨component, s.queues⟩
    set { s with queues := s.queues + 1 }
    changeHook fun _ => { memoizedState := .state state, queue := some setter }
    return (state, setter)

/-- `useState`, line 3470 -/
def useState (P : Page W) (initialState : Data) : React W (Data × Setter) := useReducer P .basic initialState (.val .undefined)

/-! ## Values that are kept -/

/-- Whether two values are the same for `Object.is`. Two objects can be one or not, and the data don't say which. -/
def isSame : Data → Data → Option Bool
  | .val v, .val w => some (decide (v = w))
  | .val _, _ | _, .val _ => some false
  | _, _ => none

/-- Line 3330 to 3337: whether nothing has changed in two lists, as far as the shorter one goes -/
def areSame : List Data → List Data → Option Bool
  | d :: ds, e :: es => match isSame d e with
    | some true => areSame ds es
    | other => other
  | _, _ => some true

/-- The dependencies of a hook: *null* and *undefined* are none. Nothing is said of what isn't an Array. -/
def depsOf : Data → Option (Option (List Data))
  | .val .undefined | .val .null => some none
  | .list ds => some (some ds)
  | _ => none

/-- `useMemo`, line 3320. `nextCreate` is called, but for a component that runs again with the same dependencies. -/
def useMemo (P : Page W) (nextCreate deps : Data) : React W Data := do
  let _ ← resolveCurrentlyRenderingComponent
  createWorkInProgressHook
  let some deps := depsOf deps | stops
  let compute : React W Data := do
    let value ← P.call nextCreate []
    changeHook ({ · with memoizedState := .memo value deps })
    return value
  match (← currentHook).memoizedState with
  | .nothing => compute
  | .memo value before => match deps, before with
    | some deps, some before => match areSame deps before with
      | some true => return value
      | some false => compute
      | none => stops
    | _, _ => compute
  | _ => stops

/-- `useCallback`, line 3476: `useMemo` of a function that returns `callback` -/
def useCallback (callback deps : Data) : React W Data := useMemo { isFunction := fun _ => true, call := fun f _ => return f } callback deps

/-- `useRef`, line 3460: the number of the object, whose `current` is in `refs`. -/
def useRef (initialValue : Data) : React W Nat := do
  let _ ← resolveCurrentlyRenderingComponent
  createWorkInProgressHook
  match (← currentHook).memoizedState with
  | .nothing =>
    let s ← get
    set { s with refs := s.refs ++ [initialValue] }
    changeHook ({ · with memoizedState := .ref s.refs.length })
    return s.refs.length
  | .ref number => return number
  | _ => stops

/-! ## Without a hook of their own -/

/-- `useContext`, line 3454. `use` of a context and `readContext`, line 3441, return the same, and don't ask for a component. -/
def useContext (context : Ref) : React W Data := do
  let _ ← resolveCurrentlyRenderingComponent
  match (← get).place.contexts.lookup context with
  | some value => return value
  | none => stops

/-- `useId`, line 3490 -/
def useId : React W Units := do
  let s ← get
  if s.component.isNone then stops
  set { s with localIdCounter := s.localIdCounter + 1 }
  return makeId s.place.idPrefix (getTreeId s.place.treeContext) s.localIdCounter

/-- `useEffect`, `useLayoutEffect`, `useInsertionEffect`, `useImperativeHandle` and `useDebugValue`, line 3472 to 3481: nothing happens on a server, and *undefined* comes back. -/
def useEffect : React W Data := return .val .undefined

/-- `useDeferredValue`, line 3482 -/
def useDeferredValue (value initialValue : Data) : React W Data := do
  let _ ← resolveCurrentlyRenderingComponent
  return if isUndefined initialValue then value else initialValue

/-- `useTransition`, line 3486, returns *false* and a function that throws an error, and `useOptimistic`, line 3502, the value that it got and such a function. Here is the first part of it. -/
def useTransition : React W Data := do
  let _ ← resolveCurrentlyRenderingComponent
  return .val (.bool false)
def useOptimistic (passthrough : Data) : React W Data := do
  let _ ← resolveCurrentlyRenderingComponent
  return passthrough

/-- `useSyncExternalStore`, line 3497: what the third function returns -/
def useSyncExternalStore (P : Page W) (getServerSnapshot : Data) : React W Data := if isUndefined getServerSnapshot then stops else P.call getServerSnapshot []

/-- `useMemoCache`, line 3512, which the output of React Compiler calls: an Array with the Symbol `react.memo_cache_sentinel` at each place. On a server nothing is remembered there. -/
def useMemoCache (sentinel : Ref) (size : Nat) : React W Data := return .list (List.replicate size (.val (.sym sentinel)))

/-! ## A whole component -/

/-- The loop in line 4306: as long as the component has set one of its states, it runs again. So it does 25 times at most, since `dispatchAction` throws an error after that. -/
def renderAgain (P : Page W) (component props : Data) : (rounds : Nat) → (value : Data) → React W Data
  | 0, _ => stops
  | rounds + 1, value => do
    let s ← get
    if s.didScheduleRenderPhaseUpdate then
      set { s with didScheduleRenderPhaseUpdate := false, localIdCounter := 0, numberOfReRenders := s.numberOfReRenders + 1, workInProgressHook := none }
      renderAgain P component props rounds (← P.call component [props, .val .undefined])
    else return value

/-- `renderWithHooks`, line 4295: what the component returns, and whether it has used an id (line 4480) -/
def renderWithHooks (P : Page W) (place : Place) (component props : Data) : React W (Data × Bool) := do
  modify fun s => { s with component := some s.components, components := s.components + 1, place, localIdCounter := 0 }
  let value ← renderAgain P component props 30 (← P.call component [props, .val .undefined])
  resetHooksState
  return (value, (← get).localIdCounter != 0)

end

end ReactDom.Hooks
