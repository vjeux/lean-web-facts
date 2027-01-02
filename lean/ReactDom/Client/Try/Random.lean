import Facts.Syntax.Random
import ReactDom.Client.Try.Language

/-!
# Random apps

Each app has one to five components in each other, with states, elements and lists that depend on them, and some events. What else it can have are `Feature`s. The list `on` has those that
`ReactDom/Client` has a rule for, and whoever writes the rule for another one puts it there.
-/

namespace ReactDom.Client.Try

open EcmaEngine Facts.Syntax.Random

inductive Feature where
  /-- a component sets its own state while it renders, or that of the component around it -/
  | setsInRender
  | memo
  /-- `useMemo` and `useCallback` -/
  | memoHooks
  /-- `useMemoCache`, in the way in which the output of React Compiler uses it -/
  | memoCache
  /-- `useEffect`, `useLayoutEffect` and `useInsertionEffect` -/
  | effects
  | effectEvents
  /-- `useSyncExternalStore` -/
  | stores
  /-- `useImperativeHandle` -/
  | handles
  | contexts
  | refs
  | styles
  | fields
  | portals
  /-- items with the same key in a list -/
  | twins
  | activity
  /-- `onClickCapture` -/
  | capture
  /-- `event.stopPropagation()` -/
  | stops
  /-- `addEventListener` in an effect -/
  | listeners
  /-- `onMouseEnter` and its like -/
  | otherEvents
  /-- something is thrown in a render, in a handler, in an effect, or in the function that a setter gets, and there are classes that catch errors -/
  | errors
  | suspense
  | lazy
  /-- `startTransition` and `useTransition` -/
  | transitions
  | deferred
  /-- `useOptimistic` and `useActionState` -/
  | actions
  /-- a render that takes longer than the Scheduler waits -/
  | slow
  | hydration
  | ids
deriving DecidableEq, Repr

def Feature.name (f : Feature) : String := ((toString (repr f)).splitOn ".").getLast!

def features : List Feature := ((List.range 100).map Feature.ofNat).eraseDups

/-- The features that `ReactDom/Client` has a rule for, by the issue that asks for it. The comments are what is missing. -/
def on : List Feature := [
  -- #39: setsInRender

  -- #40: memo, memoHooks, memoCache

  -- #41: effects, effectEvents, stores, handles

  -- #42: contexts, refs

  -- #43: styles, fields, portals

  -- #44: activity
  .twins,
  -- #45: stops, listeners, otherEvents
  .capture,
  -- #46: errors, suspense, lazy, transitions, deferred, actions
  .slow
  -- #47: hydration, ids
]

/-! ## Values -/

/-- One of these, each as often as its weight says. -/
def pick {α : Type} [Inhabited α] (choices : List (Nat × Gen α)) : Gen α := do go (← below (max 1 (choices.map (·.1)).sum)) choices
where
  go (k : Nat) : List (Nat × Gen α) → Gen α
    | [] => return default
    | (n, g) :: rest => if k < n then g else go (k - n) rest

/-- Yes in `k` of `n` times. -/
def chance (k n : Nat) : Gen Bool := return (← below n) < k

/-- What is there at a place of an app. -/
structure Scope where
  has : Feature → Bool
  values : List Ex := []
  /-- states, each with its setter -/
  states : List (Ex × Ex) := []
  /-- functions that need no argument -/
  actions : List Ex := []
  /-- elements that are made already -/
  elements : List Ex := []
  refs : List Ex := []
  /-- what can be rendered here. A component has only those behind it, so that none is in itself. -/
  components : List String := []
deriving Inhabited

/-- `n` when the app can have this, and never otherwise -/
def Scope.if (s : Scope) (f : Feature) (n : Nat) : Nat := if s.has f then n else 0

def number (k : Nat) : Ex := .num (.ofRat k)

def someConst : Gen Ex := pick [(8, return number (← below 4)), (2, .text <$> oneOf ["", "a", "b"]), (1, oneOf [.undefined, .null, .bool true, .bool false, .num .nan, .num (.zero true)])]

def someValue (s : Scope) : Gen Ex := do
  if s.values.isEmpty || (← chance 1 4) then someConst else
  let x ← oneOf s.values
  if ← chance 1 5 then return .plus x (← someConst) else return x

def someTest (s : Scope) : Gen Ex := do
  let x ← if s.values.isEmpty then someConst else oneOf s.values
  if ← chance 3 4 then return .less x (number (1 + (← below 3))) else return .same x (← someConst)

/-! ## What handlers, effects and scripts do -/

/-- A call of a setter: with a value, with the state that is there already, or with a function. -/
def someUpdate (s : Scope) : Gen St := do
  let (x, set) ← oneOf s.states
  let to ← pick [(3, return number (← below 4)), (1, someValue s), (3, return .plus x 1), (3, return adds 1), (2, return x), (1, return fn "keep" [.give (v "x")] ["x"]),
    (s.if .errors 1, return fn "fails" [.when (.less (v "x") 1) [.throw "in an update"] [], .give (.plus (v "x") 1)] ["x"])]
  return call set [to]

partial def someAction (s : Scope) (depth : Nat := 1) : Gen St := do
  let some_ := if depth = 0 then return [← someUpdateOr s] else listOf 1 2 (someAction s (depth - 1))
  pick [(8, someUpdateOr s), (if s.actions.isEmpty then 0 else 4, return call (← oneOf s.actions)), (1, return .log (← someValue s)), (if depth = 0 then 0 else 2, return .when (← someTest s) (← some_) []),
    (if depth = 0 then 0 else 1, return .react [] .flushSync [fn "now" (← some_)]), (if depth = 0 then 0 else 1, return .react [] .render [← oneOf [.the "same", el "C0" [("a", ← someConst)], .null]]),
    (s.if .transitions 3, return .react [] .startTransition [fn "later" (← some_)]), (s.if .errors 1, return .throw "in a handler"),
    (if s.refs.isEmpty then 0 else 2, return .log (.get (← oneOf s.refs) "current"))]
where
  someUpdateOr (s : Scope) : Gen St := do if s.states.isEmpty then return .log (← someValue s) else someUpdate s

def someHandler (name : String) (s : Scope) : Gen Ex := do
  let stop ← if s.has .stops && (← chance 1 4) then pure [St.method "_" (v "event") "stopPropagation" []] else pure []
  return fn name (stop ++ (← listOf 1 3 (someAction s))) ["event"]

/-! ## Elements -/

/-- Some keys in any order, and with `twins` sometimes the same one twice -/
def someKeys (s : Scope) : Gen Ex := do
  let mut pool := ["a", "b", "c", "d", "e"]
  let mut keys := []
  for _ in [0:← oneOf [0, 1, 2, 3, 3, 4, 4, 5]] do
    let key ← oneOf pool
    keys := keys ++ [key]
    if !s.has .twins || (← chance 3 4) then pool := pool.erase key
  return .list (keys.map .text)

/-- Lists of keys for the first values of a state -/
def someLists (s : Scope) : Gen Ex := do
  let some (n, _) := s.states[← below (max 1 s.states.length)]? | return .either (← someTest s) (← someKeys s) (← someKeys s)
  return .either (.less n 1) (← someKeys s) (.either (.less n (number (2 + (← below 2)))) (← someKeys s) (← someKeys s))

mutual
partial def someTree (s : Scope) (depth : Nat) : Gen Ex := do
  let value : Gen Ex := do
    if ← chance 1 12 then oneOf [fn "child" [], .the "Fragment"] else return (← oneOf [← someValue s, ← someValue s, .text (← oneOf ["x", "y"]), .null, .bool false])
  if depth = 0 then return ← pick [(6, value), (if s.elements.isEmpty then 0 else 3, oneOf s.elements), (if s.components.isEmpty then 0 else 3, someComponentElement s 0)]
  let tree := someTree s (depth - 1)
  pick [(7, someTag s depth), (if s.components.isEmpty then 0 else 9, someComponentElement s depth), (if s.elements.isEmpty then 0 else 3, oneOf s.elements),
    (3, return .either (← someTest s) (← tree) (← tree)), (if s.states.isEmpty then 1 else 5, someList s depth), (1, return .list (← listOf 0 3 tree)), (1, value),
    (2, return el "Fragment" [] (← listOf 1 3 tree)), (1, return (el "Fragment" [] (← listOf 1 2 tree)).keyed (← someValue s)),
    (s.if .contexts 4, return el (← oneOf ["X0", "X1"]) [("value", ← someValue s)] (← listOf 1 2 tree)),
    (s.if .contexts 1, return .element (.get (.the (← oneOf ["X0", "X1"])) "Consumer") none [("children", fn "consumer" [.give (← someTree { s with values := v "c" :: s.values } (depth - 1))] ["c"])]),
    (s.if .contexts 1, return .the (← oneOf ["X0", "X1"])),
    (s.if .errors 3, return el "Catch" [("fallback", ← oneOf [.text "failed", fn "fallback" [.give (el "b" [("onClick", v "again")] [v "e"])] ["e", "again"]])] [← tree]),
    (s.if .suspense 4, return el "Suspense" [("fallback", ← someTree s 0)] (← listOf 1 2 tree)),
    (s.if .activity 3, return el "Activity" [("mode", .either (← someTest s) "visible" "hidden")] (← listOf 1 2 tree)),
    (s.if .portals 2, return .portal (← tree) (.the "Side") none), (s.if .suspense 1, return .the (← oneOf ["P0", "P1"])), (s.if .fields 3, someField s)]
/-- An element of the DOM, with something to see in each of its attributes. -/
partial def someTag (s : Scope) (depth : Nat) : Gen Ex := do
  let tag ← oneOf ["p", "div", "b", "i", "ul"]
  let mut ps : List (String × Ex) := []
  if ← chance 1 4 then ps := [(← oneOf ["title", "className", "hidden", "id"], ← if ← chance 1 8 then pure (.the "Fragment") else someValue s)]
  if ← if s.states.isEmpty then chance 1 5 else chance 2 3 then ps := ps ++ [("onClick", ← someHandler "click" s)]
  if s.has .capture && (← chance 1 4) then ps := ps ++ [("onClickCapture", ← someHandler "capture" s)]
  if s.has .otherEvents && (← chance 1 3) then ps := ps ++ [(← oneOf ["onMouseEnter", "onMouseLeave", "onFocus", "onMouseDown"], ← someHandler "other" s)]
  if s.has .styles && (← chance 1 3) then ps := ps ++ [("style", .object [(← oneOf ["color", "width", "opacity"], ← someValue s), ("height", ← someConst)])]
  if s.has .refs && (← chance 1 3) then ps := ps ++ [("ref", ← someRef s)]
  return el tag ps (← listOf 0 3 (someTree s (depth - 1)))
partial def someRef (s : Scope) : Gen Ex := do
  if !s.refs.isEmpty && (← chance 2 3) then oneOf s.refs else return fn "ref" (.log "ref" :: if ← flag then [] else [.give (fn "gone" [.log "gone"])]) ["node"]
partial def someComponentElement (s : Scope) (depth : Nat) : Gen Ex := do
  let name ← oneOf s.components
  if ← chance 1 20 then return .jsx (.the name) none (.the "config")
  let mut ps : List (String × Ex) := []
  if ← chance 3 4 then ps := [("a", ← someValue s)]
  if ← chance 1 2 then ps := ps ++ [("f", ← if s.actions.isEmpty || (← flag) then someHandler "f" s else oneOf s.actions)]
  if !s.states.isEmpty && (← chance 1 4) then ps := ps ++ [("set", (← oneOf s.states).2)]
  if s.has .handles && (← chance 1 2) then ps := ps ++ [("ref", ← someRef s)]
  let children ← if 0 < depth && (← chance 1 2) then listOf 1 2 (someTree s (depth - 1)) else pure []
  let e := el name ps children
  if ← chance 1 8 then return e.keyed (← someValue s) else return e
/-- A list with keys that change with a state. -/
partial def someList (s : Scope) (depth : Nat) : Gen Ex := do
  let inner := { s with values := v "k" :: s.values }
  let item ← if !s.components.isEmpty && (← chance 2 3) then someComponentElement inner 0 else if ← flag then pure (el "li" [] [v "k"]) else someTag inner (min 1 (depth - 1))
  return .each (← someLists s) "k" (item.keyed (v "k"))
partial def someField (s : Scope) : Gen Ex := do
  let typed := Ex.get (.get (v "event") "target") "value"
  let change := fn "change" [if let some (_, set) := s.states.head? then call set [typed] else .log typed] ["event"]
  pick [(3, return el "input" [("value", ← someValue s), ("onChange", change)]), (1, return el "input" [("defaultValue", ← someValue s)]),
    (1, return el "textarea" [("value", ← someValue s), ("onChange", change)]),
    (1, return el "input" [("type", "checkbox"), ("checked", ← someTest s), ("onChange", change)]),
    (1, return el "select" [("value", ← someValue s), ("onChange", change)] [el "option" [("value", 1)] ["one"], el "option" [("value", 2)] ["two"]])]
end

/-! ## Components -/

def someDeps (s : Scope) : Gen (List Ex) := do pick [(1, return []), (1, return [.list []]), (3, return [.list (← listOf 1 2 (someValue s))])]

/-- An effect, which sets a state only a few times. -/
def someEffect (s : Scope) (i : Nat) : Gen (List St) := do
  let api ← oneOf [Api.useEffect, .useEffect, .useLayoutEffect, .useInsertionEffect]
  let sets ← if s.states.isEmpty || (← flag) then pure [] else do
    let (x, set) ← oneOf s.states
    pure [St.when (.less x (number (1 + (← below 3)))) [call set [← oneOf [.plus x 1, adds 1, 2]]] []]
  let fails ← if s.has .errors && (← chance 1 6) then pure [St.when (← someTest s) [.throw "in an effect"] []] else pure []
  let listens := if s.has .listeners then s.refs.head?.map fun r => St.method "_" (.get r "current") "addEventListener" ["click", fn "listener" [.log "listener"] ["event"]] else none
  let after ← if ← flag then pure [St.give (fn "cleanup" ([.log (.plus s!"clean {i} " (← someValue s))] ++ (if s.has .errors && (← chance 1 8) then [.throw "in a cleanup"] else [])))] else pure []
  return [.react [] api (fn "effect" ([.log (.plus s!"effect {i} " (← someValue s))] ++ sets ++ fails ++ (if ← chance 1 3 then listens.toList else []) ++ after) :: (← someDeps s))]

/-- A hook with the number `i`, and what is there behind it. -/
def someHook (s : Scope) (i : Nat) : Gen (List St × Scope) := do
  let x (name : String) := s!"{name}{i}"
  let state (api : Api) (args : List Ex) : List St × Scope := ([.react [x "n", x "set"] api args], { s with values := v (x "n") :: s.values, states := (v (x "n"), v (x "set")) :: s.states })
  let value (name : String) (body : List St) : List St × Scope := (body, { s with values := v (x name) :: s.values })
  let reduce : Gen Ex := return fn "reduce" [.give (.either (.less (v "x") 3) (.plus (v "x") (v "action")) (← someValue s))] ["x", "action"]
  let subscribe := fn "subscribe" [.put "tell" (v "tell"), .give (fn "leave" [.put "tell" .undefined])] ["tell"]
  pick [
    (8, return state .useState [← if ← chance 1 6 then pure (fn "init" [.give (← someValue s)]) else someValue s]),
    (2, return state .useReducer ([← reduce, ← someValue s] ++ if ← chance 1 4 then [fn "init" [.give (v "x")] ["x"]] else [])),
    (if s.components.isEmpty then 0 else 1, return ([.react [x "e", x "setE"] .useState [← someComponentElement s 0]], { s with elements := v (x "e") :: s.elements })),
    (s.if .memoHooks 4, return value "m" [.react [x "m"] .useMemo (fn "make" [.give (← someValue s)] :: (← someDeps s))]),
    (s.if .memoHooks 2, return ([.react [x "k"] .useMemo (fn "make" [.give (← someTree s 1)] :: (← someDeps s))], { s with elements := v (x "k") :: s.elements })),
    (s.if .memoHooks 2, return ([.react [x "h"] .useCallback ((← someHandler "kept" s) :: (← someDeps s))], { s with actions := v (x "h") :: s.actions })),
    (s.if .memoCache 5, do
      let (key, c) := (← someValue s, v (x "c"))
      let body := [.react [x "c"] .useMemoCache [2], .when (.same (.get c "0") key) [] [.set c "0" key, .set c "1" (← someTree s 1)], .const (x "t") (.get c "1")]
      return (body, { s with elements := v (x "t") :: s.elements })),
    (s.if .effects 7, return (← someEffect s i, s)),
    (s.if .effectEvents 4, do
      let event := fn "event" (← listOf 1 2 (someAction s))
      return ([.react [x "on"] .useEffectEvent [event], .react [] .useEffect [fn "effect" [call (v (x "on"))], .list []]], { s with actions := v (x "on") :: s.actions })),
    (s.if .stores 4, return value "s" [.react [x "s"] .useSyncExternalStore [subscribe, fn "snapshot" [.give (.global "store")]]]),
    (s.if .handles 3, return ([.react [] .useImperativeHandle ([prop "ref", fn "handle" [.give (.object [("value", ← someValue s)])]] ++ (← someDeps s))], s)),
    (s.if .contexts 5, return value "x" [.react [x "x"] (← oneOf [.useContext, .use]) [.the (← oneOf ["X0", "X1"])]]),
    (s.if .refs 4, return ([.react [x "r"] .useRef [← someValue s]], { s with refs := v (x "r") :: s.refs })),
    (s.if .suspense 3, return value "p" [.react [x "p"] .use [.the (← oneOf ["P0", "P1"])]]),
    (s.if .transitions 2, return value "busy" [.react [x "busy", x "start"] .useTransition [], .put "start" (v (x "start"))]),
    (s.if .deferred 4, return value "d" [.react [x "d"] .useDeferredValue ((← someValue s) :: (← if ← chance 1 3 then pure [← someConst] else pure []))]),
    (s.if .actions 3, return state .useOptimistic ((← someValue s) :: (← if ← flag then pure [fn "merge" [.give (.plus (v "x") (v "y"))] ["x", "y"]] else pure []))),
    (s.if .actions 3, do
      let run := fn "run" [.give (← if s.has .suspense && (← flag) then oneOf [Ex.the "P0", .the "P1"] else pure (Ex.plus (v "x") (v "y")))] ["x", "y"]
      return ([.react [x "n", x "set", x "busy"] .useActionState [run, ← someValue s]], { s with values := v (x "n") :: v (x "busy") :: s.values, states := (v (x "n"), v (x "set")) :: s.states })),
    (s.if .ids 3, return value "id" [.react [x "id"] .useId []])]

/-- A component, which puts some of its setters into variables outside, for a script. The first one gets a value only. -/
def someComponent (has : Feature → Bool) (i : Nat) (components : List String) : Gen (String × Thing) := do
  let mut s : Scope := { has, components, values := [prop "a"] }
  if 0 < i then s := { s with states := [(prop "a", prop "set")], actions := [prop "f"], elements := [prop "children"] }
  let mut body := []
  for j in [0:1 + (← below 3)] do
    let (statements, more) ← someHook s j
    body := body ++ statements
    s := more
  for (_, set) in s.states do if ← chance 1 3 then body := body ++ [.put s!"out{← below 3}" set]
  if has .setsInRender && (← chance 1 4) then
    let (x, set) ← oneOf s.states
    body := body ++ [.when (.less x (number (1 + (← below 3)))) [call set [← oneOf [.plus x 1, adds 1]]] []]
  if has .errors && (← chance 1 4) then body := body ++ [.when (← someTest s) [.throw (← someValue s)] []]
  if has .slow && (← chance 1 3) then body := body ++ [.spend 6]
  -- most components have another one in them, and something that tells about their states
  let tree ← if components.isEmpty || (← chance 1 4) then someTree s 3 else do
    let click ← if ← chance 2 3 then pure [("onClick", ← someHandler "click" s)] else pure []
    pure (el (← oneOf ["p", "div"]) click [← someValue s, ← if ← flag then someComponentElement s 2 else someList s 2, ← someTree s 2])
  return component s!"C{i}" (body ++ [.give tree])

/-! ## Events -/

/-- What a script does from outside: it sets states by the setters that components have put there. -/
def someScript (has : Feature → Bool) : Gen (List St) := do
  let s : Scope := { has, states := (List.range 3).map fun i => (number 1, .global s!"out{i}") }
  let calls ← listOf 1 2 (someUpdate s)
  pick [(6, return calls), (2, return [.react [] .flushSync [fn "now" calls]]), (if has .transitions then 6 else 0, return [.react [] .startTransition [fn "later" calls]]),
    (if has .transitions then 2 else 0, return [call (.global "start") [fn "later" calls]]),
    (if has .stores then 5 else 0, return [.put "store" (← someConst), call (.global "tell")])]

def someEvents (has : Feature → Bool) (root : Gen Ex) : Gen (List Event) := do
  let e ← root
  let first ← if has .hydration && (← chance 3 4) then pure [Event.hydrate e (.of (← if ← chance 3 4 then pure e else root)), .task, .task]
    else if ← flag then pure [.render true e] else pure [.render false e, .task, .task]
  let others ← listOf 2 9 (pick [
    (10, return [Event.click (← below 8)]), (1, return [.click (← below 8) true]), (3, return [.outside (← someScript has)]), (4, return [.outside (← someScript has), .task]),
    (3, return [.task]), (1, return [.task, .task]),
    (1, return [.render true (← root)]), (2, return [.render false (← root), .task]), (if ← chance 1 4 then 1 else 0, return [.unmount]),
    (if has .suspense || has .lazy then 5 else 0, return [.settle (.the (← oneOf ["P0", "P1"])) (← chance 3 4) (← someConst)]),
    (if has .lazy then 4 else 0, return [.settle (.the "PL") true (.object [("default", .the "C1")])]),
    (if has .suspense || has .transitions then 3 else 0, return [.time (← oneOf [100, 300, 6000]), .task]),
    (if has .otherEvents then 6 else 0, return [.fire (← below 8) (← oneOf ["mouseover", "mouseout", "focusin", "mousedown"]) true (← oneOf [none, some 0, some 1])]),
    (if has .fields then 6 else 0, return [.input (← below 8) (← oneOf ["1", "2", "ab", ""])])])
  return first ++ others.flatten

def someApp (has : Feature → Bool) : Gen App := do
  let count := 1 + (← pick [(1, return 0), (3, return 1), (3, return 2), (2, return 3), (1, return 4)])
  let name (i : Nat) := s!"C{i}"
  -- each component has those behind it, and also in another form when the app has that
  let behind (i : Nat) : List String := ((List.range count).filter (i < ·)).flatMap fun j => [name j] ++ (if has .memo then [s!"K{j}"] else []) ++ (if has .lazy && j == 1 then ["L1"] else [])
  let components ← (List.range count).mapM fun i => someComponent has i (behind i)
  let kept ← if !has .memo then pure [] else (List.range count).mapM fun j => return (s!"K{j}", Thing.memo (.the (name j))
    (if ← chance 1 4 then some (fn "compare" [.give (.same (.get (v "x") "a") (.get (v "y") "a"))] ["x", "y"]) else none))
  let things : List (String × Thing) := (if has .contexts then [("X0", .context "default"), ("X1", .context 0)] else []) ++
    (if has .suspense || has .lazy then [("P0", .promise), ("P1", .promise), ("PL", .promise)] else []) ++ (if has .errors then [("Catch", .boundary)] else []) ++
    (if has .portals then [("Side", .node "section")] else []) ++ components ++ kept ++
    (if has .lazy then [("L1", .lazy (fn "load" [.give (.the "PL")]))] else []) ++ [("same", .value (el (name (count - 1)) [("a", 1)])),
      -- properties for `jsx`. With a `key` in them the element gets a new object each time.
      ("config", .value (.object ((← oneOf [[], [("key", Ex.undefined)], [("key", .text "k")]]) ++ [("a", 1)])))]
  let root : Gen Ex := pick [(16, return el "C0" [("a", ← someConst)]), (2, return .the "same"), (1, return el (name (count - 1)) []), (2, return .list [el "C0", .the "same"]), (1, return .null)]
  return { things, events := ← someEvents has root }

/-! ## The language by itself -/

/-- Any expression, also one that makes no sense on a page -/
partial def someExpression (depth : Nat) : Gen Ex := do
  let leaves : List Ex := [.undefined, .null, .bool true, .bool false, 0, 2, .num .nan, .num (.zero true), "", "a", "b", .the "Fragment", .the "Suspense", .the "Catch", .the "f", .the "none", v "x", .global "y", fn "g" []]
  if depth = 0 then return ← oneOf leaves
  let e := someExpression (depth - 1)
  let (list, properties) := ((return .list (← listOf 0 3 e) : Gen Ex), listOf 0 3 (return (← someName, ← e)))
  let key ← pick [(3, return none), (2, return some (.text (← oneOf ["a", "b"]))), (1, some <$> e)]
  let object : Gen Ex := pick [(2, return .object (← properties)), (1, return .element (← e) key (← properties)), (1, return .jsx (← e) key (.object (← properties)))]
  pick [(1, e), (3, list), (7, object), (1, return .jsx (← e) key (← e)), (2, return .get (← list) (← oneOf ["0", "1", "2", "length", "01", "a"])), (4, return .get (← object) (← someName)), (1, return .get (← e) (← someName)),
    (1, return .plus (← e) (← e)), (1, return .less (← e) (← e)), (1, return .same (← e) (← e)), (1, return .either (← e) (← e) (← e)), (2, return .each (← list) "x" (← e)), (1, return .each (← e) "x" (← e))]
where
  /-- mostly one that any object can have, and sometimes one that means something to JavaScript -/
  someName : Gen String := do
    if ← chance 7 8 then oneOf ["a", "b", "key", "ref", "type", "props", "children", "then", "nativeEvent", "a:1,b", "ä\""] else oneOf ["0", "1", "01", "length", "constructor", "toString", "__proto__"]

/-- What a script does by which nothing is rendered, to hold the language itself against JavaScript (`Core.script`). It sets no property of an object that JavaScript has for all apps, such as `({}).constructor`. -/
def someScriptAlone : Gen (List St) := do
  let e := someExpression (← below 3)
  let own : Gen Ex := oneOf [.undefined, .null, .bool true, 2, "a", .the "Suspense", .the "f", .list [], .object []]
  let before ← listOf 0 2 (pick [(2, return .const "x" (← e)), (1, return .put "y" (← e)), (1, return .set (← own) (← someExpression.someName) (← e)), (2, return .call "x" (← e) (← listOf 0 2 e)),
    (1, return .method "x" (← e) (← someExpression.someName) [← e]), (1, return .when (← e) [.log (← e)] [])])
  return before ++ [.log (← e)]

/-- The same for a handler of a click (`Core.handled`). The event, its nodes, a setter, properties and portals go through it. -/
def someHandledScript : Gen (List St) := do
  let node := Ex.get (v "e") (← oneOf ["target", "currentTarget"])
  let portal := Ex.portal (← someExpression (← below 2)) node (← oneOf ([none, some .null, some .undefined, some "k", some 1, some (v "x")] : List (Option Ex)))
  let value : Gen Ex := oneOf [v "e", node, .get (v "e") "type", v "set", v "props", prop "children", v "n", portal, portal]
  return [.const "x" (← value), .put "y" (← value)] ++ (← someScriptAlone) ++ [.log (.list [v "x", .global "y"])]

end ReactDom.Client.Try
