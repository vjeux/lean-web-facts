import ReactDom.Client.Contexts

/-!
# How a component runs

A component runs with the list of its hooks. In its first render each hook is a new one, and in a later render it's a copy of the one of before, one after the other. `States.lean`, `Memo.lean` and
`Effects.lean` have the hooks themselves.
-/

namespace ReactDom.Client

section
variable {W : Type}

/-! ## The list of hooks -/

/-- `currentlyRenderingFiber` -/
def renderingFiber : React W Nat := do
  match (← get).currentlyRenderingFiber with
  | some f => return f
  | none => stops

/-- `mountWorkInProgressHook`, line 4736: a new hook behind the others. What comes back is its place among them. -/
def mountWorkInProgressHook : React W Nat := do
  let f ← renderingFiber
  let i := (← read f).hooks.length
  write f fun w => { w with hooks := w.hooks ++ [{}] }
  modify ({ · with workInProgressHook := some i })
  return i

/-- The place behind a hook, and the first one when there is none yet -/
def behind : Option Nat → Nat
  | some i => i + 1
  | none => 0

/-- `updateWorkInProgressHook`, line 4749: the next hook. When the component runs for the first time in this render, that's a copy of the next one of before. With more hooks than before it's an error. -/
def updateWorkInProgressHook : React W Nat := do
  let f ← renderingFiber
  let w ← read f
  let before : List Hook ← match w.alternate with | some c => do pure (← read c).hooks | none => pure []
  let old := behind (← get).currentHook
  let i := behind (← get).workInProgressHook
  if w.hooks.length ≤ i then
    match before[old]? with
    | some hook => write f fun w => { w with hooks := w.hooks ++ [hook] }
    | none => throwReactError (if w.alternate.isNone then 467 else 310)
  modify ({ · with workInProgressHook := some i, currentHook := (before[old]?).map fun _ => old })
  return i

def readHook (i : Nat) : React W Hook := do (← read (← renderingFiber)).hooks[i]?
def writeHook (i : Nat) (change : Hook → Hook) : React W Unit := do write (← renderingFiber) fun w => { w with hooks := w.hooks.modify i change }

/-- `currentHook`: the hook of before, which the one in work is a copy of -/
def readCurrentHook : React W (Option Hook) := do
  match (← read (← renderingFiber)).alternate, (← get).currentHook with
  | some c, some i => return (← read c).hooks[i]?
  | _, _ => return none

/-- What a hook is at the moment: the first render has one function for it, and the others have another one. In a render, but outside of a component, each hook is an error, line 4618. (Outside of a render there
is no hook at all, and then it's an error of JavaScript.) -/
def dispatch {α : Type} (mount update rerender : React W α) : React W α := do
  match (← get).dispatcher with
  | .contextOnly => if overlaps (← get).executionContext 2 then throwReactError 321 else stops
  | .onMount => mount
  | .onUpdate => update
  | .onRerender => rerender

/-- `areHookInputsEqual`, line 4621, as far as the shorter list goes -/
def areHookInputsEqual (next : List Val) : Deps → Bool
  | none => false
  | some before => (next.zip before).all fun (a, b) => objectIs a b

/-- The dependencies of a hook: *undefined* and *null* are none. Of something else than an Array nothing is said. -/
def depsOf : Val → React W Deps
  | .undefined | .null => return none
  | .obj _ (.list ds) => return some ds
  | _ => stops

/-! ## A component -/

/-- `renderWithHooksAgain`, line 4673: as long as a component sets its own states it runs again, with the hooks that it has now. After 25 times more that's an error. -/
def renderWithHooksAgain (P : Page W) (f : Nat) (component : Val) (args : List Val) : (rounds : Nat) → React W Val
  | 0 => do
    modify ({ · with didScheduleRenderPhaseUpdateDuringThisPass := false })
    throwReactError 301
  | rounds + 1 => do
    modify ({ · with didScheduleRenderPhaseUpdateDuringThisPass := false, workInProgressHook := none, currentHook := none, dispatcher := .onRerender })
    write f fun w => { w with updateQueue := w.updateQueue.map fun q => { memoCache := q.memoCache.map fun (data, _) => (data, 0) } }
    let value ← P.callVal component args
    if (← get).didScheduleRenderPhaseUpdateDuringThisPass then renderWithHooksAgain P f component args rounds else return value

/-- `finishRenderingHooks`, line 4657. With less hooks than before it's an error, but not when no hook was called at all. -/
def finishRenderingHooks (current : Option Nat) : React W Unit := do
  let hasMore ← match current, (← get).currentHook with
    | some c, some i => do pure (decide (i + 1 < (← read c).hooks.length))
    | _, _ => pure false
  modify ({ · with dispatcher := .contextOnly, renderLanes := 0, currentlyRenderingFiber := none, currentHook := none, workInProgressHook := none, didScheduleRenderPhaseUpdate := false })
  if hasMore then throwReactError 300
  if let some c := current then
    if !(← get).didReceiveUpdate then if ← checkIfContextChanged c then modify ({ · with didReceiveUpdate := true })

/-- `renderWithHooks`, line 4627: what a component returns for these arguments. -/
def renderWithHooks (P : Page W) (current : Option Nat) (f : Nat) (component : Val) (args : List Val) : React W Val := do
  let hadHooks ← match current with | some c => do pure !(← read c).hooks.isEmpty | none => pure false
  write f ({ · with hooks := [], updateQueue := none, lanes := 0 })
  modify fun s => { s with renderLanes := s.entangledRenderLanes, currentlyRenderingFiber := some f, dispatcher := if hadHooks then .onUpdate else .onMount }
  let mut value ← P.callVal component args
  if (← get).didScheduleRenderPhaseUpdateDuringThisPass then value ← renderWithHooksAgain P f component args 25
  finishRenderingHooks current
  return value

/-- `bailoutHooks`, line 4712: a component has run, and nothing is another one. So its effects are those of before. -/
def bailoutHooks (current f : Nat) : React W Unit := do
  let c ← read current
  write f fun w => { w with updateQueue := c.updateQueue, flags := minus w.flags 2053 }
  let lanes := (← get).entangledRenderLanes
  write current fun c => { c with lanes := minus c.lanes lanes }

/-- `updateFunctionComponent`, line 6791 -/
def updateFunctionComponent (P : Page W) (current : Option Nat) (f : Nat) (component props : Val) : React W Next := do
  prepareToReadContext f
  let value ← renderWithHooks P current f component [props, .undefined]
  if let some c := current then
    if !(← get).didReceiveUpdate then
      bailoutHooks c f
      return .bailout
  addFlags f 1
  return .children value

end

end ReactDom.Client
