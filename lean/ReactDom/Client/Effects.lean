import ReactDom.Client.Errors

/-!
# Effects (#41)

Nothing is said of effects yet. As long as no hook makes one, no component has an effect, and the phases of a commit that look for them find nothing.
-/

namespace ReactDom.Client

section
variable {W : Type}

/-! ## The hooks -/

/-- `useEffect`, line 5389 and 5392 -/
def useEffect (_create _deps : Val) : React W Unit := stops
/-- `useLayoutEffect`, line 5803 and 5420 -/
def useLayoutEffect (_create _deps : Val) : React W Unit := stops
/-- `useInsertionEffect`, line 5806 and 5417 -/
def useInsertionEffect (_create _deps : Val) : React W Unit := stops
/-- `useImperativeHandle`, line 5794 and 5440 -/
def useImperativeHandle (_ref _create _deps : Val) : React W Unit := stops
/-- `useEffectEvent`, line 5973 and 5409 -/
def useEffectEvent (_callback : Val) : React W Val := stops
/-- `useSyncExternalStore`, line 5882 and 4980 -/
def useSyncExternalStore (_P : Page W) (_subscribe _getSnapshot _getServerSnapshot : Val) : React W Val := stops

/-! ## In a commit -/

/-- The effects of a component, when it has some. -/
def hasEffects (f : Nat) : React W Bool := return !((← read f).updateQueue.map (·.effects)).all List.isEmpty

/-- `commitHookEffectListUnmount`, line 9033: what the effects with these flags have returned is called. 3 and 5 are those of `useInsertionEffect` and `useLayoutEffect` that run again, 9 those of `useEffect`,
and 2, 4 and 8 all of a component that goes. -/
def commitHookEffectListUnmount (_P : Page W) (_flags f : Nat) (_nearestMountedAncestor : Option Nat) : React W Unit := do if ← hasEffects f then stops

/-- `commitHookEffectListMount`, line 9011: the effects with these flags run. -/
def commitHookEffectListMount (_P : Page W) (_flags f : Nat) : React W Unit := do if ← hasEffects f then stops

/-- Line 10505: what `useEffectEvent` has returned gets the function of the last render. -/
def commitEvents (f : Nat) : React W Unit := do if ((← read f).updateQueue.map (·.events)).all List.isEmpty then return else stops

/-- `isRenderConsistentWithExternalStores`, line 12346, behind a render that has let others work in between -/
def isRenderConsistentWithExternalStores (_P : Page W) (_finishedWork : Nat) : React W Bool := stops

/-! ## Functions that React has made -/

/-- A call of what `useEffectEvent` has returned, line 5977 -/
def callEffectEvent (_P : Page W) (_ref : Nat) (_args : List Val) : React W Val := stops

/-- What a store calls when it has changed, line 5037 -/
def storeChanged (_P : Page W) (_fiber _inst : Nat) : React W Unit := stops

end

end ReactDom.Client
