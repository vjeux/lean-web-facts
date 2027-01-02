import ReactDom.Client.States

/-!
# Transitions (#46)

Nothing is said of these yet. The lanes of a transition are in `Lanes.lean` (`requestTransitionLane`, `entangleTransitionUpdate`).
-/

namespace ReactDom.Client

section
variable {W : Type}

/-- `renderRootConcurrent`, line 12586: a render that lets others work in between, when it takes too long -/
def renderRootConcurrent (_prepareFreshStack : Lanes → React W Unit) (_performUnitOfWork : Nat → React W (Option Nat)) (_lanes : Lanes) : React W Unit := stops

/-- `startTransition` of React, line 321 in `react.production.js` -/
def startTransition (_P : Page W) (_scope : Val) : React W Unit := stops

/-- `useTransition`, line 5870, 6009 and 6059: whether it's pending, and the function that begins one -/
def useTransition (_P : Page W) : React W (Val × Val) := stops
/-- `useDeferredValue`, line 5866, 6000 and 6048 -/
def useDeferredValue (_value _initialValue : Val) : React W Val := stops
/-- `useOptimistic`, line 5946, 6024 and 6074 -/
def useOptimistic (_P : Page W) (_passthrough _reducer : Val) : React W (Val × Val) := stops
/-- `useActionState`, line 5203, 5294 and 5333: the state, the function that runs the action, and whether it's pending -/
def useActionState (_P : Page W) (_action _initialState : Val) : React W (Val × Val × Val) := stops
/-- `useFormStatus`, line 5618 -/
def useFormStatus : React W Val := stops

/-- Calls of the functions that these hooks have returned: `startTransition`, line 5504, `dispatchOptimisticSetState`, line 5709, and `dispatchActionState`, line 5087 -/
def callStart (_P : Page W) (_f _q : Nat) (_callback : Val) : React W Unit := stops
def dispatchOptimisticSetState (_f _q : Nat) (_action : Val) : React W Unit := stops
def dispatchActionState (_P : Page W) (_f _q _pending _state : Nat) (_payload : Val) : React W Unit := stops

end

end ReactDom.Client
