import ReactDom.Client.Hooks

/-!
# What happens to something that is thrown (#46)

Nothing is said of a page after an error yet.
-/

namespace ReactDom.Client

section
variable {W : Type}

/-- `handleThrow`, line 12455, and `throwAndUnwindWorkLoop`, line 12755: something was thrown while this fiber was rendered. What comes back is the fiber with which the render goes on. -/
def handleThrow (_P : Page W) (_f : Nat) (_thrown : Thrown) : React W (Option Nat) := stops

/-- `unwindUnitOfWork`, line 12844: a fiber with something that was thrown in it, and those around it, up to one that can show something else. What comes back is the fiber with which the render goes on. -/
def unwindUnitOfWork (_f : Nat) : React W (Option Nat) := stops

/-- `performWorkOnRoot`, line 12096, after an error (2 in `exitStatus`): the root is rendered once more at once, in all lanes but those of what is hidden. What comes back are the lanes of that render. -/
def recoverFromConcurrentError (_renderRootSync : Lanes → React W Unit) (_lanes : Lanes) : React W Lanes := stops

/-- `captureCommitPhaseError`, line 13280: something was thrown in an effect or in a ref of this fiber. -/
def captureCommitPhaseError (_P : Page W) (_f : Nat) (_nearestMountedAncestor : Option Nat) (_thrown : Thrown) : React W Unit := stops

/-- `reportGlobalError`, line 2519: something was thrown in a handler. -/
def reportGlobalError (_P : Page W) (_thrown : Thrown) : React W Unit := stops

/-- `updateClassComponent`, line 6846, for a class that catches errors -/
def updateClassComponent (_P : Page W) (_current : Option Nat) (_f : Nat) : React W Next := stops

/-- `commitCallbacks`, line 4506, in the phase of layout effects: the root and the classes that have caught an error say so (64 in the flags). -/
def commitCallbacks (_P : Page W) (_f : Nat) : React W Unit := stops

/-- `setState` of such a class -/
def setCaught (_f : Nat) (_caught : Val) : React W Unit := stops

end

end ReactDom.Client
