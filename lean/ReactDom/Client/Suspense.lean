import ReactDom.Client.Hooks

/-!
# What waits for a promise, and what is hidden (#46, and `Activity` in #44)

Nothing is said of these yet.
-/

namespace ReactDom.Client

section
variable {W : Type}

/-- `new Promise(…)`, and what happens when it's resolved or rejected with a value -/
def newPromise : React W Val := stops
def settle (_promise : Val) (_isGood : Bool) (_value : Val) : React W Unit := stops

/-- `use`, line 4803, for a promise -/
def useThenable (_promise : Val) : React W Val := stops

/-- A promise or something lazy as a child, line 3757 and 3774: what it's there for. -/
def unwrapChild (_P : Page W) (_child : Val) : React W Val := stops

/-- `performWorkOnRoot`, line 12081 and 12151 to 12235, for a render that isn't complete (0, 1, 3, 4 or 6 in `exitStatus`), or that is for something that has waited: whether it comes to the page, and when -/
def finishSuspendedRender (_lanes : Lanes) (_completeRoot : React W Unit) : React W Unit := stops

/-- `pingSuspendedRoot`, line 13335, and `resolveRetryWakeable`, line 13368: a promise is settled, and the root is rendered once more. -/
def pingSuspendedRoot (_promise : Nat) (_lanes : Lanes) : React W Unit := stops
def resolveRetryWakeable (_fiber _promise : Nat) : React W Unit := stops

/-- What waits for a time in `setTimeout`, line 12196: commits that are held back. As long as no render waits there is none. -/
def runTimers (_P : Page W) : React W Unit := return

/-- `updateSuspenseComponent`, line 7136 (tag 13) -/
def updateSuspenseComponent (_current : Option Nat) (_f : Nat) : React W Next := stops
/-- `updateOffscreenComponent`, line 6544 (tag 22) -/
def updateOffscreenComponent (_current : Option Nat) (_f : Nat) : React W Next := stops
/-- `updateActivityComponent`, line 6671 (tag 31) -/
def updateActivityComponent (_current : Option Nat) (_f : Nat) : React W Next := stops
/-- `beginWork` for something lazy, line 7794 (tag 16) -/
def mountLazyComponent (_P : Page W) (_current : Option Nat) (_f : Nat) : React W Next := stops

/-- `attemptEarlyBailoutIfNoScheduledUpdate`, line 7683 to 7762, for these tags, when there is nothing to do for them by themselves -/
def skipSuspense (_current _f : Nat) : React W Next := stops

/-- `completeWork`, line 8621 to 8869, for these tags. A fiber comes back when it has to begin once more. -/
def completeSuspense (_current : Option Nat) (_f : Nat) : React W (Option Nat) := stops

/-- `commitMutationEffectsOnFiber`, line 10796 to 10859, for these tags: what is in them is hidden or shown. `below` is what is done for every fiber. -/
def commitSuspenseMutation (_P : Page W) (_f : Nat) (_below : React W Unit) : React W Unit := stops

/-- `commitLayoutEffectOnFiber`, line 10057, `commitPassiveMountOnFiber`, line 11524, and `commitPassiveUnmountOnFiber`, line 11864, for what can be hidden. `below` goes on with what is in it. -/
def commitOffscreenLayout (_P : Page W) (_f : Nat) (_below : React W Unit) : React W Unit := stops
def commitOffscreenPassiveMount (_P : Page W) (_f : Nat) (_below : React W Unit) : React W Unit := stops
def commitOffscreenPassiveUnmount (_P : Page W) (_f : Nat) (_below : React W Unit) : React W Unit := stops

/-- `commitDeletionEffectsOnFiber`, line 10357, for what can be hidden: what is hidden has no layout effects and no refs any more. -/
def commitOffscreenDeletion (_f : Nat) (_below : React W Unit) : React W Unit := stops

end

end ReactDom.Client
