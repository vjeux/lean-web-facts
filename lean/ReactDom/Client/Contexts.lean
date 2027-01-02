import ReactDom.Client.Lanes

/-!
# Contexts (#42)

Nothing is said of contexts yet. These are the places where React looks at them, and as long as a component can't read one, no fiber depends on one.
-/

namespace ReactDom.Client

section
variable {W : Type}

/-- `createContext`, line 437 in `react.production.js` -/
def createContext (_defaultValue : Val) : React W Val := stops

/-- `prepareToReadContext`, line 3285: a component is going to run, and has read no context. -/
def prepareToReadContext (f : Nat) : React W Unit := write f ({ · with dependencies := [] })

/-- `readContext`, line 3291, which is `useContext`, too, and `use` for a context -/
def readContext (_context : Val) : React W Val := stops

/-- `checkIfContextChanged`, line 3268: whether a context that this fiber has read has another value now -/
def checkIfContextChanged (f : Nat) : React W Bool := do if (← read f).dependencies.isEmpty then return false else stops

/-- `checkScheduledUpdateOrContext`, line 7653: whether there is something to do in a fiber itself -/
def checkScheduledUpdateOrContext (current : Nat) : React W Bool := do
  if overlaps (← read current).lanes (← get).entangledRenderLanes then return true else checkIfContextChanged current

/-- `propagateParentContextChanges`, line 3223: before a fiber is skipped, the components below it that read a changed context get the lanes of this render. -/
def propagateParentContextChanges (_current _f : Nat) : React W Unit := return

/-- `readContextDuringReconciliation`, line 3294: a context as a child is its value. -/
def readContextDuringReconciliation (_f : Nat) (_context : Val) : React W Val := stops

/-- `updateContextProvider`, line 7616 -/
def updateContextProvider (_current : Option Nat) (_f : Nat) : React W Next := stops

/-- When a provider is skipped its context has its value all the same, line 7676. -/
def pushProviderOf (_f : Nat) : React W Unit := stops

/-- `popProvider`, line 3134, when all in a provider is done -/
def popProvider (_f : Nat) : React W Unit := stops

/-- `Context.Consumer`, line 8145 -/
def updateContextConsumer (_P : Page W) (_current : Option Nat) (_f : Nat) : React W Next := stops

end

end ReactDom.Client
