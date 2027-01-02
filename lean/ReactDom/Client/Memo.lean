import ReactDom.Client.Hooks

/-!
# What is kept from the last render (#40)

Nothing is said of `useMemo`, `useCallback`, `memo` and the cache of React Compiler yet.
-/

namespace ReactDom.Client

section
variable {W : Type}

/-- `useMemo`, line 5809 and 5454 -/
def useMemo (_P : Page W) (_nextCreate _deps : Val) : React W Val := stops

/-- `useCallback`, line 5785 and 5445 -/
def useCallback (_callback _deps : Val) : React W Val := stops

/-- `useMemoCache`, line 4811: an Array of this length, which the component writes to. It has the Symbol `react.memo_cache_sentinel` where nothing was written yet. -/
def useMemoCache (_size : Nat) : React W Val := stops

/-- `updateMemoComponent`, line 6459 (tag 14) -/
def updateMemoComponent (_P : Page W) (_current : Option Nat) (_f : Nat) : React W Next := stops

/-- `updateSimpleMemoComponent`, line 6511 (tag 15) -/
def updateSimpleMemoComponent (_P : Page W) (_current : Option Nat) (_f : Nat) : React W Next := stops

end

end ReactDom.Client
