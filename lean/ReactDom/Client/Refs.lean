import ReactDom.Client.Errors

/-!
# Refs (#42)

Nothing is said of refs yet. A fiber has `ref` from its element, which is *null* when there is none, and then there is nothing to do here.
-/

namespace ReactDom.Client

section
variable {W : Type}

/-- `useRef`, line 5853 and 5360: an object, whose `current` is in `Store.objects`. -/
def useRef (_initialValue : Val) : React W Val := stops

/-- `markRef`, line 6778: the commit has to attach or to detach a ref (512 in the flags). -/
def markRef (_current : Option Nat) (f : Nat) : React W Unit := do if (← read f).ref.isNothing then return else stops

/-- `safelyAttachRef`, line 9098, in the phase of layout effects -/
def safelyAttachRef (_P : Page W) (f : Nat) (_nearestMountedAncestor : Option Nat) : React W Unit := do if (← read f).ref.isNothing then return else stops

/-- `safelyDetachRef`, line 9141, before another one is attached, and when its element goes -/
def safelyDetachRef (_P : Page W) (f : Nat) (_nearestMountedAncestor : Option Nat) : React W Unit := do if (← read f).ref.isNothing then return else stops

/-- `updateForwardRef`, line 6425 -/
def updateForwardRef (_P : Page W) (_current : Option Nat) (_f : Nat) : React W Next := stops

end

end ReactDom.Client
