import EcmaEngine.KernelProgram
import Facts.Ground
import Facts.Step

/-!
Two functions do the same, but one is the text of the other after a tool has changed it. So they have other code. That is one object here, which keeps its code to itself: nothing is said of
[[ECMAScriptCode]], [[Environment]] and the like. A step that looks at something else goes on, and what it does is so for both. One that looks at the code is refused (spec 025 FR2).
-/

namespace Example.Secret

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := EcmaEngine.model .v8

/-- A function object. What is in the two fields of its code makes no difference to anything here. -/
def function (code : Value Js) : Ref × Js.Store :=
  Js.alloc Js.empty n%"Object" [(n%"Strict", .bool true), (n%"ECMAScriptCode", code), (n%"Extensible", .bool true), (n%"Prototype", .null)]

/-- The function, and nothing of its code is known. -/
def one : Ref × Js.Store := function .undefined

/-- It keeps its secret fields to itself. -/
def secrets : Knowledge Js.toSorts := { Knowledge.nothing with secret := some (Nat.beq · one.1) }

/-- What an algorithm returns in a run of which this is known. There is none where the run is refused. -/
def returned (K : Knowledge Js.toSorts) (alg : AlgId) (args : List (Value Js)) : Option (Value Js) :=
  match activate es2026 alg args one.2 with
  | .ok (frame, σ) => go 100 ⟨[frame], [], 0, σ, (), 0⟩
  | .error _ => none
where
  go : Nat → Config Js host → Option (Value Js)
    | 0, _ => none
    | n + 1, c => match K.step es2026 host c with
      | .next c => go n c
      | .done v _ => some v
      | _ => none

/-- Whether a run goes on to its end. -/
def goesOn (K : Knowledge Js.toSorts) (alg : AlgId) (args : List (Value Js)) : Bool := (returned K alg args).isSome

/-- The name of a property. -/
def name : Value Js := .str (Js.strLit u%"name")

-- Its properties and its other fields can be looked at, and it can get a property.
#guard goesOn secrets n%"IsExtensible" [.obj one.1]
#guard goesOn secrets n%"OrdinaryGetOwnProperty" [.obj one.1, name]
#guard goesOn secrets n%"CreateDataProperty" [.obj one.1, name, .bool true]

/-- Whether an expression about the function has a value. -/
def known (K : Knowledge Js.toSorts) (e : Exp) : Bool := match K.eval ⟨es2026, [], [], 0⟩ #[.obj one.1] e one.2 with
  | .ok _ _ => true
  | .fail _ _ => false

-- Its code can't be looked at, and neither can anybody ask whether it has any.
#guard known secrets (.field (.var 0) n%"Strict")
#guard !known secrets (.field (.var 0) n%"ECMAScriptCode")
#guard known .nothing (.field (.var 0) n%"ECMAScriptCode")

def tested (K : Knowledge Js.toSorts) (t : Test) : Bool := match K.test ⟨es2026, [], [], 0⟩ #[.obj one.1] t one.2 with
  | .ok _ _ => true
  | .fail _ _ => false

#guard tested secrets (.hasSlot (.var 0) n%"Strict")
#guard !tested secrets (.hasSlot (.var 0) n%"ECMAScriptCode")
#guard tested .nothing (.hasSlot (.var 0) n%"ECMAScriptCode")

/-! Nobody writes what a cell keeps to itself either. One run has something else there than the other one, and a step that is the same in both can't know what it would have to write. -/

/-- An execution context of a call of the function. Its variables are its own business, too. -/
def context : Ref × Js.Store := Js.alloc one.2 n%"execution context" [(n%"Function", .obj one.1), (n%"Realm", .null), (n%"LexicalEnvironment", .null)]

/-- The function and the context keep their secret fields to themselves. -/
def both : Knowledge Js.toSorts := { Knowledge.nothing with secret := some fun r => Nat.beq r one.1 || Nat.beq r context.1 }

/-- Whether a component of the context can be written. -/
def writes (K : Knowledge Js.toSorts) (component : Name) : Bool := match K.act .setComponent ⟨es2026, [], [], 0⟩ [.record context.1, .enum component, .undefined] context.2 [] with
  | .ok _ _ => true
  | .fail _ _ => false

#guard writes both n%"Realm" && !writes both n%"LexicalEnvironment"
#guard writes .nothing n%"LexicalEnvironment"

/-- Whether an assignment to a field goes on. -/
def assigns (K : Knowledge Js.toSorts) (field : Name) : Bool := match K.onlyTold field (.ok [.record context.1, .undefined] context.2) with
  | .ok _ _ => true
  | .fail _ _ => false

#guard assigns both n%"Realm" && !assigns both n%"LexicalEnvironment"
#guard assigns .nothing n%"LexicalEnvironment"

/-- The filling for that: nothing else is unknown. -/
def filling : Filling sorts := { addr := id, addr_inj := .inl, unknown := fun _ => none, secret := (Nat.beq · one.1) }

theorem filling_knows : filling.Knows (M := Js) secrets where
  known _ _ := rfl
  has _ _ h := by cases h
  made _ _ _ _ h := by cases h
  marks _ := rfl
  secret _ h := h

/-- Whatever code the function has, its store is the one of the runs above. So what goes on there goes on alike for both functions (`step_goes`). -/
theorem filled (code : Val sorts) (h : Exact.Filled filling one.2 one.2) : Exact.Filled filling one.2 (one.2.setField one.1 n%"ECMAScriptCode" code) :=
  h.setSecretRight (r := one.1) (f := n%"ECMAScriptCode") (Nat.beq_refl _) rfl code rfl

end Example.Secret
