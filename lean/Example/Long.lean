import EcmaEngine.KernelProgram
import Facts.Cases
import Facts.Evaluate
import Facts.Given

/-!
A text that is as long as it can be, and one code unit more (spec 028 DEC-3). Nothing is known of the text but that the engine can have it. So a run asks how long it is, and whether one
more fits. Where it does, the new text is no longer than the engine allows, so the next one can be asked about in the same way. Where it doesn't, the run comes to the engine's limit.
-/

namespace Example.Long

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := EcmaEngine.model .v8

instance : DecidableEq (Value Js) := inferInstanceAs (DecidableEq (Val EcmaEngine.sorts))

def limit : Nat := Js.limits.stringLength

/-- The Symbol 7 is some String that the engine can have. -/
def atFirst : Knowledge Js.toSorts := Given.ofFree [(7, .string limit)]

/-- That String, and one code unit more. -/
def parts : List (Value Js) := [.sym 7, .str (Js.strLit u%"x")]

/-- What a run has to know before it can put them together. -/
def lacks (K : Knowledge Js.toSorts) : Option (Op × List (Value Js)) :=
  match K.ofTexts Js.empty .stringConcat parts with
  | .ok _ => none
  | .error q => q

/-- The same, with a term for what it lacks. -/
def withTerm (ref : Nat) (K : Knowledge Js.toSorts) : Knowledge Js.toSorts :=
  match lacks K with
  | some (op, args) => match K.shapeOfTerm op args with
    | some shape => K.also ⟨ref, op, args, shape⟩
    | none => K
  | none => K

/-- The same, with an answer to what it asks. -/
def withAnswer (b : Bool) (K : Knowledge Js.toSorts) : Knowledge Js.toSorts :=
  match lacks K with
  | some (op, args) => K.assume op args b
  | none => K

/-- What the primitive comes to. -/
def comes (K : Knowledge Js.toSorts) : Res Js (Value Js) := K.runPrim .stringConcat ⟨es2026, [], [], 0⟩ (.ok parts Js.empty)

-- It needs the length of the text, and how many code units there are with one more.
#guard lacks atFirst == some (.length, [.sym 7])
#guard lacks (withTerm 8 atFirst) == some (.sum, [mark 8, .math (.int 1)])

/-- What is known with a term for each of these. -/
def counted : Knowledge Js.toSorts := withTerm 9 (withTerm 8 atFirst)

-- Then it asks whether the text is shorter than the longest one.
#guard lacks counted == some (.less, [mark 8, .math (.int limit)])

/-- What is known where one more fits. -/
def fits : Knowledge Js.toSorts := withTerm 10 (withAnswer true counted)

-- There the new text is a term, and no longer than the engine allows, although both parts could be one more.
#guard fits.shape 10 == some (.string limit)
#guard match comes fits with | .ok v _ => v == .sym 10 | .fail _ _ => false
#guard Op.concat.shape [.string limit, .string 1] == some (.string (limit + 1))

-- Where it doesn't fit, the run comes to the limit, which a program can see as an error.
#guard match comes (withAnswer false counted) with | .fail why _ => why == .limit n%"String length" | .ok _ _ => false

-- Nothing is said as long as nobody knows.
#guard match comes atFirst with | .fail why _ => why == unknownFault | .ok _ _ => false

end Example.Long
