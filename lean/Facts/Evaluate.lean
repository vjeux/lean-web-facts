import Facts.Carried
import Facts.Concat
import Facts.Conditions
import Facts.Joining
import Facts.Lengths
import Facts.Parsing
import Facts.Trimming

/-!
# Expressions with unknowns

`Knowledge.eval` gives what an expression of lean-web's machine gives, when some values are not known. It computes as the machine does, with the machine's own
functions, as long as no unknown is looked into. Where one is, it asks what is known of it, and refuses when that isn't enough (spec 025 FR2). What it gives is right
for all values that the unknowns can have, and wherever the cells of the store are (`eval_alike`).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model}

/-! ## What is asked of unknowns -/

/-- The result, when it is no unknown. -/
def Knowledge.only (K : Knowledge M.toSorts) : Res M (Value M) → Res M (Value M)
  | .ok v σ => match K.of v with
    | none => .ok v σ
    | some _ => .fail unknownFault σ
  | r => r

/-- A field of what an evaluation gives, when the store says what it is. -/
def Knowledge.getField (K : Knowledge M.toSorts) (E : Env M) (f : Name) : Res M (Value M) → Res M (Value M)
  | .ok v σ => match K.tellsAt f v with
    | true => Machine.getField E f (.ok v σ)
    | false => .fail unknownFault σ
  | r => Machine.getField E f r

/-- The result, or the Number, the String or the integer that it is known to be. -/
def Knowledge.actually (K : Knowledge M.toSorts) : Res M (Value M) → Res M (Value M)
  | .ok v σ => .ok (K.exactly v) σ
  | .fail why σ => .fail why σ

/-- A part of a concatenation as a String or an unknown, and how many code units it has at most. -/
def Knowledge.part (K : Knowledge M.toSorts) (σ : M.Store) (v : Value M) : Option (Value M × Nat) :=
  match K.of v with
  | some (.string most) => some (v, most)
  | some _ => none
  | none => (Prim.strOfPart σ v).map fun s => (.str s, Prim.partLength σ v)

/-- The same of some parts, and how many code units they have together. -/
def Knowledge.parts (K : Knowledge M.toSorts) (σ : M.Store) : List (Value M) → Option (List (Value M) × Nat)
  | [] => some ([], 0)
  | v :: vs => match K.part σ v, K.parts σ vs with
    | some (p, n), some (ps, m) => some (p :: ps, n + m)
    | _, _ => none

/-- Whether each part is a String, known or not. Then it has as many code units as that String. Of a code unit or a List of them that isn't asked. -/
def Knowledge.allTexts (K : Knowledge M.toSorts) (vs : List (Value M)) : Bool := vs.all K.isText

/-- Some Strings put together, when they can be too many for one String. It is asked whether they are, and where they are the primitive has no value. -/
def Knowledge.joinShort (K : Knowledge M.toSorts) (vs : List (Value M)) : Told M.toSorts (Value M) :=
  match K.isShort vs with
  | .ok true => K.join vs
  | .ok false => .error none
  | .error q => .error q

/-- Whether a primitive puts Strings together that are too many for one String of the implementation, and that is known. Then it comes to the limit. -/
def Knowledge.isTooLong (K : Knowledge M.toSorts) (σ : M.Store) (p : Notation.Prim) (vs : List (Value M)) : Bool :=
  match p with
  | .stringConcat => K.allTexts vs && match K.isShort vs with
    | .ok b => !b
    | .error _ => false
  | _ => false

/-- What a primitive about Strings gives when some are unknown: how they are put together, how long one is, and what is cut out of one. -/
def Knowledge.ofTexts (K : Knowledge M.toSorts) (σ : M.Store) (p : Notation.Prim) (vs : List (Value M)) : Told M.toSorts (Value M) :=
  match p, vs with
  | .stringConcat, vs => match K.allTexts vs, K.parts σ vs with
    | _, some (ps, n) => match Nat.ble n M.limits.stringLength with
      | true => K.join ps
      | false => match K.allTexts vs with
        | true => K.joinShort vs
        | false => .error none
    | _, none => .error none
  | .join, [.list r, separator] => match (M.elems σ r).all K.isText, separatorOf separator, K.parts σ (between separator (M.elems σ r)) with
    | true, some _, some (ps, n) => match Nat.ble n M.limits.stringLength with
      | true => K.join ps
      | false => .error none
    | _, _, _ => .error none
  | .stringLength, [v] => match K.isText v with
    | true => K.lengthOf v
    | false => .error none
  | .substring, [v, a, b] => match K.isText v && K.isInteger a && K.isInteger b with
    | true => K.substring v a b
    | false => .error none
  | .substringFrom, [v, a] => match K.isText v && K.isInteger a, K.lengthOf v with
    | true, .ok n => K.substring v a n
    | true, .error q => .error q
    | false, _ => .error none
  | .codeUnitAt, [v, a] => match K.isText v && K.isInteger a with
    | true => K.unitAt v a
    | false => .error none
  | .trim, [v, .enum w] => match K.of v with
    | some (.string most) => match Nat.ble most M.limits.stringLength with
      | true => K.valueOf (.trim (sideOf w)) [v]
      | false => .error none
    | _ => .error none
  | _, _ => .error none

/-- Whether all Strings that a primitive looks at are known: its arguments, and the elements of a List that it puts together. -/
def Knowledge.readsAll (K : Knowledge M.toSorts) (σ : M.Store) (p : Notation.Prim) (vs : List (Value M)) : Bool :=
  K.clears vs && match p, vs with
    | .join, .list r :: _ => K.clears (M.elems σ r)
    | _, _ => true

/-- What a primitive gives when some Strings or integers among its arguments are unknown. -/
def Knowledge.ofUnknowns (K : Knowledge M.toSorts) (σ : M.Store) (p : Notation.Prim) (vs : List (Value M)) : Told M.toSorts (Value M) :=
  otherwise (K.ofTexts σ p vs) (K.ofNumbers p vs)

/-- A primitive of evaluated arguments: what is known of Strings and integers, and otherwise what stands for it in a run with unknowns (`carried`). -/
def Knowledge.runPrim (K : Knowledge M.toSorts) (p : Notation.Prim) (E : Env M) : Res M (List (Value M)) → Res M (Value M)
  | .ok vs σ => match K.readsAll σ p vs, K.ofUnknowns σ p vs with
    | false, .ok v => .ok v σ
    | false, .error none => match K.isTooLong σ p vs with
      | true => .fail (.limit n%"String length") σ
      | false => (carried M p).run K E vs σ
    | _, _ => (carried M p).run K E vs σ
  | .fail why σ => .fail why σ

/-- Whether the Numbers among the arguments of a primitive count by their value (`Prim.runByValue`). -/
def countsByValue (p : Notation.Prim) (vs : List (Value M)) : Bool := isOfMathematicalValues p || isArithmetic p && vs.any isMathematical

/-- Whether it is known what a value counts for. An unknown integer counts for itself. What an unknown Number counts for depends on which one it is. -/
def Knowledge.counts (K : Knowledge M.toSorts) (v : Value M) : Bool := K.clear v || K.isInteger v

/-- A primitive of evaluated arguments, by value. -/
def Knowledge.runPrimByValue (K : Knowledge M.toSorts) (p : Notation.Prim) (E : Env M) : Res M (List (Value M)) → Res M (Value M)
  | .ok vs σ => match !countsByValue p vs || vs.all K.counts with
    | true => K.runPrim p E (.ok (operands p vs) σ)
    | false => .fail unknownFault σ
  | .fail why σ => .fail why σ

/-- The type of the language that a value has (§6.1), as a number. -/
def languageType : Value M → Option Nat
  | .undefined => some 0 | .null => some 1 | .bool _ => some 2 | .str _ => some 3 | .sym _ => some 4 | .num _ => some 5 | .big _ => some 6 | .obj _ => some 7
  | _ => none

def Knowledge.typeOf (K : Knowledge M.toSorts) (v : Value M) : Option Nat :=
  match K.of v with
  | some s => match s.isNumber, s with
    | true, _ => some 5
    | false, .string _ => some 3
    | false, _ => none
  | none => languageType v

/-- What a comparison of §7.2 says, when that is known: by the types, or by what is known of two Numbers or two Strings. -/
def Knowledge.compared (K : Knowledge M.toSorts) (how : Sameness) (v w : Value M) : Told M.toSorts Bool :=
  match K.clear v && K.clear w && K.tellsApart v w with
  | true => .ok (Machine.compared how v w)
  | false => match K.typeOf v, K.typeOf w with
    | some a, some b => match Nat.beq a b, how with
      | false, _ => .ok false
      | true, .type => .ok true
      | true, how => K.comparedUnknown how v w
    | _, _ => .error none

def Knowledge.compareTwo (K : Knowledge M.toSorts) (how : Sameness) : Res M (List (Value M)) → Res M (Value M)
  | .ok [v, w] σ => match K.compared how v w with
    | .ok b => .ok (.bool b) σ
    | .error _ => .fail unknownFault σ
  | .ok _ σ => .fail (.stuck n%"not two values") σ
  | .fail why σ => .fail why σ

mutual
/-- The value of an expression, and the store after it. -/
def Knowledge.eval (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) : Exp → M.Store → Res M (Value M)
  | .var i, σ => readLocal (K.exactly (local? L i)) σ
  | .lit l, σ => readLiteral (K.literal E σ l) σ
  | .list es, σ => makeList (K.evalAll E L es σ)
  | .record s fs es, σ => makeRecord s fs (K.evalAll E L es σ)
  | .field e f, σ => K.actually (K.getField E f (K.only (K.eval E L e σ)))
  | .index e i, σ => K.actually (getElement (K.eval E L i) (K.eval E L e σ))
  | .prim p es, σ => K.actually (K.runPrim p E (K.evalArgs E L es σ))
  | .closure a is, σ => .ok (.closure a (capture L is)) σ
  | .elements e, σ => elementsOf (K.eval E L e σ)
  | .childNodes es, σ => childNodesOf (K.evalArgs E L es σ)
  | .asCompletion e, σ => toCompletion (K.eval E L e σ)
  | .same how a b, σ => K.compareTwo how (andThen (fun σ => andThen (.ok []) (K.eval E L b σ)) (K.eval E L a σ))
  | .byValue p es, σ => K.runPrimByValue p E (K.evalArgs E L es σ)
  | .parse e g, σ => K.parseValues E (andThen (fun σ => andThen (.ok []) (K.eval E L g σ)) (K.eval E L e σ))
  | .earlyErrors e, σ => earlyErrorsOf E.prog (K.eval E L e σ)
/-- The values of expressions, from left to right. -/
def Knowledge.evalAll (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) : List Exp → M.Store → Res M (List (Value M))
  | [], σ => .ok [] σ
  | e :: es, σ => andThen (K.evalAll E L es) (K.eval E L e σ)
/-- The values of arguments. An optional parameter that is not present can be passed on. -/
def Knowledge.evalArgs (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) : List Exp → M.Store → Res M (List (Value M))
  | [], σ => .ok [] σ
  | .var i :: es, σ => prependTo (K.exactly (local? L i)) (K.evalArgs E L es σ)
  | e :: es, σ => andThen (K.evalArgs E L es) (K.eval E L e σ)
end

/-- "`xs` contains `x`" -/
def Knowledge.listHas (K : Knowledge M.toSorts) (vs : List (Value M)) (σ : M.Store) : Except Fault Bool :=
  match vs with
  | [.list r, v] => orRefuse (K.isOneOf v (M.elems σ r)).toOption
  | vs => Machine.listHas vs σ

/-- "`a` is one of" the others. -/
def Knowledge.firstIsAmong (K : Knowledge M.toSorts) (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | v :: ws => orRefuse (K.isOneOf v ws).toOption
  | _ => badTest

/-- Whether a value is another one by value, when that is known. Of two mathematical values it is asked whether they are equal. A Number that isn't known can have any mathematical value, and
nobody asks which. -/
def Knowledge.isItByValue (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts Bool :=
  match K.sameIn true v w, isMathematical v || isMathematical w with
  | some b, _ => .ok b
  | none, false => K.isIt v w
  | none, true => match K.isQuantity v && K.isQuantity w with
    | true => K.coincide v w
    | false => .error none

def Knowledge.isOneOfByValue (K : Knowledge M.toSorts) (v : Value M) : List (Value M) → Told M.toSorts Bool
  | [] => .ok false
  | w :: ws => match K.isItByValue v w with
    | .ok true => .ok true
    | .ok false => K.isOneOfByValue v ws
    | .error e => .error e

/-- "`xs` contains `x`", by value. -/
def Knowledge.listHasByValue (K : Knowledge M.toSorts) (vs : List (Value M)) (σ : M.Store) : Except Fault Bool :=
  match vs with
  | [.list r, v] => orRefuse (K.isOneOfByValue v (M.elems σ r)).toOption
  | vs => K.listHas vs σ

/-- "`a` is one of" the others, by value. -/
def Knowledge.firstIsAmongByValue (K : Knowledge M.toSorts) (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | v :: ws => orRefuse (K.isOneOfByValue v ws).toOption
  | _ => badTest

/-- "`a` is `b`" -/
def Knowledge.areSame (K : Knowledge M.toSorts) (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | [v, w] => orRefuse (K.isIt v w).toOption
  | _ => badTest

/-- "`v` < `w`" and the like of two values that aren't both known: of two Numbers, or of two mathematical values. -/
def Knowledge.inThisOrder (K : Knowledge M.toSorts) (op : Compare) (v w : Value M) : Told M.toSorts Bool :=
  match K.isNumber v && K.isNumber w, K.isQuantity v && K.isQuantity w with
  | true, _ => K.isOrdered op v w
  | false, true => K.compareQuantities op v w
  | false, false => .error none

/-- "`a` < `b`" and the like. What is known is compared as the machine does it. -/
def Knowledge.compareOrder (K : Knowledge M.toSorts) (op : Compare) (vs : List (Value M)) (σ : M.Store) : Except Fault Bool :=
  match Machine.compareTwo op vs σ, vs with
  | .ok b, _ => .ok b
  | .error why, [v, w] => match K.inThisOrder op v w with
    | .ok b => .ok b
    | .error _ => .error (K.reason [v, w] why)
  | .error why, _ => .error why

/-- The same by value. Two Numbers or two mathematical values are compared as elsewhere. Whether a Number is compared with something by its value depends on what that is. -/
def Knowledge.compareOrderByValue (K : Knowledge M.toSorts) (op : Compare) (vs : List (Value M)) (σ : M.Store) : Except Fault Bool :=
  match Machine.compareTwoByValue op vs σ, vs with
  | .ok b, vs => match vs.any K.isHidden with
    | false => .ok b
    | true => .error unknownFault
  | .error why, [v, w] => match K.inThisOrder op v w with
    | .ok b => .ok b
    | .error _ => .error (K.reason [v, w] why)
  | .error why, _ => .error why

/-- Whether a Record or an object has a field, when it is known if the implementation has it. -/
def Knowledge.hasFieldOf (K : Knowledge M.toSorts) (f : Name) (v : Value M) (σ : M.Store) : Except Fault Bool :=
  match v with
  | .record r | .obj r => match K.tellsOf r f && K.knowsAsked σ r with
    | true => Machine.hasFieldOf f v σ
    | false => .error unknownFault
  | v => Machine.hasFieldOf f v σ

/-- Whether something is an object that has an internal method, when it is known if it is an object. -/
def Knowledge.hasMethod (K : Knowledge M.toSorts) (E : Env M) (m : Name) (v : Value M) (σ : M.Store) : Except Fault Bool :=
  orRefuse (when (K.hasKind v && K.tellsEach m) (hasInternalMethod E σ m v))

/-- Whether an object has an internal slot, when the store says so. -/
def Knowledge.hasSlotOf (K : Knowledge M.toSorts) (f : Name) (v : Value M) (σ : M.Store) : Except Fault Bool :=
  match K.tellsAt f v with
  | true => Machine.hasSlotOf f v σ
  | false => .error unknownFault

/-- Whether a Parse Node matches one of some alternatives, when nothing else is hidden there. -/
def Knowledge.isOneOfAlts (K : Knowledge M.toSorts) (alts : List AltPattern) (v : Value M) (σ : M.Store) : Except Fault Bool :=
  match K.isHidden v with
  | false => Machine.isOneOfAlts alts v σ
  | true => .error unknownFault

/-- Whether a value is of a type, when that is known. Whether an unknown Number is an integral one is a question. -/
def Knowledge.isOf (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (t : Ty) (v : Value M) : Told M.toSorts Bool :=
  match K.isA E σ t v with
  | some b => .ok b
  | none => match t, K.isNumber v with
    | .kind .integralNumber, true => K.answer .isWhole [v]
    | _, _ => .error none

mutual
/-- Whether a condition holds, and the store after it. -/
def Knowledge.test (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) : Test → M.Store → Res M Bool
  | .is a b, σ => aboutAll K.areSame (K.evalAll E L [a, b] σ)
  | .isOneOf a bs, σ => aboutAll K.firstIsAmong (K.evalAll E L (a :: bs) σ)
  | .isA e t, σ => about (fun v σ => orRefuse (K.isOf E σ t v).toOption) (K.eval E L e σ)
  | .compare op a b, σ => aboutAll (K.compareOrder op) (K.evalAll E L [a, b] σ)
  | .not c, σ => negate (K.test E L c σ)
  | .and cs, σ => K.testAll E L cs σ
  | .or cs, σ => K.testAny E L cs σ
  | .implies c d, σ => ifFalse (fun σ => .ok true σ) (ifTrue (K.test E L d) (K.test E L c σ))
  | .isPresent e, σ => aboutAll onePresent (K.evalArgs E L [e] σ)
  | .hasField e f, σ => about (K.hasFieldOf f) (K.eval E L e σ)
  | .hasSlot e f, σ => about (K.hasSlotOf f) (K.eval E L e σ)
  | .hasInternalMethod e m, σ => about (K.hasMethod E m) (K.eval E L e σ)
  | .contains xs x, σ => aboutAll K.listHas (K.evalAll E L [xs, x] σ)
  | .isInstanceOf e alts, σ => about (K.isOneOfAlts alts) (K.eval E L e σ)
  | .pred p es, σ => aboutAll (fun vs σ => K.asks E σ p vs) (K.evalAll E L es σ)
  | .isByValue a bs, σ => aboutAll K.firstIsAmongByValue (K.evalAll E L (a :: bs) σ)
  | .isAByValue e t, σ => about (fun v σ => orRefuse (K.isAIn true E σ t v)) (K.eval E L e σ)
  | .compareByValue op a b, σ => aboutAll (K.compareOrderByValue op) (K.evalAll E L [a, b] σ)
  | .containsByValue xs x, σ => aboutAll K.listHasByValue (K.evalAll E L [xs, x] σ)
/-- Whether all the conditions hold. -/
def Knowledge.testAll (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) : List Test → M.Store → Res M Bool
  | [], σ => .ok true σ
  | c :: cs, σ => ifTrue (K.testAll E L cs) (K.test E L c σ)
/-- Whether one of the conditions holds. -/
def Knowledge.testAny (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) : List Test → M.Store → Res M Bool
  | [], σ => .ok false σ
  | c :: cs, σ => ifFalse (K.testAny E L cs) (K.test E L c σ)
end

variable {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M} {L : Locals M}

/-! ## What expressions are made of -/

theorem capture_eq : ∀ is : List Nat, capture (F.locals L) is = (capture L is).map F.val
  | [] => rfl
  | i :: is => by simp only [capture, F.local?_locals, capture_eq is, List.map_cons]

theorem readLocal_there {v : Value M} (h : v ≠ .absent) (σ : M.Store) : readLocal v σ = .ok v σ := by cases v <;> first | rfl | exact absurd rfl h

theorem readLocal_alike (hR : R σ τ) (v : Value M) : Alike F R F.val (readLocal v σ) (readLocal (F.val v) τ) := by
  by_cases h : v = .absent
  · subst h; exact .fail
  · rw [readLocal_there h, readLocal_there fun e => h ((F.val_absent_iff v).1 e)]; exact .ok hR

theorem readLiteral_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (l : Lit) : Alike F R F.val (readLiteral (K.literal E σ l) σ) (readLiteral (Prim.literal (F.env E) τ l) τ) := by
  cases hl : K.literal E σ l with
  | ok v => rw [literal_ok h hF hR hl]; exact .ok hR
  | error e => exact .fail fun fails => by rw [literal_fails h hF hR hl fails]; failed

theorem prependTo_alike {v : Value M} {x y : Res M (List (Value M))} (h : Alike F R (List.map F.val) x y) :
    Alike F R (List.map F.val) (prependTo v x) (prependTo (F.val v) y) := by
  cases h with
  | ok hR => exact .ok hR
  | fail => exact .fail

theorem andThen_alike {f g : M.Store → Res M (List (Value M))} {x y : Res M (Value M)} (h : Alike F R F.val x y)
    (hf : ∀ {σ τ}, R σ τ → Alike F R (List.map F.val) (f σ) (g τ)) : Alike F R (List.map F.val) (andThen f x) (andThen g y) := by
  cases h with
  | ok hR => exact prependTo_alike (hf hR)
  | fail => exact .fail

theorem makeList_alike (h : Fills M F R) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) : Alike F R F.val (makeList x) (makeList y) := by
  cases hx with
  | ok hR => exact newList_alike h hR _
  | fail => exact .fail

theorem actually_alike (hF : F.Knows K) {x y : Res M (Value M)} (hx : Alike F R F.val x y) : Alike F R F.val (K.actually x) y := by
  cases hx with
  | fail => exact .fail
  | @ok v σ τ hR => rw [← exactly_eq hF v]; exact .ok (a := K.exactly v) hR

theorem only_alike (hF : F.Knows K) {x y : Res M (Value M)} (hx : Alike F R F.val x y) : Alike F R F.val (K.only x) y ∧ ∀ v σ, K.only x = .ok v σ → K.of v = none := by
  cases hx with
  | fail => exact ⟨.fail, fun _ _ h => by cases h⟩
  | @ok v σ τ hR =>
    cases hv : K.of v with
    | some s => simp only [Knowledge.only, hv]; exact ⟨.fail (fun both => by rw [hF.both both, of_nothing] at hv; cases hv), fun _ _ h => by cases h⟩
    | none => simp only [Knowledge.only, hv]; exact ⟨.ok hR, fun _ _ h => by cases h; exact hv⟩

theorem completionField_alike (hR : R σ τ) (f t : Name) (v w : Value M) :
    Alike F R F.val (completionField f t v w σ) (completionField f t (F.val v) (F.val w) τ) := by
  unfold completionField
  repeat' split
  all_goals first
    | exact .ok hR
    | exact .fail

theorem getField_alike (h : Fills M F R) (hF : F.Knows K) (f : Name) {x y : Res M (Value M)} (hx : Alike F R F.val x y) (hn : ∀ v σ, x = .ok v σ → K.of v = none) :
    Alike F R F.val (K.getField E f x) (getField (F.env E) f y) := by
  cases hx with
  | fail => exact .fail
  | @ok v σ τ hR =>
    unfold Knowledge.getField
    simp only
    cases ht : K.tellsAt f v with
    | false => exact .fail fun both => by rw [hF.both both, Knowledge.tellsAt_nothing] at ht; cases ht
    | true =>
    cases v with
    | record r => exact fieldOf_alike h hR r f (hF.tellsAt ht (.inl rfl))
    | obj r =>
      show Alike F R F.val (match internalMethodOf E σ r f with | .absent => .fail (.stuck f) σ | v => .ok v σ)
        (match internalMethodOf (F.env E) τ (F.addr r) f with | .absent => .fail (.stuck f) τ | v => .ok v τ)
      rw [internalMethodOf_eq h hR r f (hF.tellsAt ht (.inr (.inl rfl)))]
      exact there_or_fail hR _ _
    | sym r => rw [hF.sym (hn _ _ rfl)]; exact fieldOf_alike h hR r f (hF.tellsAt ht (.inr (.inr rfl)))
    | completion t v w => exact completionField_alike hR f t v w
    | _ => exact .fail

theorem zip_fields : ∀ (fs : List Name) (vs : List (Value M)), fs.zip (vs.map F.val) = F.fields (fs.zip vs)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, v :: vs => by
    show (f, F.val v) :: fs.zip (vs.map F.val) = (f, F.val v) :: F.fields (fs.zip vs)
    rw [zip_fields fs vs]

/-- An unknown is no Completion Record, and one stays one. -/
theorem isCompletion_val {v : Value M} (hv : ∀ t a b, v ≠ .completion t a b) (t : Name) (a b : Value M) : F.val v ≠ .completion t a b := by
  intro e
  have there := F.isThing_eq v
  rw [e] at there
  cases v <;> first
    | exact hv _ _ _ rfl
    | (cases there; done)
    | (cases e; done)

theorem makeCompletion_ok {fs : List (Name × Value M)} {t : Name} {v w : Value M} (ha : Ecma.find? n%"Type" fs = some (.enum t)) (hb : Ecma.find? n%"Value" fs = some v)
    (hc : Ecma.find? n%"Target" fs = some w) (hv : ∀ t a b, v ≠ .completion t a b) (σ : M.Store) : makeCompletion fs σ = .ok (.completion t v w) σ := by
  unfold makeCompletion
  rw [ha, hb, hc]
  cases v <;> first
    | rfl
    | exact absurd rfl (hv _ _ _)

theorem makeCompletion_alike (hR : R σ τ) (fs : List (Name × Value M)) :
    Alike F R F.val (makeCompletion fs σ) (makeCompletion (F.fields fs) τ) := by
  cases hm : makeCompletion fs σ with
  | fail =>
    refine .fail fun both => ?_
    unfold makeCompletion at hm ⊢
    rw [F.find?_fields, F.find?_fields, F.find?_fields]
    generalize Ecma.find? n%"Type" fs = a, Ecma.find? n%"Value" fs = b, Ecma.find? n%"Target" fs = c at hm ⊢
    split at hm <;> cases hm
    · failed
    · replace both : F.both = true := both
      show_failure
  | ok v σ' =>
    unfold makeCompletion at hm
    split at hm
    · cases hm
    · next t v w hv ha hb hc =>
      cases hm
      rw [makeCompletion_ok (t := t) (v := F.val v) (w := F.val w) (by rw [F.find?_fields, ha]; rfl) (by rw [F.find?_fields, hb]; rfl) (by rw [F.find?_fields, hc]; rfl)
        (isCompletion_val fun a b c e => hv a b c (by rw [e])) τ]
      exact Alike.ok (a := (.completion t v w : Value M)) hR
    · cases hm

theorem makeRecord_alike (h : Fills M F R) (s : Name) (fs : List Name) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R F.val (makeRecord s fs x) (makeRecord s fs y) := by
  cases hx with
  | fail => exact .fail
  | @ok vs σ τ hR =>
    simp only [makeRecord, zip_fields]
    split
    · exact makeCompletion_alike hR _
    · exact alloc_alike h hR s _ .record fun _ => rfl

theorem elements?_some {v : Value M} {r : Ref} (h : elements? v = some r) : elements? (F.val v) = some (F.addr r) := by cases v <;> cases h <;> rfl

theorem elementAt_alike (h : Fills M F R) (r : Ref) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Alike F R F.val (elementAt r x) (elementAt (F.addr r) y) := by
  cases hx with
  | fail => exact .fail
  | @ok v σ τ hR => cases v with
    | math a => cases a with
      | int n => cases n with
        | ofNat n =>
          simp only [Filling.val, elementAt, h.elem r n hR]
          cases M.elem σ r n with
          | none => exact .fail
          | some v => exact .ok hR
        | negSucc n => exact .fail
      | _ => exact .fail
    | _ => exact .fail

theorem elementsOf_alike (h : Fills M F R) {x y : Res M (Value M)} (hx : Alike F R F.val x y) : Alike F R F.val (elementsOf x) (elementsOf y) := by
  cases hx with
  | fail => exact .fail
  | @ok v σ τ hR => cases v with
    | list r =>
      simp only [Filling.val, elementsOf, h.elems r hR, ← F.vals_eq]
      exact Alike.ok (a := (.rest (M.elems σ r) : Value M)) hR
    | interval a n d => exact .ok hR
    | _ => exact .fail

theorem childNodesOf_alike {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) : Alike F R F.val (childNodesOf x) (childNodesOf y) := by
  cases hx with
  | fail => exact .fail
  | @ok vs σ τ hR =>
    rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
    · exact .fail
    · cases v with
      | node t n =>
        show Alike F R F.val (.ok (.rest (Prim.presentKids t n.kids)) σ) (.ok (.rest (Prim.presentKids (F.addr t) n.kids)) τ)
        rw [presentKids_eq, ← F.vals_eq]
        exact Alike.ok (a := (.rest (Prim.presentKids t n.kids) : Value M)) hR
      | _ => exact .fail
    · cases v <;> exact .fail

theorem toCompletion_alike {x y : Res M (Value M)} (hx : Alike F R F.val x y) : Alike F R F.val (toCompletion x) (toCompletion y) := by
  cases hx with
  | fail => exact .fail
  | @ok v σ τ hR => cases v with
    | sym r =>
      rw [show toCompletion (.ok (F.val (.sym r)) τ) = .ok (F.val (.normal (.sym r) : Value M)) τ from by
        show _ = (Res.ok (.normal (F.val (.sym r))) τ : Res M (Value M))
        by_unknown]
      exact Alike.ok (a := (.normal (.sym r) : Value M)) hR
    | real x =>
      rw [show toCompletion (.ok (F.val (.real x)) τ) = .ok (F.val (.normal (.real x) : Value M)) τ from by
        show _ = (Res.ok (.normal (F.val (.real x))) τ : Res M (Value M))
        by_thing]
      exact Alike.ok (a := (.normal (.real x) : Value M)) hR
    | _ => exact .ok hR

/-! ## Strings with unknown parts -/

theorem of_known (hF : F.Knows K) {v : Value M} (hv : K.of v = none) : F.isUnknown v = false := by
  cases v <;> first
    | rfl
    | exact F.isUnknown_sym.2 (hF.known _ hv)
    | exact hF.isUnknown (beq_iff_eq.2 (hF.ofReal_none hv))

theorem part_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {v p : Value M} {n : Nat} (hp : K.part σ v = some (p, n)) :
    ∃ s, F.val p = .str s ∧ Prim.strOfPart τ (F.val v) = some s ∧ Prim.partLength τ (F.val v) ≤ n := by
  unfold Knowledge.part at hp
  split at hp
  · next most hs =>
    cases hp
    have := hF.val_has hs
    revert this; generalize F.val v = w; intro hw
    cases hw with
    | string s hl => exact ⟨s, rfl, rfl, hl⟩
  · cases hp
  · next hn =>
    have hk := of_known hF hn
    cases hs : Prim.strOfPart σ v with
    | none => rw [hs] at hp; cases hp
    | some s =>
      rw [hs] at hp; cases hp
      refine ⟨s, rfl, ?_, Nat.le_of_eq (partLength_eq h hR hk)⟩
      rcases strOfPart_or h hR hk with e | ⟨-, e⟩
      · exact e.trans hs
      · rw [e] at hs; cases hs

theorem parts_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) : ∀ {vs ps : List (Value M)} {n : Nat}, K.parts σ vs = some (ps, n) →
    ∃ ss, strings (ps.map F.val) = some ss ∧ Prim.strsOfParts τ (vs.map F.val) = some ss ∧ Prim.partsLength τ (vs.map F.val) ≤ n
  | [], _, _, hp => by cases hp; exact ⟨[], rfl, rfl, Nat.le_refl _⟩
  | v :: vs, ps, n, hp => by
    unfold Knowledge.parts at hp
    split at hp
    · next p a qs m h₁ h₂ =>
      cases hp
      obtain ⟨s, hs, ho, hl⟩ := part_sound h hF hR h₁
      obtain ⟨ss, hss, hos, hls⟩ := parts_sound h hF hR h₂
      refine ⟨s :: ss, ?_, ?_, Nat.add_le_add hl hls⟩
      · rw [List.map_cons, hs]; simp only [strings, hss, Option.map_some]
      · simp only [List.map_cons, Prim.strsOfParts, ho, hos]
    · cases hp

theorem all_texts (hF : F.Knows K) : ∀ {vs : List (Value M)}, vs.all K.isText = true → ∃ ss : List M.Str, vs.map F.val = ss.map .str
  | [], _ => ⟨[], rfl⟩
  | v :: vs, ht => by
    rw [List.all_cons, Bool.and_eq_true] at ht
    obtain ⟨s, hs⟩ := isText_sound hF ht.1
    obtain ⟨ss, hss⟩ := all_texts hF ht.2
    exact ⟨s :: ss, by rw [List.map_cons, List.map_cons, hs, hss]⟩

theorem strings_strs : ∀ ss : List M.Str, strings (ss.map (.str · : M.Str → Value M)) = some ss
  | [] => rfl
  | s :: ss => by simp only [List.map_cons, strings, strings_strs ss, Option.map_some]

/-- What the primitive gives for some Strings: their concatenation, or the limit when they are too many. -/
theorem concat_strs (E' : Env M) (ss : List M.Str) (τ : M.Store) : Prim.run .stringConcat E' (ss.map .str) τ =
    match decide ((EcmaEngine.StringCorrect.unitsOfAll ss).length ≤ M.limits.stringLength) with
    | true => .ok (.str (Prim.concatAll 64 ss)) τ
    | false => .fail (.limit n%"String length") τ := by
  have parts : ∀ ss : List M.Str, Prim.strsOfParts τ (ss.map (.str · : M.Str → Value M)) = some ss ∧
      Prim.partsLength τ (ss.map (.str · : M.Str → Value M)) = (EcmaEngine.StringCorrect.unitsOfAll ss).length := fun ss => by
    induction ss with
    | nil => exact ⟨rfl, rfl⟩
    | cons s ss ih =>
      refine ⟨by simp only [List.map_cons, Prim.strsOfParts, Prim.strOfPart, ih.1], ?_⟩
      show M.strLength s + Prim.partsLength τ (ss.map (.str · : M.Str → Value M)) = (M.strUnits s ++ EcmaEngine.StringCorrect.unitsOfAll ss).length
      rw [ih.2, M.laws.strLength_eq, List.length_append]
  show Machine.Prim.stringConcat E' _ τ = _
  unfold Machine.Prim.stringConcat Prim.tooLong
  rw [(parts ss).1, (parts ss).2, show Nat.ble (EcmaEngine.StringCorrect.unitsOfAll ss).length M.limits.stringLength =
    decide ((EcmaEngine.StringCorrect.unitsOfAll ss).length ≤ M.limits.stringLength) by rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]]
  cases decide ((EcmaEngine.StringCorrect.unitsOfAll ss).length ≤ M.limits.stringLength) <;> rfl

/-- Strings are only put together when they fit, by an answer. -/
theorem joinShort_sound (hF : F.Knows K) {vs : List (Value M)} (ht : K.allTexts vs = true) {v : Value M} (h : K.joinShort vs = .ok v) (E' : Env M) (τ : M.Store) :
    Prim.run .stringConcat E' (vs.map F.val) τ = .ok (F.val v) τ := by
  obtain ⟨ss, hss⟩ := all_texts hF ht
  have hs : strings (vs.map F.val) = some ss := by rw [hss]; exact strings_strs ss
  unfold Knowledge.joinShort at h
  split at h
  · next hb => rw [hss, concat_strs, isShort_sound hF (spells_of_strings hs) hb, join_sound hF h hs]
  · cases h
  · cases h

/-- And where it is known that they don't fit, the primitive comes to the limit. -/
theorem isTooLong_sound (hF : F.Knows K) {σ : M.Store} {p : Notation.Prim} {vs : List (Value M)} (h : K.isTooLong σ p vs = true) (E' : Env M) (τ : M.Store) :
    Prim.run p E' (vs.map F.val) τ = .fail (.limit n%"String length") τ := by
  unfold Knowledge.isTooLong at h
  split at h
  · rw [Bool.and_eq_true] at h
    obtain ⟨ht, h⟩ := h
    obtain ⟨ss, hss⟩ := all_texts hF ht
    have hs : strings (vs.map F.val) = some ss := by rw [hss]; exact strings_strs ss
    split at h
    · next b hb =>
      have hb := isShort_sound hF (spells_of_strings hs) hb
      cases b with
      | true => cases h
      | false => rw [hss, concat_strs, hb]
    · cases h
  · cases h

/-- spec 025 FR4, FR6: what is said of Strings that are unknown is what the primitive gives for the values that they have. -/
theorem ofTexts_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {p : Notation.Prim} {vs : List (Value M)} {v : Value M} (hv : K.ofTexts σ p vs = .ok v) (E' : Env M) :
    Prim.run p E' (vs.map F.val) τ = .ok (F.val v) τ := by
  have within {a b n : Nat} (h₁ : a ≤ b) (h₂ : b ≤ n) : (Nat.ble a b && Nat.ble b n) = true := by rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact ⟨h₁, h₂⟩
  unfold Knowledge.ofTexts at hv
  split at hv
  · split at hv
    · next ps n hp =>
      obtain ⟨ss, hs, ho, hl⟩ := parts_sound h hF hR hp
      split at hv
      · next hn =>
        have few : Prim.tooLong M (Prim.partsLength τ (vs.map F.val)) = none := by
          unfold Prim.tooLong
          rw [Nat.ble_eq] at hn
          rw [show Nat.ble (Prim.partsLength τ (vs.map F.val)) M.limits.stringLength = true by rw [Nat.ble_eq]; exact Nat.le_trans hl hn]
        show Machine.Prim.stringConcat E' (vs.map F.val) τ = _
        unfold Machine.Prim.stringConcat
        rw [few, ho, join_sound hF hv hs]; rfl
      · split at hv
        · next ht => exact joinShort_sound hF ht hv E' τ
        · cases hv
    · cases hv
  · next r separator =>
    split at hv
    · next t ps n ht hsep hp =>
      obtain ⟨ss, hs, ho, hl⟩ := parts_sound h hF hR hp
      split at hv
      · next hn =>
        rw [Nat.ble_eq] at hn
        have same : F.val separator = separator := by cases separator <;> first | rfl | cases hsep
        obtain ⟨ts, hts⟩ := all_texts hF ht
        rw [between_map, hts, same] at ho hl
        have := (between_parts (σ := τ) hsep ts).1.symm.trans ho
        cases this
        rw [List.map_cons, List.map_cons, List.map_nil, same, join_sound hF hv hs]
        exact join_gives E' hsep ((h.elems r hR).trans hts) (Nat.le_trans hl hn)
      · cases hv
    · cases hv
  · next w =>
    split at hv
    · next ht =>
      obtain ⟨s, hs⟩ := isText_sound hF ht
      rw [List.map_cons, hs, lengthOf_sound hF hv hs, ← M.laws.strLength_eq]; rfl
    · cases hv
  · next w a b =>
    split at hv
    · next ht =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at ht
      obtain ⟨s, hs⟩ := isText_sound hF ht.1.1
      obtain ⟨i, hi⟩ := isInteger_sound hF ht.1.2
      obtain ⟨j, hj⟩ := isInteger_sound hF ht.2
      obtain ⟨h₀, h₁, h₂, hw⟩ := substring_sound hF hi hj hv hs
      obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le h₀
      obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_trans h₀ h₁)
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, hs, hi, hj, hw]
      show (match Nat.ble a' b' && Nat.ble b' (M.strLength s) with | true => Prim.pure (.str (M.strSub s a' b')) τ | false => _) = _
      rw [within (by omega) (by omega)]; rfl
    · cases hv
  · next w a =>
    split at hv
    · next n ht hn =>
      rw [Bool.and_eq_true] at ht
      obtain ⟨s, hs⟩ := isText_sound hF ht.1
      obtain ⟨i, hi⟩ := isInteger_sound hF ht.2
      have len := lengthOf_sound hF hn hs
      rw [← M.laws.strLength_eq] at len
      obtain ⟨h₀, h₁, _, hw⟩ := substring_sound hF hi len hv hs
      obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le h₀
      rw [List.map_cons, List.map_cons, List.map_nil, hs, hi, hw]
      show (match Nat.ble a' (M.strLength s) with | true => Prim.pure (.str (M.strSub s a' (M.strLength s))) τ | false => _) = _
      rw [show Nat.ble a' (M.strLength s) = true by rw [Nat.ble_eq]; omega]; rfl
    · cases hv
    · cases hv
  · next w a =>
    split at hv
    · next ht =>
      rw [Bool.and_eq_true] at ht
      obtain ⟨s, hs⟩ := isText_sound hF ht.1
      obtain ⟨i, hi⟩ := isInteger_sound hF ht.2
      obtain ⟨h₀, u, hu, hw⟩ := unitAt_sound hF hs hi hv
      obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le h₀
      rw [List.map_cons, List.map_cons, List.map_nil, hs, hi, hw]
      show (match M.strUnit s a' with | some u => Prim.pure (Prim.nat u) τ | none => _) = _
      rw [M.laws.strUnit_eq, show (M.strUnits s)[a']? = some u from hu]; rfl
    · cases hv
  · next w how =>
    split at hv
    · next most hs =>
      split at hv
      · next hl =>
        have has := hF.val_has hs
        cases e : F.val w <;> rw [e] at has <;> cases has
        next s short =>
        rw [Nat.ble_eq] at hl
        rw [List.map_cons, List.map_cons, List.map_nil, e, hF.valueOf hv (w := .str (trimmed (sideOf how) s)) (by rw [List.map_cons, List.map_nil, e]; rfl)]
        exact trim_gives E' τ how (Nat.le_trans short hl)
      · cases hv
    · cases hv
  · cases hv

theorem runPrim_alike (h : Fills M F R) (hF : F.Knows K) {p : Notation.Prim} {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R F.val (K.runPrim p E x) (Machine.runPrim p (F.env E) y) := by
  cases hx with
  | fail => exact .fail
  | @ok vs σ τ hR =>
    simp only [Knowledge.runPrim]
    split
    · next v _ hv =>
      show Alike F R F.val _ (Prim.run _ (F.env E) (vs.map F.val) τ)
      have gives : Prim.run p (F.env E) (vs.map F.val) τ = .ok (F.val v) τ := by
        rcases otherwise_ok hv with hv | hv
        · exact ofTexts_sound h hF hR hv _
        · exact ofNumbers_sound hF hv _ τ
      rw [gives]; exact .ok hR
    · split
      · next ht =>
        show Alike F R F.val _ (Prim.run p (F.env E) (vs.map F.val) τ)
        rw [isTooLong_sound hF ht]
        exact .fail fun _ => ⟨rfl, hR⟩
      · exact (carried M _).proof h hF hR vs
    · exact (carried M _).proof h hF hR vs

theorem counts_eq (hF : F.Knows K) {v : Value M} (h : K.counts v = true) : isMathematical (F.val v) = isMathematical v ∧ asQuantity (F.val v) = F.val (asQuantity v) := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact ⟨isMathematical_eq hF (of_clear h), asQuantity_eq hF (of_clear h)⟩
  · obtain ⟨n, hn⟩ := isInteger_sound hF h
    cases v with
    | math m => exact ⟨rfl, rfl⟩
    | real x => exact ⟨by rw [hn]; rfl, by rw [show asQuantity (.real x : Value M) = .real x from rfl, hn]; rfl⟩
    | _ => cases h

theorem countsByValue_eq (hF : F.Knows K) {p : Notation.Prim} {vs : List (Value M)} (hc : (!countsByValue p vs || vs.all K.counts) = true) :
    countsByValue p (vs.map F.val) = countsByValue p vs := by
  have clear : ∀ {vs : List (Value M)}, vs.all K.counts = true → (vs.map F.val).any isMathematical = vs.any isMathematical := by
    intro vs
    induction vs with
    | nil => exact fun _ => rfl
    | cons v vs ih => intro h; rw [List.all_cons, Bool.and_eq_true] at h; simp only [List.map_cons, List.any_cons, (counts_eq hF h.1).1, ih h.2]
  rcases Bool.or_eq_true_iff.1 hc with hc | hc
  · rw [Bool.not_eq_true'] at hc
    rw [hc]
    unfold countsByValue at hc ⊢
    rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hc ⊢
    refine ⟨hc.1, hc.2.imp id fun h => ?_⟩
    rw [List.any_eq_false] at h ⊢
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    rw [Bool.not_eq_true]; exact isMathematical_false (Bool.not_eq_true _ ▸ h v hv)
  · simp only [countsByValue, clear hc]

theorem quantities_eq (hF : F.Knows K) : ∀ {vs : List (Value M)}, vs.all K.counts = true → (vs.map F.val).map asQuantity = (vs.map asQuantity).map F.val
  | [], _ => rfl
  | v :: vs, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, (counts_eq hF h.1).2, quantities_eq hF h.2]

theorem counts_none (vs : List (Value M)) : vs.all (Knowledge.nothing : Knowledge M.toSorts).counts = true := by
  refine List.all_eq_true.2 fun v _ => ?_
  have := clears_none [v]
  unfold Knowledge.clears at this
  unfold Knowledge.counts
  rw [(Bool.and_eq_true_iff.1 this).1]; rfl

theorem runPrimByValue_alike (h : Fills M F R) (hF : F.Knows K) {p : Notation.Prim} {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R F.val (K.runPrimByValue p E x) (Machine.runPrimByValue p (F.env E) y) := by
  cases hx with
  | fail => exact .fail
  | @ok vs σ τ hR =>
    simp only [Knowledge.runPrimByValue]
    split
    · next hc =>
      have ho : operands p (vs.map F.val) = (operands p vs).map F.val := by
        show (match countsByValue p (vs.map F.val) with | true => (vs.map F.val).map asQuantity | false => vs.map F.val) =
          (match countsByValue p vs with | true => vs.map asQuantity | false => vs).map F.val
        rw [countsByValue_eq hF hc]
        cases hb : countsByValue p vs with
        | true => rw [hb, Bool.not_true, Bool.false_or] at hc; exact quantities_eq hF hc
        | false => rfl
      show Alike F R F.val _ (Machine.runPrim p (F.env E) (.ok (operands p (vs.map F.val)) τ))
      rw [ho]
      exact runPrim_alike h hF (.ok hR)
    · next hn => exact .fail fun both => by rw [hF.both both, counts_none, Bool.or_true] at hn; cases hn

/-! ## Comparisons of §7.2 -/

theorem typeOf_sound (hF : F.Knows K) {v : Value M} {a : Nat} (h : K.typeOf v = some a) : languageType (F.val v) = some a := by
  unfold Knowledge.typeOf at h
  split at h
  · next hs =>
    have has := hF.val_has hs
    split at h
    · next hn => cases h; obtain ⟨x, hx⟩ := isNumber_has hn has; rw [hx]; rfl
    · cases h
      cases e : F.val v <;> rw [e] at has <;> cases has
      rfl
    · cases h
  · next hn => cases v <;> first | exact h | (rw [hF.sym hn]; exact h) | (rw [hF.real_none hn]; exact h)

theorem areOfOneType_iff (v w : Value M) {a b : Nat} (hv : languageType v = some a) (hw : languageType w = some b) : areOfOneType v w = Nat.beq a b := by
  cases v <;> cases hv <;> cases w <;> cases hw <;> rfl

theorem compared_eq (hF : F.Knows K) (how : Sameness) {v w : Value M} (hv : K.clear v = true) (hw : K.clear w = true) (ha : K.tellsApart v w = true) :
    Machine.compared how (F.val v) (F.val w) = Machine.compared how v w := by
  have hs := isSame_eq hF v w hv hw ha
  have hq := fun r (h : K.clear (.sym r : Value M) = true) => hF.sym (hF.clear_sym h)
  have hx := fun x (h : K.clear (.real x : Value M) = true) => hF.real (hF.clear_real h)
  cases v <;> cases w <;> first
    | rfl
    | (rw [hq _ hv, hq _ hw] at hs ⊢; cases how <;> first | rfl | exact congrArg (true && ·) hs)
    | (rw [hq _ hv, hx _ hw]; rfl)
    | (rw [hx _ hv, hq _ hw]; rfl)
    | (rw [hx _ hv, hx _ hw])
    | (rw [hq _ hv]; rfl)
    | (rw [hq _ hw]; rfl)
    | (rw [hx _ hv]; rfl)
    | (rw [hx _ hw]; rfl)
    | (cases how <;> first | rfl | exact congrArg (true && ·) hs)

theorem compared_sound (hF : F.Knows K) {how : Sameness} {v w : Value M} {b : Bool} (h : K.compared how v w = .ok b) : Machine.compared how (F.val v) (F.val w) = b := by
  unfold Knowledge.compared at h
  split at h
  · next hc =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    cases h; exact compared_eq hF how hc.1.1 hc.1.2 hc.2
  · split at h
    · next a c ha hc =>
      have ht := areOfOneType_iff _ _ (typeOf_sound hF ha) (typeOf_sound hF hc)
      split at h
      · next hn => cases h; simp only [Machine.compared, ht, hn, Bool.false_and]
      · next hy => cases h; simp only [Machine.compared, ht, hy, Bool.and_self]
      · next hy _ => exact comparedUnknown_sound hF (ht.trans hy) h
    · cases h

theorem compareTwo_alike (hF : F.Knows K) (how : Sameness) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R F.val (K.compareTwo how x) (compareTwoValues how y) := by
  cases hx with
  | fail => exact .fail
  | @ok vs σ τ hR =>
    rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
    · exact .fail
    · exact .fail
    · simp only [List.map_cons, List.map_nil, Knowledge.compareTwo, compareTwoValues]
      split
      · next b hb => rw [compared_sound hF hb]; exact Alike.ok (a := (.bool b : Value M)) hR
      · next hn => exact .fail fun both => by rw [hF.both both, Knowledge.compared, clear_none, clear_none, tellsApart_nothing] at hn; cases hn
    · exact .fail

/-! ## Expressions -/

mutual
/-- spec 025 FR2: what an expression gives with unknowns is what it gives with any values in their place. -/
theorem eval_alike (h : Fills M F R) (hF : F.Knows K) : ∀ (e : Exp) {σ τ : M.Store}, R σ τ → Alike F R F.val (K.eval E L e σ) (Machine.eval (F.env E) (F.locals L) e τ)
  | .var i, _, _, hR => by simp only [Knowledge.eval, Machine.eval, F.local?_locals]; rw [← exactly_eq hF (local? L i)]; exact readLocal_alike hR _
  | .lit l, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact readLiteral_alike h hF hR l
  | .closure a is, σ, _, hR => by
    simp only [Knowledge.eval, Machine.eval, capture_eq, ← F.vals_eq]
    exact Alike.ok (a := (.closure a (capture L is) : Value M)) hR
  | .list es, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact makeList_alike h (evalAll_alike h hF es hR)
  | .record s fs es, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact makeRecord_alike h s fs (evalAll_alike h hF es hR)
  | .field e f, _, _, hR => by
    simp only [Knowledge.eval, Machine.eval]
    have := only_alike hF (eval_alike h hF e hR)
    exact actually_alike hF (getField_alike h hF f this.1 this.2)
  | .index e i, _, _, hR => by
    have he : Alike F R F.val (K.eval E L e _) (Machine.eval (F.env E) (F.locals L) e _) := eval_alike h hF e hR
    simp only [Knowledge.eval, Machine.eval]
    refine actually_alike hF ?_
    revert he
    generalize K.eval E L e _ = x, Machine.eval (F.env E) (F.locals L) e _ = y
    intro he
    cases he with
    | fail => exact .fail
    | @ok v σ τ hR =>
      simp only [getElement]
      cases hr : elements? v with
      | none => exact .fail
      | some r => rw [elements?_some hr]; exact elementAt_alike h r (eval_alike h hF i hR)
  | .prim p es, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact actually_alike hF (runPrim_alike h hF (evalArgs_alike h hF es hR))
  | .elements e, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact elementsOf_alike h (eval_alike h hF e hR)
  | .childNodes es, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact childNodesOf_alike (evalArgs_alike h hF es hR)
  | .asCompletion e, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact toCompletion_alike (eval_alike h hF e hR)
  | .same how a b, _, _, hR => by
    simp only [Knowledge.eval, Machine.eval]
    exact compareTwo_alike hF how (andThen_alike (eval_alike h hF a hR) fun hR => andThen_alike (eval_alike h hF b hR) fun hR => Alike.ok (a := []) hR)
  | .byValue p es, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact runPrimByValue_alike h hF (evalArgs_alike h hF es hR)
  | .parse a b, _, _, hR => by
    simp only [Knowledge.eval, Machine.eval]
    exact parseValues_alike h hF (andThen_alike (eval_alike h hF a hR) fun hR => andThen_alike (eval_alike h hF b hR) fun hR => Alike.ok (a := []) hR)
  | .earlyErrors e, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact earlyErrorsOf_alike E.prog (eval_alike h hF e hR)
theorem evalAll_alike (h : Fills M F R) (hF : F.Knows K) : ∀ (es : List Exp) {σ τ : M.Store}, R σ τ →
    Alike F R (List.map F.val) (K.evalAll E L es σ) (Machine.evalAll (F.env E) (F.locals L) es τ)
  | [], _, _, hR => by simp only [Knowledge.evalAll, Machine.evalAll]; exact Alike.ok (a := []) hR
  | e :: es, _, _, hR => by
    simp only [Knowledge.evalAll, Machine.evalAll]
    exact andThen_alike (eval_alike h hF e hR) fun hR => evalAll_alike h hF es hR
theorem evalArgs_alike (h : Fills M F R) (hF : F.Knows K) : ∀ (es : List Exp) {σ τ : M.Store}, R σ τ →
    Alike F R (List.map F.val) (K.evalArgs E L es σ) (Machine.evalArgs (F.env E) (F.locals L) es τ)
  | [], _, _, hR => by simp only [Knowledge.evalArgs, Machine.evalArgs]; exact Alike.ok (a := []) hR
  | e :: es, _, _, hR => by
    have rest {σ τ : M.Store} (hR : R σ τ) : Alike F R (List.map F.val) (K.evalArgs E L es σ) (Machine.evalArgs (F.env E) (F.locals L) es τ) := evalArgs_alike h hF es hR
    cases e with
    | var i => simp only [Knowledge.evalArgs, Machine.evalArgs, F.local?_locals]; rw [← exactly_eq hF (local? L i)]; exact prependTo_alike (rest hR)
    | _ =>
      simp only [Knowledge.evalArgs, Machine.evalArgs]
      exact andThen_alike (eval_alike h hF _ hR) fun hR => rest hR
end

theorem isOf_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {t : Ty} {v : Value M} {b : Bool} (hb : K.isOf E σ t v = .ok b) : Machine.isA (F.env E) τ t (F.val v) = b := by
  unfold Knowledge.isOf at hb
  split at hb
  · next hs => cases hb; exact Knowledge.isA_sound h hF hR hs
  · split at hb
    · next hn _ =>
      obtain ⟨x, hx⟩ := isNumber_sound hF hn
      rw [hx]
      exact hF.answer hb (by rw [List.map_cons, List.map_nil, hx]; rfl)
    · cases hb

theorem isOf_nothing (t : Ty) (v : Value M) : ((Knowledge.nothing : Knowledge M.toSorts).isOf E σ t v).toOption.isSome = true := by
  unfold Knowledge.isOf
  have := isAIn_nothing (E := E) (σ := σ) false t v
  split
  · rfl
  · next hn => rw [show (Knowledge.nothing : Knowledge M.toSorts).isAIn false E σ t v = none from hn] at this; cases this

/-! ## Conditions -/

/-- When `f` says something, `g` says the same with the unknowns filled in. Where both runs have to fail alike, `g` says nothing when `f` says nothing. -/
def Says {α β : Type} (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (to : α → β) (f : α → M.Store → Except Fault Bool) (g : β → M.Store → Except Fault Bool) : Prop :=
  ∀ v {σ τ}, R σ τ → SameAnswer F (f v σ) (g (to v) τ)

theorem ofExcept_alike (hR : R σ τ) {x y : Except Fault Bool} (h : SameAnswer F x y) : Alike F R id (Res.ofExcept σ x) (Res.ofExcept τ y) := by
  cases x with
  | ok b => rw [h.ok b rfl]; exact Alike.ok (a := b) hR
  | error e => exact .fail fun both => by rw [h.error e both rfl]; failed

/-- What has an answer wherever nothing is unknown. -/
theorem orRefuse_same {o : Option Bool} {c : Bool} (ok : ∀ b, o = some b → c = b) (always : F.both = true → o.isSome = true) : SameAnswer F (orRefuse o) (.ok c) := by
  cases o with
  | none => exact .fails fun both => by cases always both
  | some b => exact .of_eq (congrArg Except.ok (ok b rfl))

theorem about_alike {f g : Value M → M.Store → Except Fault Bool} {x y : Res M (Value M)} (h : Alike F R F.val x y) (hf : Says F R F.val f g) :
    Alike F R id (about f x) (about g y) := by
  cases h with
  | ok hR => exact ofExcept_alike hR (hf _ hR)
  | fail => exact .fail

theorem aboutAll_alike {f g : List (Value M) → M.Store → Except Fault Bool} {x y : Res M (List (Value M))} (h : Alike F R (List.map F.val) x y)
    (hf : Says F R (List.map F.val) f g) : Alike F R id (aboutAll f x) (aboutAll g y) := by
  cases h with
  | ok hR => exact ofExcept_alike hR (hf _ hR)
  | fail => exact .fail

theorem negate_alike {x y : Res M Bool} (h : Alike F R id x y) : Alike F R id (negate x) (negate y) := by
  cases h with
  | ok hR => rename_i b _ _; exact Alike.ok (a := !b) hR
  | fail => exact .fail

theorem ifTrue_alike {f g : M.Store → Res M Bool} {x y : Res M Bool} (h : Alike F R id x y) (hf : ∀ {σ τ}, R σ τ → Alike F R id (f σ) (g τ)) :
    Alike F R id (ifTrue f x) (ifTrue g y) := by
  cases h with
  | ok hR =>
    rename_i b _ _
    cases b with
    | true => exact hf hR
    | false => exact Alike.ok (a := false) hR
  | fail => exact .fail

theorem ifFalse_alike {f g : M.Store → Res M Bool} {x y : Res M Bool} (h : Alike F R id x y) (hf : ∀ {σ τ}, R σ τ → Alike F R id (f σ) (g τ)) :
    Alike F R id (ifFalse f x) (ifFalse g y) := by
  cases h with
  | ok hR =>
    rename_i b _ _
    cases b with
    | true => exact Alike.ok (a := true) hR
    | false => exact hf hR
  | fail => exact .fail

/-- Where nothing is unknown, it is known of two values whether they are the same. -/
theorem isIt_nothing (v w : Value M) : ((Knowledge.nothing : Knowledge M.toSorts).isIt v w).toOption.isSome = true := by
  unfold Knowledge.isIt
  rw [show (Knowledge.nothing : Knowledge M.toSorts).same v w = some (isSame v w) by unfold Knowledge.same; rw [clear_none, clear_none, tellsApart_nothing]; rfl]
  rfl

theorem isOneOf_nothing (v : Value M) : ∀ ws : List (Value M), ((Knowledge.nothing : Knowledge M.toSorts).isOneOf v ws).toOption.isSome = true
  | [] => rfl
  | w :: ws => by
    unfold Knowledge.isOneOf
    have := isIt_nothing v w
    split
    · rfl
    · exact isOneOf_nothing v ws
    · next hn => rw [hn] at this; cases this

theorem areSame_says (hF : F.Knows K) : Says F R (List.map F.val) K.areSame Machine.areSame := by
  intro vs σ τ _
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · exact .fails
  · exact .fails
  · exact orRefuse_same (fun _ hb => isIt_sound hF (toOption_ok hb)) fun both => by rw [hF.both both]; exact isIt_nothing v w
  · exact .fails

theorem firstIsAmong_says (hF : F.Knows K) : Says F R (List.map F.val) K.firstIsAmong Machine.firstIsAmong := by
  intro vs σ τ _
  cases vs with
  | nil => exact .fails
  | cons v vs =>
    exact orRefuse_same (fun _ hb => isOneOf_sound hF (toOption_ok hb)) fun both => by rw [hF.both both]; exact isOneOf_nothing v vs

theorem inThisOrder_sound (hF : F.Knows K) {op : Compare} {v w : Value M} {b : Bool} (h : K.inThisOrder op v w = .ok b) :
    compareValues op (F.val v) (F.val w) = .ok b ∧ compareByValue op (F.val v) (F.val w) = .ok b := by
  unfold Knowledge.inThisOrder at h
  split at h
  · next hn =>
    rw [Bool.and_eq_true] at hn
    obtain ⟨x, hv⟩ := isNumber_sound hF hn.1
    obtain ⟨y, hw⟩ := isNumber_sound hF hn.2
    have h := isOrdered_sound hF hv hw h
    refine ⟨h, ?_⟩
    rw [hv, hw] at h ⊢
    exact h
  · next hq =>
    rw [Bool.and_eq_true] at hq
    obtain ⟨a, ha⟩ := isQuantity_sound hF hq.1
    obtain ⟨b, hb⟩ := isQuantity_sound hF hq.2
    have h := compareQuantities_sound hF ha hb h
    refine ⟨h, ?_⟩
    rw [ha, hb] at h ⊢
    exact h
  · cases h

/-- Two values that are known have an order with the unknowns filled in when they have one. -/
theorem compareValues_known (op : Compare) {v w : Value M} (hv : F.isUnknown v = false) (hw : F.isUnknown w = false) : compareValues op (F.val v) (F.val w) = compareValues op v w := by
  cases v with
  | sym r => rw [F.val_known hv]; cases w <;> first | rfl | (known hw; rfl)
  | real x => rw [F.val_known_real hv]; cases w <;> first | rfl | (known hw; done) | (cases x <;> first | rfl | (known hw; rfl))
  | math x => cases w <;> first | rfl | (rw [F.val_known_real hw]; rfl) | (cases x <;> first | rfl | (known hw; rfl))
  | _ => cases w <;> first | rfl | (known hw; rfl)

theorem compareByValue_known (op : Compare) {v w : Value M} (hv : F.isUnknown v = false) (hw : F.isUnknown w = false) : compareByValue op (F.val v) (F.val w) = compareByValue op v w := by
  cases v with
  | sym r => rw [F.val_known hv]; cases w <;> first | rfl | (known hw; rfl)
  | real x => rw [F.val_known_real hv]; cases w <;> first | rfl | (known hw; done) | (cases x <;> first | rfl | (known hw; rfl))
  | math x => cases w <;> first | rfl | (rw [F.val_known_real hw]; rfl) | (cases x <;> first | rfl | (known hw; rfl))
  | _ => cases w <;> first | rfl | (known hw; rfl)

/-- What fails for the reason of the machine is about values that are known. -/
theorem known_of_reason (hF : F.Knows K) {vs : List (Value M)} {why : Fault} (fails : F.fails (K.reason vs why) = true) : Known F vs ∧ K.reason vs why = why := by
  unfold Knowledge.reason at fails ⊢
  cases hc : K.clears vs with
  | true => exact ⟨hF.of_clears hc, rfl⟩
  | false => rw [hc] at fails; rw [hF.both fails, clears_none] at hc; cases hc

theorem compareOrder_says (hF : F.Knows K) (op : Compare) : Says F R (List.map F.val) (K.compareOrder op) (Machine.compareTwo op) := by
  intro vs σ τ _
  refine ⟨fun b hb => ?_, fun why fails he => ?_⟩
  · unfold Knowledge.compareOrder at hb
    cases hc : Machine.compareTwo op vs σ with
    | ok c =>
      rw [hc] at hb; cases hb
      rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
        | (cases hc; done)
        | exact compareValues_sound hc
    | error e =>
      rw [hc] at hb
      rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
        | (cases hb; done)
        | skip
      simp only at hb
      split at hb <;> cases hb
      next hi => exact (inThisOrder_sound hF hi).1
  · rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
      | exact he
      | skip
    unfold Knowledge.compareOrder at he
    rw [show Machine.compareTwo op [v, w] σ = compareValues op v w from rfl] at he
    cases hc : compareValues op v w with
    | ok c => rw [hc] at he; cases he
    | error =>
      rw [hc] at he
      simp only at he
      split at he <;> cases he
      obtain ⟨known, e⟩ := known_of_reason hF fails
      rw [e]
      exact (compareValues_known op known.head known.tail.head).trans hc

theorem onePresent_says : Says F R (List.map F.val) onePresent onePresent := by
  intro vs σ τ _
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩ <;> first
    | exact .fails fun _ => rfl
    | exact .of_eq (congrArg Except.ok (isPresent_eq v))

theorem hasFieldOf_says (h : Fills M F R) (hF : F.Knows K) (f : Name) : Says F R F.val (K.hasFieldOf f) (hasFieldOf f) := by
  intro v σ τ hR
  cases v with
  | record r | obj r =>
    unfold Knowledge.hasFieldOf
    simp only
    split
    · next hk => exact .of_eq (hasField_eq h hF hR (Bool.and_eq_true_iff.1 hk).2 f (hF.tellsOf (Bool.and_eq_true_iff.1 hk).1))
    · next hk => exact .fails fun both => by rw [hF.both both, knowsAsked_nothing] at hk; cases hk
  | completion t v w => exact .of_eq rfl
  | _ => exact .fails

theorem hasMethod_says (h : Fills M F R) (hF : F.Knows K) (m : Name) : Says F R F.val (K.hasMethod E m) (fun v σ => .ok (hasInternalMethod (F.env E) σ m v)) := by
  intro v σ τ hR
  refine orRefuse_same (fun b hb => ?_) fun both => by rw [hF.both both, hasKind_none]; rfl
  obtain ⟨hk, rfl⟩ := when_some hb
  exact hasInternalMethod_eq h hF hR m (Bool.and_eq_true_iff.1 hk).1 (hF.tellsEach (Bool.and_eq_true_iff.1 hk).2)

theorem hasSlotOf_says (h : Fills M F R) (hF : F.Knows K) (f : Name) : Says F R F.val (K.hasSlotOf f) (hasSlotOf f) := by
  intro v σ τ hR
  unfold Knowledge.hasSlotOf
  cases ht : K.tellsAt f v with
  | false => exact .fails fun both => by rw [hF.both both, Knowledge.tellsAt_nothing] at ht; cases ht
  | true =>
  cases v with
  | obj r =>
    refine .of_eq ?_
    show Except.ok (isThere (M.field τ (F.addr r) f)) = Except.ok (isThere (M.field σ r f))
    rw [h.field r f hR (hF.tellsAt ht (.inr (.inl rfl))), isThere_eq]
  | _ => exact .fails

theorem isOneOfAlts_says (hF : F.Knows K) (alts : List AltPattern) : Says F R F.val (K.isOneOfAlts alts) (isOneOfAlts alts) := by
  intro v σ τ _
  unfold Knowledge.isOneOfAlts
  split
  · next hk =>
    refine .of_eq ?_
    have seen := hF.hides hk
    by_kind v seen
  · next hk => exact .fails fun both => by rw [hF.both both, isHidden_none] at hk; cases hk

/-- Where both runs have to fail alike, it is known of both or of none whether something that is no List contains something. -/
theorem listHas_both (h : Fills M F R) (hR : R σ τ) (both : F.both = true) {vs : List (Value M)} (hn : ∀ r v, vs = [.list r, v] → False) :
    Machine.listHas (vs.map F.val) τ = Machine.listHas vs σ := by
  have more (v w x : Value M) (xs : List (Value M)) (σ : M.Store) : Machine.listHas (v :: w :: x :: xs) σ = badTest := by
    unfold Machine.listHas
    split <;> first
      | rfl
      | (rename_i e; cases e)
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · rfl
  · cases v <;> first
      | rfl
      | (rw [List.map_cons, F.both_sym both]; rfl)
      | (rw [List.map_cons, F.both_real both]; rfl)
  · cases v with
    | list r => exact absurd rfl (hn r w)
    | charSet A =>
      show (match Prim.charSetElement τ (F.val w) with | some s => .ok (A.contains s) | none => badTest : Except Fault Bool) = _
      rw [charSetElement_both h hR both]; rfl
    | text s | str s => cases w with
      | sym r => rw [List.map_cons, List.map_cons, F.both_sym both]; rfl
      | real x => rw [List.map_cons, List.map_cons, F.both_real both]; rfl
      | math x => cases x with
        | int n => cases n <;> rfl
        | _ => rfl
      | _ => rfl
    | sym r => rw [List.map_cons, F.both_sym both]; rfl
    | real x => rw [List.map_cons, F.both_real both]; rfl
    | _ => rfl
  · rw [more]; exact more _ _ _ _ _

theorem listHas_says (h : Fills M F R) (hF : F.Knows K) : Says F R (List.map F.val) K.listHas Machine.listHas := by
  intro vs σ τ hR
  unfold Knowledge.listHas
  split
  · next r v =>
    refine orRefuse_same (c := isAmong (F.val v) (M.elems τ (F.addr r))) (fun b hb => ?_) fun both => by rw [hF.both both]; exact isOneOf_nothing v _
    rw [h.elems r hR, isOneOf_sound hF (toOption_ok hb)]
  · next hn =>
    refine ⟨fun b hb => ?_, fun why fails he => ?_⟩
    case refine_2 =>
      have is : isLimit why = false := by
        unfold Machine.listHas at he
        split at he <;> first
          | (cases he; done)
          | (cases he; rfl)
          | (split at he <;> cases he; rfl)
      rw [listHas_both h hR (Filling.both_of is fails) hn]; exact he
    unfold Machine.listHas at hb
    split at hb
    · next r v => exact absurd rfl (hn r v)
    · next A v =>
      split at hb
      · next s hs =>
        show (match Prim.charSetElement τ (F.val v) with | some s => .ok (A.contains s) | none => badTest : Except Fault Bool) = _
        rw [charSetElement_sound h hR hs]; exact hb
      · cases hb
    · exact hb
    · exact hb
    · exact hb
    · exact hb
    · cases hb

/-! ### By value -/

theorem isItByValue_sound (hF : F.Knows K) {v w : Value M} {b : Bool} (h : K.isItByValue v w = .ok b) : isSameByValue (F.val v) (F.val w) = b := by
  unfold Knowledge.isItByValue at h
  split at h
  · next hs => cases h; exact Knowledge.sameIn_sound hF hs
  · next hm =>
    obtain ⟨hv, hw⟩ := Bool.or_eq_false_iff.1 hm
    exact (isSameByValue_other (isMathematical_false hv) (isMathematical_false hw)).trans (isIt_sound hF h)
  · split at h
    · next hq =>
      rw [Bool.and_eq_true] at hq
      obtain ⟨a, ha⟩ := isQuantity_sound hF hq.1
      obtain ⟨b, hb⟩ := isQuantity_sound hF hq.2
      rw [← coincide_sound hF ha hb h, ha, hb]; rfl
    · cases h

theorem isOneOfByValue_sound (hF : F.Knows K) {v : Value M} : ∀ {ws : List (Value M)} {b : Bool}, K.isOneOfByValue v ws = .ok b →
    isAmongByValue (F.val v) (ws.map F.val) = b
  | [], _, h => by cases h; rfl
  | w :: ws, b, h => by
    unfold Knowledge.isOneOfByValue at h
    split at h
    · next hs => cases h; simp only [List.map_cons, isAmongByValue, isItByValue_sound hF hs]
    · next hs => simp only [List.map_cons, isAmongByValue, isItByValue_sound hF hs]; exact isOneOfByValue_sound hF h
    · cases h

theorem isOneOfByValue_nothing (v : Value M) : ∀ ws : List (Value M), ((Knowledge.nothing : Knowledge M.toSorts).isOneOfByValue v ws).toOption.isSome = true
  | [] => rfl
  | w :: ws => by
    unfold Knowledge.isOneOfByValue
    rw [show (Knowledge.nothing : Knowledge M.toSorts).isItByValue v w = .ok (sameIn true v w) by unfold Knowledge.isItByValue; rw [sameIn_nothing]]
    split
    · rfl
    · exact isOneOfByValue_nothing v ws
    · next hn => cases hn

theorem firstIsAmongByValue_says (hF : F.Knows K) : Says F R (List.map F.val) K.firstIsAmongByValue Machine.firstIsAmongByValue := by
  intro vs σ τ _
  cases vs with
  | nil => exact .fails
  | cons v vs => exact orRefuse_same (fun _ hb => isOneOfByValue_sound hF (toOption_ok hb)) fun both => by rw [hF.both both]; exact isOneOfByValue_nothing v vs

theorem compareOrderByValue_says (hF : F.Knows K) (op : Compare) : Says F R (List.map F.val) (K.compareOrderByValue op) (Machine.compareTwoByValue op) := by
  intro vs σ τ _
  refine ⟨fun b hb => ?_, fun why fails he => ?_⟩
  · unfold Knowledge.compareOrderByValue at hb
    cases hc : Machine.compareTwoByValue op vs σ with
    | ok c =>
      rw [hc] at hb
      simp only at hb
      split at hb <;> cases hb
      next seen =>
      have seen := fun v hv => hF.hides (Bool.not_eq_true _ ▸ List.any_eq_false.1 seen v hv)
      rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
        | (cases hc; done)
        | exact compareByValue_sound (seen v (.head _)) (seen w (.tail _ (.head _))) hc
    | error e =>
      rw [hc] at hb
      rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
        | (cases hb; done)
        | skip
      simp only at hb
      split at hb <;> cases hb
      next hi => exact (inThisOrder_sound hF hi).2
  · rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
      | exact he
      | skip
    unfold Knowledge.compareOrderByValue at he
    rw [show Machine.compareTwoByValue op [v, w] σ = compareByValue op v w from rfl] at he
    cases hc : compareByValue op v w with
    | ok c =>
      rw [hc] at he
      simp only at he
      split at he <;> cases he
      next hidden => rw [hF.both fails] at hidden; simp only [List.any_cons, isHidden_none, List.any_nil, Bool.or_self] at hidden; cases hidden
    | error =>
      rw [hc] at he
      simp only at he
      split at he <;> cases he
      obtain ⟨known, e⟩ := known_of_reason hF fails
      rw [e]
      exact (compareByValue_known op known.head known.tail.head).trans hc

/-- A value that isn't in a List is looked for as elsewhere. -/
theorem listHasByValue_other {vs : List (Value M)} (hn : ∀ r v, vs ≠ [.list r, v]) (σ : M.Store) : Machine.listHasByValue vs σ = Machine.listHas vs σ := by
  unfold Machine.listHasByValue
  split
  · exact absurd rfl (hn _ _)
  · rfl

/-- What is a List was one, or it is hidden. -/
theorem list_of_val {v : Value M} {r : Ref} (h : F.val v = .list r) : (∃ r', v = .list r') ∨ ∃ x, v = .real x := by
  cases v <;> first
    | exact .inl ⟨_, rfl⟩
    | exact .inr ⟨_, rfl⟩
    | (cases h; done)
    | (obtain ⟨w, e⟩ := F.val_sym_lang _; have := w.isLanguageValue; rw [← e, h] at this; cases this)

theorem listHasByValue_says (h : Fills M F R) (hF : F.Knows K) : Says F R (List.map F.val) K.listHasByValue Machine.listHasByValue := by
  intro vs σ τ hR
  unfold Knowledge.listHasByValue
  split
  · next r v =>
    refine orRefuse_same (c := isAmongByValue (F.val v) (M.elems τ (F.addr r))) (fun b hb => ?_) fun both => by rw [hF.both both]; exact isOneOfByValue_nothing v _
    rw [h.elems r hR, isOneOfByValue_sound hF (toOption_ok hb)]
  · next hn =>
    by_cases hx : ∃ y x, vs = [.real y, x]
    · -- a real number contains nothing, and what a mark hides may be a List
      obtain ⟨y, x, rfl⟩ := hx
      refine .fails fun both => ?_
      rw [List.map_cons, F.both_real both]; rfl
    · rw [listHasByValue_other fun r v e => ?_]
      · exact listHas_says h hF vs hR
      obtain ⟨w, ws, rfl, hw, e⟩ := List.map_eq_cons_iff.1 e
      obtain ⟨x, xs, rfl, _, e⟩ := List.map_eq_cons_iff.1 e
      obtain rfl := List.map_eq_nil_iff.1 e
      rcases list_of_val hw with ⟨r', rfl⟩ | ⟨y, rfl⟩
      · exact hn r' x rfl
      · exact hx ⟨y, x, rfl⟩

mutual
/-- spec 025 FR2: what is said of a condition with unknowns is so with any values in their place. -/
theorem test_alike (h : Fills M F R) (hF : F.Knows K) : ∀ (c : Test) {σ τ : M.Store}, R σ τ → Alike F R id (K.test E L c σ) (Machine.test (F.env E) (F.locals L) c τ)
  | .is a b, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalAll_alike h hF _ hR) (areSame_says hF)
  | .isOneOf a bs, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalAll_alike h hF _ hR) (firstIsAmong_says hF)
  | .isA e t, _, _, hR => by
    simp only [Knowledge.test, Machine.test, isAOf]
    exact about_alike (eval_alike h hF e hR) fun v _ _ hR => orRefuse_same (fun _ hb => isOf_sound h hF hR (toOption_ok hb)) fun both => by rw [hF.both both]; exact isOf_nothing _ v
  | .compare op a b, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalAll_alike h hF _ hR) (compareOrder_says hF op)
  | .not c, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact negate_alike (test_alike h hF c hR)
  | .and cs, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact testAll_alike h hF cs hR
  | .or cs, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact testAny_alike h hF cs hR
  | .implies c d, _, _, hR => by
    simp only [Knowledge.test, Machine.test]
    exact ifFalse_alike (ifTrue_alike (test_alike h hF c hR) fun hR => test_alike h hF d hR) fun hR => Alike.ok (a := true) hR
  | .isPresent e, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalArgs_alike h hF [e] hR) onePresent_says
  | .hasField e f, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact about_alike (eval_alike h hF e hR) (hasFieldOf_says h hF f)
  | .hasSlot e f, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact about_alike (eval_alike h hF e hR) (hasSlotOf_says h hF f)
  | .hasInternalMethod e m, _, _, hR => by
    simp only [Knowledge.test, Machine.test]
    exact about_alike (eval_alike h hF e hR) (hasMethod_says h hF m)
  | .contains a b, _, _, hR => by simp only [Knowledge.test, Machine.test, containsOf]; exact aboutAll_alike (evalAll_alike h hF _ hR) (listHas_says h hF)
  | .isInstanceOf e alts, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact about_alike (eval_alike h hF e hR) (isOneOfAlts_says hF alts)
  | .pred p es, _, _, hR => by
    simp only [Knowledge.test, Machine.test]
    exact aboutAll_alike (evalAll_alike h hF es hR) fun vs _ _ hR => Knowledge.asks_same h hF hR p vs
  | .isByValue a bs, _, _, hR => by
    simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalAll_alike h hF _ hR) (firstIsAmongByValue_says hF)
  | .isAByValue e t, _, _, hR => by
    simp only [Knowledge.test, Machine.test]
    exact about_alike (eval_alike h hF e hR) fun v _ _ hR => orRefuse_same (fun _ hb => Knowledge.isAIn_sound h hF hR hb) fun both => by rw [hF.both both]; exact isAIn_nothing true _ v
  | .compareByValue op a b, _, _, hR => by
    simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalAll_alike h hF _ hR) (compareOrderByValue_says hF op)
  | .containsByValue xs x, _, _, hR => by
    simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalAll_alike h hF _ hR) (listHasByValue_says h hF)
theorem testAll_alike (h : Fills M F R) (hF : F.Knows K) : ∀ (cs : List Test) {σ τ : M.Store}, R σ τ →
    Alike F R id (K.testAll E L cs σ) (Machine.testAll (F.env E) (F.locals L) cs τ)
  | [], _, _, hR => by simp only [Knowledge.testAll, Machine.testAll]; exact Alike.ok (a := true) hR
  | c :: cs, _, _, hR => by
    simp only [Knowledge.testAll, Machine.testAll]
    exact ifTrue_alike (test_alike h hF c hR) fun hR => testAll_alike h hF cs hR
theorem testAny_alike (h : Fills M F R) (hF : F.Knows K) : ∀ (cs : List Test) {σ τ : M.Store}, R σ τ →
    Alike F R id (K.testAny E L cs σ) (Machine.testAny (F.env E) (F.locals L) cs τ)
  | [], _, _, hR => by simp only [Knowledge.testAny, Machine.testAny]; exact Alike.ok (a := false) hR
  | c :: cs, _, _, hR => by
    simp only [Knowledge.testAny, Machine.testAny]
    exact ifFalse_alike (test_alike h hF c hR) fun hR => testAny_alike h hF cs hR
end

end Facts
