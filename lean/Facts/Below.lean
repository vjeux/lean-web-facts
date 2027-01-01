import Facts.Asking
import Facts.Comes
import Facts.Step

/-!
# The activations below

A piece of a run, such as the call of a function, goes on in the same way whatever called it (spec 020 FR5), when what is below makes no difference to what its steps ask (`Facts.Asking`).

`step_onto` says that a step of the piece alone is its step with others below it, when it isn't a stop, whatever local of these gets what the piece returns. Of a stop it says nothing: the
piece may look for something that is below it, such as an activation that can throw the error for a limit, or call an algorithm that its program leaves open.
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

section
variable {M : Model} {P : Machine.Program} {below : List (Frame M.toSorts)}

/-! ## What is evaluated -/

/-- `y` is the same as `x`, unless `x` fails, and not for a limit: then it may have looked for something that is below. -/
inductive Gives {α : Type} (x y : Res M α) : Prop where
  | of_eq (h : y = x)
  | fails {why : Fault} {σ : M.Store} (h : x = .fail why σ) (is : isLimit why = false)

theorem Gives.refl {α : Type} (x : Res M α) : Gives x x := .of_eq rfl

/-- What goes on with a result goes on alike, when it does nothing with a failure. -/
theorem Gives.with {α β : Type} {x y : Res M α} {f g : Res M α → Res M β} (h : Gives x y) (hf : ∀ a σ, Gives (f (.ok a σ)) (g (.ok a σ)))
    (fails : ∀ why σ, f (.fail why σ) = .fail why σ ∧ g (.fail why σ) = .fail why σ := by exact fun _ _ => ⟨rfl, rfl⟩) : Gives (f x) (g y) := by
  cases h with
  | of_eq h =>
    rw [h]
    cases x with
    | ok a σ => exact hf a σ
    | fail why σ => exact .of_eq ((fails why σ).2.trans (fails why σ).1.symm)
  | fails h is => rw [h]; exact .fails (fails _ _).1 is

theorem Gives.prependTo {v : Value M} {x y : Res M (List (Value M))} (h : Gives x y) : Gives (Machine.prependTo v x) (Machine.prependTo v y) := h.with fun _ _ => .refl _

theorem Gives.andThen {x y : Res M (Value M)} {f g : M.Store → Res M (List (Value M))} (h : Gives x y) (hf : ∀ σ, Gives (f σ) (g σ)) :
    Gives (Machine.andThen f x) (Machine.andThen g y) := h.with fun _ σ => (hf σ).prependTo

variable {defs : NameMap (List (AlgId × Def))} {index : Squash (Memo (defIn defs))} {fs gs : List (Frame M.toSorts)} {cx : List Ref} {ag : Ref}

theorem lookUp_over (σ : M.Store) (is : Value M → Bool) : ∀ rows : List (Lit × Lit), Prim.lookUp ⟨P.having defs index, gs, cx, ag⟩ is σ rows = Prim.lookUp ⟨P, fs, cx, ag⟩ is σ rows
  | [] => rfl
  | (k, v) :: rows => by
    unfold Prim.lookUp
    rw [show Prim.literal ⟨P.having defs index, gs, cx, ag⟩ σ k = Prim.literal ⟨P, fs, cx, ag⟩ σ k from rfl,
      show Prim.literal ⟨P.having defs index, gs, cx, ag⟩ σ v = Prim.literal ⟨P, fs, cx, ag⟩ σ v from rfl, lookUp_over σ is rows]

theorem isInRows_over (σ : M.Store) (is : Value M → Bool) : ∀ rows : List (Lit × Lit), Prim.isInRows ⟨P.having defs index, gs, cx, ag⟩ is σ rows = Prim.isInRows ⟨P, fs, cx, ag⟩ is σ rows
  | [] => rfl
  | (k, v) :: rows => by
    unfold Prim.isInRows
    rw [show Prim.literal ⟨P.having defs index, gs, cx, ag⟩ σ k = Prim.literal ⟨P, fs, cx, ag⟩ σ k from rfl, isInRows_over σ is rows]

/-- A primitive reads nothing of the activations below but what it asks. -/
theorem prim_over (stands : Stands P (P.having defs index)) (p : Notation.Prim) (quiet : ∀ q, primAsks p q = true → Sees P fs (P.having defs index) gs q) (vs : List (Value M)) (σ : M.Store) :
    Gives (Prim.run p ⟨P, fs, cx, ag⟩ vs σ) (Prim.run p ⟨P.having defs index, gs, cx, ag⟩ vs σ) := by
  have room (h : Sees P fs (P.having defs index) gs .operator) (op : BigIntOperator) (x y : Int) (f : M.Store → Res M (Value M)) :
      Prim.withRoom ⟨P.having defs index, gs, cx, ag⟩ op x y f σ = Prim.withRoom ⟨P, fs, cx, ag⟩ op x y f σ := by unfold Prim.withRoom; rw [h cx ag]
  cases p
  case add => refine .of_eq (?_ : Machine.Prim.add _ vs σ = Machine.Prim.add _ vs σ); unfold Machine.Prim.add; simp only [room (quiet .operator rfl)]
  case sub => refine .of_eq (?_ : Machine.Prim.sub _ vs σ = Machine.Prim.sub _ vs σ); unfold Machine.Prim.sub; simp only [room (quiet .operator rfl)]
  case mul => refine .of_eq (?_ : Machine.Prim.mul _ vs σ = Machine.Prim.mul _ vs σ); unfold Machine.Prim.mul; simp only [room (quiet .operator rfl)]
  case pow => refine .of_eq (?_ : Machine.Prim.pow _ vs σ = Machine.Prim.pow _ vs σ); unfold Machine.Prim.pow; simp only [room (quiet .operator rfl)]
  case tableValue =>
    refine .of_eq (?_ : Machine.Prim.tableValue _ vs σ = Machine.Prim.tableValue _ vs σ)
    unfold Machine.Prim.tableValue
    split
    · simp only
      split
      · exact lookUp_over σ _ _
      · rfl
    · rfl
  case evaluatedNode =>
    show Gives (Machine.Prim.evaluatedNode _ vs σ) (Machine.Prim.evaluatedNode _ vs σ)
    unfold Machine.Prim.evaluatedNode
    split
    · simp only
      split
      · next hv => rw [quiet .node rfl _ hv]; exact .refl _
      · exact .fails rfl rfl
    · exact .refl _
  case garbage => obtain rfl : gs = fs := quiet .garbage rfl; exact .of_eq rfl
  case newBuiltinFunction =>
    refine .of_eq (?_ : Machine.Prim.newBuiltinFunction _ vs σ = Machine.Prim.newBuiltinFunction _ vs σ)
    unfold Machine.Prim.newBuiltinFunction
    split
    · next v r =>
      have same : Machine.Prim.isConstructorSteps ⟨P.having defs index, gs, cx, ag⟩ v = Machine.Prim.isConstructorSteps ⟨P, fs, cx, ag⟩ v := by
        cases v <;> first | rfl | exact stands.isConstructor _
      simp only [same]; rfl
    · rfl
  all_goals exact .of_eq rfl

mutual
theorem isAIn_over (σ : M.Store) (byValue : Bool) : ∀ (t : Ty) (v : Value M), isAIn byValue ⟨P.having defs index, gs, cx, ag⟩ σ t v = isAIn byValue ⟨P, fs, cx, ag⟩ σ t v
  | .any, _ | .undefined, _ | .null, _ | .boolean, _ | .string, _ | .symbol, _ | .number, _ | .bigint, _ | .object, _ | .node _, _ | .errorObject _, _ | .withSlot _, _ => by
    simp only [isAIn]
  | .record _, _ | .kind _, _ | .lit _, _ => by simp only [isAIn]; rfl
  | .recordWith ns ts, v => by simp only [isAIn, fieldsAreIn_over σ byValue]
  | .listOf t, v | .nonEmptyListOf t, v | .completion _ t, v => by simp only [isAIn, isAIn_over σ byValue t]
  | .either ts, v => by simp only [isAIn, isAnyOfIn_over σ byValue ts]
  | .butNot t u, v => by simp only [isAIn, isAIn_over σ byValue t, isAIn_over σ byValue u]
  | .interval t lo hi, v => by simp only [isAIn, isAIn_over σ byValue t]; rfl
theorem isAnyOfIn_over (σ : M.Store) (byValue : Bool) : ∀ (ts : List Ty) (v : Value M), isAnyOfIn byValue ⟨P.having defs index, gs, cx, ag⟩ σ ts v = isAnyOfIn byValue ⟨P, fs, cx, ag⟩ σ ts v
  | [], _ => by simp only [isAnyOfIn]
  | t :: ts, v => by simp only [isAnyOfIn, isAIn_over σ byValue t, isAnyOfIn_over σ byValue ts]
theorem fieldsAreIn_over (σ : M.Store) (byValue : Bool) (r : Ref) : ∀ (ns : List Name) (ts : List Ty),
    fieldsAreIn byValue ⟨P.having defs index, gs, cx, ag⟩ σ r ns ts = fieldsAreIn byValue ⟨P, fs, cx, ag⟩ σ r ns ts
  | n :: ns, t :: ts => by simp only [fieldsAreIn, isAIn_over σ byValue t, fieldsAreIn_over σ byValue r ns ts]
  | [], [] | [], _ :: _ | _ :: _, [] => by simp only [fieldsAreIn]
end

/-- And so does a predicate. -/
theorem predicate_over (p : Notation.Pred) (quiet : ∀ q, predAsks p q = true → Sees P fs (P.having defs index) gs q) (vs : List (Value M)) (σ : M.Store) :
    predicate ⟨P.having defs index, gs, cx, ag⟩ σ p vs = predicate ⟨P, fs, cx, ag⟩ σ p vs := by
  unfold predicate
  split
  all_goals first
    | rfl
    | (simp only; split <;> first | exact isInRows_over σ _ _ | rfl)
    | exact congrArg Except.ok (quiet .json rfl)
    | exact congrArg Except.ok (quiet .joined rfl _)
    | exact congrArg Except.ok (quiet .sorted rfl)
    | exact congrArg Except.ok (quiet .copied rfl)
    | exact congrArg Except.ok (quiet .directEval rfl)
    | exact congrArg Except.ok (quiet .caught rfl _)

/-- What is asked of one of two parts has to have the same answer. -/
theorem quiet_or {a b : Asked → Bool} (quiet : ∀ q, (a q || b q) = true → Sees P fs (P.having defs index) gs q) :
    (∀ q, a q = true → Sees P fs (P.having defs index) gs q) ∧ ∀ q, b q = true → Sees P fs (P.having defs index) gs q :=
  ⟨fun q h => quiet q (by rw [h]; rfl), fun q h => quiet q (by rw [h, Bool.or_true])⟩

mutual
/-- spec 020 FR5: when an expression has a value, it has the same one with other activations below. -/
theorem eval_over (stands : Stands P (P.having defs index)) (L : Locals M) : ∀ (e : Exp) (σ : M.Store), (∀ q, expAsks q e = true → Sees P fs (P.having defs index) gs q) →
    Gives (eval ⟨P, fs, cx, ag⟩ L e σ) (eval ⟨P.having defs index, gs, cx, ag⟩ L e σ)
  | .var i, σ, _ | .lit _, σ, _ | .closure _ _, σ, _ => by simp only [eval]; exact .of_eq rfl
  | .list es, σ, quiet | .record _ _ es, σ, quiet => by simp only [eval]; exact (evalAll_over stands L es σ quiet).with fun _ _ => .refl _
  | .field e f, σ, quiet => by simp only [eval]; exact (eval_over stands L e σ quiet).with fun _ _ => .of_eq rfl
  | .index e i, σ, quiet => by
    have ⟨he, hi⟩ := quiet_or quiet
    simp only [eval]
    refine (eval_over stands L e σ he).with fun v σ => ?_
    simp only [getElement]
    split
    · exact (eval_over stands L i σ hi).with fun _ _ => .refl _
    · exact .refl _
  | .prim p es, σ, quiet => by
    have ⟨hp, he⟩ := quiet_or quiet
    simp only [eval]
    exact (evalArgs_over stands L es σ he).with fun vs σ => prim_over stands p hp vs σ
  | .byValue p es, σ, quiet => by
    have ⟨hp, he⟩ := quiet_or quiet
    simp only [eval]
    exact (evalArgs_over stands L es σ he).with fun vs σ => prim_over stands p hp _ σ
  | .elements e, σ, quiet | .asCompletion e, σ, quiet => by simp only [eval]; exact (eval_over stands L e σ quiet).with fun _ _ => .refl _
  | .earlyErrors e, σ, quiet => by
    have rules (tree : Ref) : ∀ ns : List ParseNode, earlyErrorClosures (M := M) (P.having defs index) tree ns = earlyErrorClosures P tree ns := by
      intro ns
      induction ns with
      | nil => rfl
      | cons n ns ih => unfold earlyErrorClosures; rw [ih]
    simp only [eval]
    exact (eval_over stands L e σ quiet).with fun v σ => .of_eq (by cases v <;> first | rfl | (next t n => simp only [earlyErrorsOf, earlyErrorsIn, rules]))
  | .childNodes es, σ, quiet => by simp only [eval]; exact (evalArgs_over stands L es σ quiet).with fun _ _ => .refl _
  | .parse a b, σ, quiet => by
    have ⟨hq, h⟩ := quiet_or quiet
    have ⟨ha, hb⟩ := quiet_or h
    simp only [eval]
    refine ((eval_over stands L a σ ha).andThen fun σ => (eval_over stands L b σ hb).andThen fun σ => .refl _).with fun vs σ => .of_eq ?_
    have text (s : M.Str) (goal : Name) (σ : M.Store) : parseText ⟨P.having defs index, gs, cx, ag⟩ s goal σ = parseText ⟨P, fs, cx, ag⟩ s goal σ := by
      unfold parseText; rw [show isStrictEval (P.having defs index) gs = isStrictEval P fs from hq .strictEval rfl]
    unfold parseValues
    split <;> simp only [text]
  | .same how a b, σ, quiet => by
    have ⟨ha, hb⟩ := quiet_or quiet
    simp only [eval]
    exact ((eval_over stands L a σ ha).andThen fun σ => (eval_over stands L b σ hb).andThen fun σ => .refl _).with fun _ _ => .refl _
theorem evalAll_over (stands : Stands P (P.having defs index)) (L : Locals M) : ∀ (es : List Exp) (σ : M.Store), (∀ q, allAsk q es = true → Sees P fs (P.having defs index) gs q) →
    Gives (evalAll ⟨P, fs, cx, ag⟩ L es σ) (evalAll ⟨P.having defs index, gs, cx, ag⟩ L es σ)
  | [], σ, _ => by simp only [evalAll]; exact .refl _
  | e :: es, σ, quiet => by
    have ⟨he, hs⟩ := quiet_or quiet
    simp only [evalAll]
    exact (eval_over stands L e σ he).andThen fun σ => evalAll_over stands L es σ hs
theorem evalArgs_over (stands : Stands P (P.having defs index)) (L : Locals M) : ∀ (es : List Exp) (σ : M.Store), (∀ q, allAsk q es = true → Sees P fs (P.having defs index) gs q) →
    Gives (evalArgs ⟨P, fs, cx, ag⟩ L es σ) (evalArgs ⟨P.having defs index, gs, cx, ag⟩ L es σ)
  | [], σ, _ => by simp only [evalArgs]; exact .refl _
  | e :: es, σ, quiet => by
    have ⟨he, hs⟩ := quiet_or quiet
    have rest (σ : M.Store) := evalArgs_over stands L es σ hs
    have first := (eval_over stands L e σ he).andThen rest
    cases e with
    | var i => simp only [evalArgs]; exact (rest σ).prependTo
    | _ => simp only [evalArgs]; exact first
end

mutual
/-- And so does a condition. -/
theorem test_over (stands : Stands P (P.having defs index)) (L : Locals M) : ∀ (c : Test) (σ : M.Store), (∀ q, testAsks q c = true → Sees P fs (P.having defs index) gs q) →
    Gives (test ⟨P, fs, cx, ag⟩ L c σ) (test ⟨P.having defs index, gs, cx, ag⟩ L c σ)
  | .is a b, σ, quiet | .compare _ a b, σ, quiet | .contains a b, σ, quiet | .compareByValue _ a b, σ, quiet | .containsByValue a b, σ, quiet => by
    simp only [test]; exact (evalAll_over stands L [a, b] σ quiet).with fun _ _ => .refl _
  | .isOneOf a bs, σ, quiet | .isByValue a bs, σ, quiet => by simp only [test]; exact (evalAll_over stands L (a :: bs) σ quiet).with fun _ _ => .refl _
  | .isA a t, σ, quiet => by
    simp only [test]
    exact (eval_over stands L a σ quiet).with fun v σ => .of_eq (congrArg (fun b => Res.ok b σ) (isAIn_over σ false t v))
  | .isAByValue a t, σ, quiet => by
    simp only [test]
    exact (eval_over stands L a σ quiet).with fun v σ => .of_eq (congrArg (fun b => Res.ok b σ) (isAIn_over σ true t v))
  | .hasField a _, σ, quiet | .hasSlot a _, σ, quiet | .isInstanceOf a _, σ, quiet => by simp only [test]; exact (eval_over stands L a σ quiet).with fun _ _ => .refl _
  | .hasInternalMethod a _, σ, quiet => by simp only [test]; exact (eval_over stands L a σ quiet).with fun _ _ => .of_eq rfl
  | .isPresent a, σ, quiet => by simp only [test]; exact (evalArgs_over stands L [a] σ quiet).with fun _ _ => .refl _
  | .not c, σ, quiet => by simp only [test]; exact (test_over stands L c σ quiet).with fun _ _ => .refl _
  | .and cs, σ, quiet => by simp only [test]; exact testAll_over stands L cs σ quiet
  | .or cs, σ, quiet => by simp only [test]; exact testAny_over stands L cs σ quiet
  | .implies c d, σ, quiet => by
    have ⟨hc, hd⟩ := quiet_or quiet
    simp only [test]
    refine Gives.with (f := ifFalse fun σ => .ok true σ) (g := ifFalse fun σ => .ok true σ) ((test_over stands L c σ hc).with fun b σ => ?_) fun _ _ => .refl _
    cases b with
    | true => exact test_over stands L d σ hd
    | false => exact .refl _
  | .pred p es, σ, quiet => by
    have ⟨hp, he⟩ := quiet_or quiet
    simp only [test]
    exact (evalAll_over stands L es σ he).with fun vs σ => .of_eq (congrArg (Res.ofExcept σ) (predicate_over p hp vs σ))
theorem testAll_over (stands : Stands P (P.having defs index)) (L : Locals M) : ∀ (cs : List Test) (σ : M.Store), (∀ q, testsAsk q cs = true → Sees P fs (P.having defs index) gs q) →
    Gives (testAll ⟨P, fs, cx, ag⟩ L cs σ) (testAll ⟨P.having defs index, gs, cx, ag⟩ L cs σ)
  | [], σ, _ => by simp only [testAll]; exact .refl _
  | c :: cs, σ, quiet => by
    have ⟨hc, hs⟩ := quiet_or quiet
    simp only [testAll]
    refine (test_over stands L c σ hc).with fun b σ => ?_
    cases b with
    | true => exact testAll_over stands L cs σ hs
    | false => exact .refl _
theorem testAny_over (stands : Stands P (P.having defs index)) (L : Locals M) : ∀ (cs : List Test) (σ : M.Store), (∀ q, testsAsk q cs = true → Sees P fs (P.having defs index) gs q) →
    Gives (testAny ⟨P, fs, cx, ag⟩ L cs σ) (testAny ⟨P.having defs index, gs, cx, ag⟩ L cs σ)
  | [], σ, _ => by simp only [testAny]; exact .refl _
  | c :: cs, σ, quiet => by
    have ⟨hc, hs⟩ := quiet_or quiet
    simp only [testAny]
    refine (test_over stands L c σ hc).with fun b σ => ?_
    cases b with
    | true => exact .refl _
    | false => exact testAny_over stands L cs σ hs
end

/-! ## Actions -/

section
variable (fs gs : List (Frame M.toSorts)) (realm : Ref)

theorem createObjects_callers : ∀ (is : List Intrinsic) (made : List (Name × Value M)) (σ : M.Store),
    Realm.createObjects ⟨P.having defs index, gs, cx, ag⟩ realm is made σ = Realm.createObjects ⟨P, fs, cx, ag⟩ realm is made σ
  | [], _, _ => rfl
  | _ :: is, _, _ => createObjects_callers is _ _

variable (objects : NameMap (Value M)) (proto : Option (Value M))

theorem tableProperties_callers : ∀ (ps : List PropertyDef) (made : List (Key M.toSorts × Property M.toSorts)),
    Realm.tableProperties ⟨⟨P.having defs index, gs, cx, ag⟩, realm, objects, proto⟩ ps made = Realm.tableProperties ⟨⟨P, fs, cx, ag⟩, realm, objects, proto⟩ ps made
  | [], _ => rfl
  | p :: ps, made => by
    funext σ
    simp only [Realm.tableProperties, tableProperties_callers ps]
    split
    · next p _ => cases p <;> rfl
    · rfl

mutual
theorem slotValue_callers : ∀ v : SlotValue,
    Realm.slotValue ⟨⟨P.having defs index, gs, cx, ag⟩, realm, objects, proto⟩ v = Realm.slotValue ⟨⟨P, fs, cx, ag⟩, realm, objects, proto⟩ v
  | .lit _ | .newSymbol _ => by funext σ; simp only [Realm.slotValue]; rfl
  | .implementation _ => by funext σ; simp only [Realm.slotValue]
  | .list vs | .record _ vs => by funext σ; simp only [Realm.slotValue, slotValues_callers vs]
theorem slotValues_callers : ∀ vs : List SlotValue,
    Realm.slotValues ⟨⟨P.having defs index, gs, cx, ag⟩, realm, objects, proto⟩ vs = Realm.slotValues ⟨⟨P, fs, cx, ag⟩, realm, objects, proto⟩ vs
  | [] => by funext σ; simp only [Realm.slotValues]
  | v :: vs => by funext σ; simp only [Realm.slotValues, slotValue_callers v, slotValues_callers vs]
end

theorem tableSlots_callers : ∀ (vs : List (Name × SlotValue)) (made : List (Name × Value M)),
    Realm.tableSlots ⟨⟨P.having defs index, gs, cx, ag⟩, realm, objects, proto⟩ vs made = Realm.tableSlots ⟨⟨P, fs, cx, ag⟩, realm, objects, proto⟩ vs made
  | [], _ => rfl
  | (_, v) :: vs, _ => by funext σ; simp only [Realm.tableSlots, slotValue_callers fs gs realm objects proto v, tableSlots_callers vs]

theorem fillAll_callers : ∀ is : List Intrinsic,
    Realm.fillAll ⟨⟨P.having defs index, gs, cx, ag⟩, realm, objects, proto⟩ is = Realm.fillAll ⟨⟨P, fs, cx, ag⟩, realm, objects, proto⟩ is
  | [] => rfl
  | i :: is => by
    funext σ
    have fill (o : Ref) : Realm.fill ⟨⟨P.having defs index, gs, cx, ag⟩, realm, objects, proto⟩ i o = Realm.fill ⟨⟨P, fs, cx, ag⟩, realm, objects, proto⟩ i o := by
      funext σ
      have slots := funext fun made => tableSlots_callers (P := P) (defs := defs) (index := index) (cx := cx) (ag := ag) fs gs realm objects proto i.slots made
      simp only [Realm.fill, slots, tableProperties_callers fs gs]
      rfl
    simp only [Realm.fillAll, fill, fillAll_callers is]

end

/-- `y` is the same as `x`, unless `x` fails, and not for a limit. -/
inductive ActsOver (x y : Acted M) : Prop where
  | of_eq (h : y = x)
  | fails {why : Fault} {σ : M.Store} (h : x = .fail why σ) (is : isLimit why = false)

/-- An action reads nothing of the activations below but what it asks. -/
theorem action_over (stands : Stands P (P.having defs index)) (a : Notation.Action) (quiet : ∀ q, instrAsks q (.act a []) = true → Sees P fs (P.having defs index) gs q) (vs : List (Value M)) (σ : M.Store) :
    ActsOver (Act.run a ⟨P, fs, cx, ag⟩ vs σ cx) (Act.run a ⟨P.having defs index, gs, cx, ag⟩ vs σ cx) := by
  cases a
  case takeGarbage => obtain rfl : gs = fs := quiet .garbage rfl; exact .of_eq rfl
  case createIntrinsics =>
    refine .of_eq (?_ : Act.createIntrinsics _ vs σ cx = Act.createIntrinsics _ vs σ cx)
    unfold Act.createIntrinsics
    split
    · split
      · simp only [Realm.createIntrinsics, createObjects_callers fs (gs), fillAll_callers fs (gs)]
      · rfl
    · rfl
  case setResumption =>
    show ActsOver (Act.setResumption _ vs σ cx) (Act.setResumption _ vs σ cx)
    unfold Act.setResumption
    split
    · next c a captured =>
      simp only
      cases hp : P.def? a with
      | none => exact .fails rfl rfl
      | some df => exact .of_eq (by rw [stands.has hp])
    · exact .of_eq rfl
  all_goals exact .of_eq rfl

/-! ## Searches -/

section
variable (stands : Stands P (P.having defs index)) {c : Test} (quiet : ∀ q, testAsks q c = true → Sees P fs (P.having defs index) gs q) (x : Nat)
include stands quiet

theorem seek_over (wanted : Bool) : ∀ (vs : List (Value M)) (L : Locals M) (σ : M.Store),
    Gives (seek ⟨P, fs, cx, ag⟩ c x wanted vs L σ) (seek ⟨P.having defs index, gs, cx, ag⟩ c x wanted vs L σ)
  | [], _, _ => .refl _
  | v :: vs, L, σ => by
    simp only [seek]
    cases test_over stands (fs := fs) (gs := gs) (cx := cx) (ag := ag) (setLocal L x v) c σ quiet with
    | fails h is => rw [h]; exact .fails rfl is
    | of_eq h =>
      rw [h]
      cases test ⟨P, fs, cx, ag⟩ (setLocal L x v) c σ with
      | fail => exact .refl _
      | ok b σ => cases b <;> cases wanted <;> first | exact .refl _ | exact seek_over _ vs _ σ

theorem seekOne_over : ∀ (vs : List (Value M)) (found : Option (Value M)) (L : Locals M) (σ : M.Store),
    Gives (seekOne ⟨P, fs, cx, ag⟩ c x vs found L σ) (seekOne ⟨P.having defs index, gs, cx, ag⟩ c x vs found L σ)
  | [], _, _, _ => .refl _
  | v :: vs, found, L, σ => by
    simp only [seekOne]
    cases test_over stands (fs := fs) (gs := gs) (cx := cx) (ag := ag) (setLocal L x v) c σ quiet with
    | fails h is => rw [h]; exact .fails rfl is
    | of_eq h =>
      rw [h]
      cases test ⟨P, fs, cx, ag⟩ (setLocal L x v) c σ with
      | fail => exact .refl _
      | ok b σ => cases b <;> cases found <;> first | exact .refl _ | exact seekOne_over vs _ _ σ

theorem seekFirst_over : ∀ (vs : List (Value M)) (L : Locals M) (σ : M.Store),
    Gives (seekFirst ⟨P, fs, cx, ag⟩ c x vs L σ) (seekFirst ⟨P.having defs index, gs, cx, ag⟩ c x vs L σ)
  | [], _, _ => .refl _
  | v :: vs, L, σ => by
    simp only [seekFirst]
    cases test_over stands (fs := fs) (gs := gs) (cx := cx) (ag := ag) (setLocal L x v) c σ quiet with
    | fails h is => rw [h]; exact .fails rfl is
    | of_eq h =>
      rw [h]
      cases test ⟨P, fs, cx, ag⟩ (setLocal L x v) c σ with
      | fail => exact .refl _
      | ok b σ => cases b <;> first | exact .refl _ | exact seekFirst_over vs _ σ

theorem seekNext_over (r : Nat) : ∀ (most : Nat) (L : Locals M) (σ : M.Store),
    Gives (seekNext ⟨P, fs, cx, ag⟩ c x r most L σ) (seekNext ⟨P.having defs index, gs, cx, ag⟩ c x r most L σ)
  | 0, _, _ => .refl _
  | most + 1, L, σ => by
    unfold seekNext
    split
    · next v rest _ =>
      simp only
      cases test_over stands (fs := fs) (gs := gs) (cx := cx) (ag := ag) (setLocal (setLocal L r rest) x v) c σ quiet with
      | fails h is => rw [h]; exact .fails rfl is
      | of_eq h =>
        rw [h]
        cases test ⟨P, fs, cx, ag⟩ (setLocal (setLocal L r rest) x v) c σ with
        | fail => exact .refl _
        | ok b σ => cases b <;> first | exact .refl _ | exact seekNext_over r most _ σ
    · exact .refl _
    · exact .refl _

theorem lookFor_over (L : Locals M) (what : Search) {xs : Exp} (hx : ∀ q, expAsks q xs = true → Sees P fs (P.having defs index) gs q) (σ : M.Store) :
    Gives (lookFor ⟨P, fs, cx, ag⟩ L what x xs c σ) (lookFor ⟨P.having defs index, gs, cx, ag⟩ L what x xs c σ) := by
  refine Gives.with (f := find _ L what c x) (g := find _ L what c x) ((eval_over stands L (.elements xs) σ hx).with fun _ _ => .refl _) fun vs σ => ?_
  cases what <;> first | exact seek_over stands quiet x _ vs L σ | exact seekOne_over stands quiet x vs none L σ

theorem lookForFirst_over (L : Locals M) (r : Nat) {xs : Exp} (hx : ∀ q, expAsks q xs = true → Sees P fs (P.having defs index) gs q) (σ : M.Store) :
    Gives (lookForFirst ⟨P, fs, cx, ag⟩ L x r xs c σ) (lookForFirst ⟨P.having defs index, gs, cx, ag⟩ L x r xs c σ) := by
  refine Gives.with (f := goToFirst _ L c x r) (g := goToFirst _ L c x r) (eval_over stands L (.elements xs) σ hx) fun v σ => ?_
  simp only [goToFirst]
  split
  · exact (seekFirst_over stands quiet x _ L σ).with fun _ _ => .refl _
  · exact .refl _

end

/-! ## Steps -/

/-- The same configuration with these activations below its own. -/
def _root_.Ecma.Machine.Config.over {H : HostOps M} (c : Config M H) (below : List (Frame M.toSorts)) : Config M H := { c with frames := c.frames ++ below }

/-- The local that gets what these activations return in the end, in the one that is below them; `d` is the one where there are none. -/
def returnsTo : List (Frame M.toSorts) → (d : Nat) → Nat
  | [], d => d
  | .alg _ _ _ d :: fs, _ | .resumed _ d :: fs, _ => returnsTo fs d

theorem returnsTo_append : ∀ (gs fs : List (Frame M.toSorts)) (d : Nat), returnsTo (gs ++ fs) d = returnsTo fs (returnsTo gs d)
  | [], _, _ => rfl
  | .alg _ _ _ d :: gs, fs, _ | .resumed _ d :: gs, fs, _ => returnsTo_append gs fs d

theorem onto_over (below : List (Frame M.toSorts)) : ∀ fs : List (Frame M.toSorts), onto (returnsTo fs 0) below fs = fs ++ below
  | [] => rfl
  | .alg a pc L d :: fs | .resumed c d :: fs => by
    cases fs with
    | nil => rfl
    | cons f fs => have := onto_over below (f :: fs); cases f <;> exact congrArg (_ :: ·) this

/-- The same configuration with these activations below its own, where the last one returns into their local `to`. -/
def _root_.Ecma.Machine.Config.onto {H : HostOps M} (c : Config M H) (to : Nat) (below : List (Frame M.toSorts)) : Config M H := { c with frames := Facts.onto to below c.frames }

theorem _root_.Ecma.Machine.Config.onto_over {H : HostOps M} (c : Config M H) (below : List (Frame M.toSorts)) : c.onto (returnsTo c.frames 0) below = c.over below := by
  unfold Config.onto Config.over; rw [Facts.onto_over]

variable {to : Nat} {Q : Machine.Program}

/-- What a step gives when these activations are below, and the last one of its own returns into their local `to`: the same, with these below it. When the piece of the run is done, its value
goes there. Where it would return alone, into the local `d`, is the same for the whole run. Of a stop nothing is said, but when `limits` asks for it: then a stop at a limit is the same one. -/
inductive StepOver {H : HostOps M} (below : List (Frame M.toSorts)) (to : Nat) (limits : Bool) (d : Nat) : StepResult M H → StepResult M H → Prop where
  | next {c : Config M H} (hd : returnsTo c.frames 0 = d) : StepOver below to limits d (.next c) (.next (c.onto to below))
  | needs {c : Config M H} {f g : H.Choice → Option (Config M H)} (h : ∀ x, g x = (f x).map (·.onto to below)) (hd : ∀ x c', f x = some c' → returnsTo c'.frames 0 = d) :
      StepOver below to limits d (.needs c f) (.needs (c.onto to below) g)
  | done {v : Value M} {c : Config M H} : StepOver below to limits d (.done v c) (returnValue to below c.context c.agent c.host c.steps v c.store)
  | stop {why : Stop} {c : Config M H} {y : StepResult M H} (h : limits = true → stopsAtLimit why = true → y = .stop why (c.onto to below) ∧ returnsTo c.frames 0 = d) :
      StepOver below to limits d (.stop why c) y

theorem deliver_over : ∀ (fs : List (Frame M.toSorts)) (d : Nat) (v : Value M),
    (∃ gs, deliver fs d v = some gs ∧ deliver (onto to below fs) (toward to fs d) v = some (onto to below gs) ∧ returnsTo gs 0 = returnsTo fs d) ∨
      deliver fs d v = none ∧ deliver (onto to below fs) (toward to fs d) v = deliver below to v
  | [], _, _ => .inr ⟨rfl, rfl⟩
  | .alg .. :: _, _, _ => .inl ⟨_, rfl, rfl, rfl⟩
  | .resumed _ d :: fs, _, v => deliver_over fs d v

/-- An activation above a mark doesn't return into what is below the piece. -/
theorem toward_split {fs above : List (Frame M.toSorts)} {q : List (Frame M.toSorts) × Ref × Nat × List (Frame M.toSorts)} (h : split fs above = some q) (d : Nat) : toward to fs d = d := by
  cases fs with
  | nil => cases h
  | cons => rfl

theorem split_over : ∀ {fs above a : List (Frame M.toSorts)} {c : Ref} {d : Nat} {rest : List (Frame M.toSorts)}, split fs above = some (a, c, d, rest) →
    split (onto to below fs) above = some (a, c, toward to rest d, onto to below rest) ∧ ∀ d', returnsTo rest d = returnsTo fs d'
  | [], _, _, _, _, _, h => by cases h
  | .resumed .. :: _, _, _, _, _, _, h => by cases h; exact ⟨rfl, fun _ => rfl⟩
  | .alg a pc L d :: fs, above, _, _, _, _, h => by
    have h : split fs (.alg a pc L d :: above) = some _ := h
    refine ⟨?_, fun _ => (split_over h).2 d⟩
    show split (onto to below fs) (.alg a pc L (toward to fs d) :: above) = _
    rw [toward_split h]; exact (split_over h).1

/-- The activation that throws the error for a limit is the same one, when the piece has it. -/
theorem thrower_over (stands : Stands P Q) : ∀ {fs rest : List (Frame M.toSorts)} {d : Nat}, thrower P fs = some (rest, d) →
    thrower Q (onto to below fs) = some (onto to below rest, toward to rest d) ∧ ∀ d', returnsTo rest d = returnsTo fs d'
  | [], _, _, h => by cases h
  | .resumed .. :: _, _, _, h => by cases h
  | .alg _ _ _ d :: fs, _, _, h => by
    simp only [onto]
    unfold thrower at h ⊢
    split at h
    · next q hq =>
      rw [stands.has hq]
      split at h
      · next hl => cases h; simp only [hl]; exact ⟨trivial, fun _ => rfl⟩
      · next hl => simp only [hl]; exact ⟨(thrower_over stands h).1, fun _ => (thrower_over stands h).2 d⟩
      · cases h
    · cases h

section
variable {H : HostOps M} {limits : Bool} (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (h : H.State) (k : Nat) (p : StepPath)

theorem returnValue_over (v : Value M) (σ : M.Store) : StepOver below to limits (returnsTo fs dst) (returnValue dst fs cx ag h k v σ) (returnValue (toward to fs dst) (onto to below fs) cx ag h k v σ) := by
  unfold returnValue
  rcases deliver_over (to := to) (below := below) fs dst v with ⟨gs, h₁, h₂, hd⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
  · exact .next hd
  · exact .done

/-- What goes on with a result goes on alike, and stops at a failure. -/
theorem StepOver.with {α : Type} {x y : Res M α} {f g : Res M α → StepResult M H} (hx : Gives x y) (hf : ∀ a σ, StepOver below to limits (returnsTo fs dst) (f (.ok a σ)) (g (.ok a σ)))
    (fails : ∀ why σ, f (.fail why σ) = stopHere alg pc L dst fs cx ag h k p why σ ∧ g (.fail why σ) = stopHere alg pc L (toward to fs dst) (onto to below fs) cx ag h k p why σ :=
      by exact fun _ _ => ⟨rfl, rfl⟩) : StepOver below to limits (returnsTo fs dst) (f x) (g y) := by
  cases hx with
  | of_eq e =>
    rw [e]
    cases x with
    | ok a σ => exact hf a σ
    | fail why σ => rw [(fails why σ).1, (fails why σ).2]; exact .stop fun _ _ => ⟨rfl, rfl⟩
  | @fails why σ e is =>
    rw [e, (fails why σ).1]
    refine .stop fun _ l => ?_
    rw [show stopsAtLimit (why.stop alg p) = isLimit why by cases why <;> rfl, is] at l; cases l

/-- Ends a goal where both do the same, with others below. -/
macro "both_over" : tactic => `(tactic| first
  | exact .next rfl
  | exact .stop fun _ _ => ⟨rfl, rfl⟩
  | exact returnValue_over ..)

/-- What a call runs is the same in both programs, since no class of syntax and no schema is another one. -/
theorem resolve_over {defs : NameMap (List (AlgId × Def))} {index : Squash (Memo (defIn defs))} (stands : Stands P (P.having defs index)) {gs : List (Frame M.toSorts)} (σ : M.Store) (f : Callee)
    (vs : List (Value M)) : resolve ⟨P.having defs index, gs, cx, ag⟩ σ f vs = resolve ⟨P, fs, cx, ag⟩ σ f vs := by
  have method (m : Name) : ∀ (n : Nat) (k : Name), schemaMethod (P.having defs index) m n k = schemaMethod P m n k := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro k; unfold schemaMethod; simp only [ih]
  have args (a : AlgId) (this new : Value M) (ws : List (Value M)) : behaviourArgs (P.having defs index) a this new ws = behaviourArgs P a this new ws := by
    unfold behaviourArgs; rw [stands.isBehaviour]
  unfold resolve
  split
  case h_2 => simp only [method]
  case h_4 a _ _ =>
    show (match isBehaviour (P.having defs index) a with | true => _ | false => _) = match isBehaviour P a with | true => _ | false => _
    rw [stands.isBehaviour]
  case h_7 f this l new =>
    simp only
    split <;> first | rfl | (next a caps _ => exact congrArg (fun ws => Except.ok (⟨a, caps ++ ws, true⟩ : Target M)) (args a this new _))
  all_goals rfl

theorem call_over (stands : Stands P Q) {H : HostOps M} (h : H.State) (d : Nat) (f : Callee) (σ₀ σ : M.Store) (vs : List (Value M)) :
    StepOver below to limits (returnsTo fs dst) (callWith alg pc L dst fs cx ag k p ⟨P, fs, cx, ag⟩ H h d f σ₀ (.ok vs σ))
      (callWith alg pc L (toward to fs dst) (onto to below fs) cx ag k p ⟨Q, onto to below fs, cx, ag⟩ H h d f σ₀ (.ok vs σ)) := by
  obtain ⟨defs, index, rfl⟩ := stands.rest
  have start (q : Proc) (h : H.State) (x : Res M (List (Value M))) : StepOver below to limits (returnsTo fs dst) (started alg pc L dst fs cx ag h k p q d x)
      (started alg pc L (toward to fs dst) (onto to below fs) cx ag h k p q d x) := by
    cases x <;> both_over
  simp only [callWith]
  cases tooMuch σ cx f vs with
  | some which =>
    simp only
    rw [show callError ⟨P.having defs index, onto to below fs, cx, ag⟩ which alg σ = callError ⟨P, fs, cx, ag⟩ which alg σ from rfl]
    cases callError ⟨P, fs, cx, ag⟩ which alg σ <;> both_over
  | none =>
    simp only
    rw [resolve_over fs cx ag stands]
    cases resolve ⟨P, fs, cx, ag⟩ σ f vs with
    | error => both_over
    | ok t =>
      simp only [enter]
      cases hp : P.def? t.alg with
      | none => exact .stop fun _ l => by cases l
      | some df => rw [stands.has hp]; cases df with
        | proc q =>
          simp only
          cases bindArgs t.lenient q.params t.args σ with
          | fail => both_over
          | ok vs σ =>
            simp only [asked, stands.known hp]
            split
            · exact start q h _
            · both_over
        | host =>
          simp only
          cases H.op t.alg t.args k σ h with
          | value => both_over
          | call a args σ h =>
            simp only [answered]
            cases ha : P.def? a with
            | none => exact .stop fun _ l => by cases l
            | some df => rw [stands.has ha]; cases df with
              | proc q => exact start _ h _
              | host => both_over
          | stop => both_over
          | choose answer =>
            exact .needs (fun x => by cases answer x <;> rfl) fun x c' hc => by
              cases ha : answer x with
              | none => simp only [ha] at hc; cases hc
              | some => simp only [ha] at hc; cases hc; rfl

theorem exec_over (stands : Stands P Q) (σ : M.Store) (i : Instr) (quiet : ∀ q, instrAsks q i = true → Sees P fs Q (onto to below fs) q) :
    StepOver below to limits (returnsTo fs dst) (exec alg pc L dst fs cx ag k p H h ⟨P, fs, cx, ag⟩ σ i)
      (exec alg pc L (toward to fs dst) (onto to below fs) cx ag k p H h ⟨Q, onto to below fs, cx, ag⟩ σ i) := by
  obtain ⟨defs, index, rfl⟩ := stands.rest
  cases i with
  | eval d e =>
    exact .with alg pc L dst fs cx ag h k p (f := putIn alg pc L dst fs cx ag h k p d) (g := putIn alg pc L (toward to fs dst) (onto to below fs) cx ag h k p d) (eval_over stands L e σ quiet)
      fun _ _ => by both_over
  | ret e =>
    exact .with alg pc L dst fs cx ag h k p (f := returned alg pc L dst fs cx ag h k p) (g := returned alg pc L (toward to fs dst) (onto to below fs) cx ag h k p) (eval_over stands L e σ quiet)
      fun _ _ => by both_over
  | returnIfAbrupt d e =>
    refine .with alg pc L dst fs cx ag h k p (f := unwrapped alg pc L dst fs cx ag h k p d) (g := unwrapped alg pc L (toward to fs dst) (onto to below fs) cx ag h k p d) (eval_over stands L e σ quiet)
      fun v σ => ?_
    cases v with
    | completion t v w => simp only [unwrapped]; cases Nat.beq t n%"normal" <;> both_over
    | _ => both_over
  | mustBeNormal d e =>
    refine .with alg pc L dst fs cx ag h k p (f := normalOnly alg pc L dst fs cx ag h k p d) (g := normalOnly alg pc L (toward to fs dst) (onto to below fs) cx ag h k p d) (eval_over stands L e σ quiet)
      fun v σ => ?_
    cases v with
    | completion t v w => simp only [normalOnly]; cases Nat.beq t n%"normal" <;> cases limitOf t w <;> both_over
    | _ => both_over
  | setField r f e =>
    refine .with alg pc L dst fs cx ag h k p (f := putInField alg pc L dst fs cx ag h k p f) (g := putInField alg pc L (toward to fs dst) (onto to below fs) cx ag h k p f)
      (evalAll_over stands L [r, e] σ quiet) fun vs σ => ?_
    simp only [putInField]
    split <;> first | both_over | (split <;> both_over)
  | setElem l i e =>
    refine .with alg pc L dst fs cx ag h k p (f := putInList alg pc L dst fs cx ag h k p) (g := putInList alg pc L (toward to fs dst) (onto to below fs) cx ag h k p)
      (evalAll_over stands L [l, i, e] σ quiet) fun vs σ => ?_
    simp only [putInList]
    split
    · split
      · split <;> both_over
      · both_over
    · both_over
    · next h => cases h
  | act a es =>
    have ⟨ha, he⟩ : (∀ q, instrAsks q (.act a []) = true → Sees P fs (P.having defs index) (onto to below fs) q) ∧ ∀ q, allAsk q es = true → Sees P fs (P.having defs index) (onto to below fs) q := by
      cases a with
      | takeGarbage =>
        refine ⟨fun q h => ?_, fun q h => quiet q (by show (q == .garbage || _) = true; rw [h, Bool.or_true])⟩
        have h : (q == .garbage || false) = true := h
        rw [Bool.or_false] at h
        obtain rfl := eq_of_beq h
        exact quiet .garbage rfl
      | _ => exact ⟨fun _ h => (by cases h), quiet⟩
    refine .with alg pc L dst fs cx ag h k p (f := actOn alg pc L dst fs cx ag h k p a ⟨P, fs, cx, ag⟩)
      (g := actOn alg pc L (toward to fs dst) (onto to below fs) cx ag h k p a ⟨P.having defs index, onto to below fs, cx, ag⟩)
      (evalArgs_over stands L es σ he) fun vs σ => ?_
    simp only [actOn]
    cases action_over stands a ha vs σ with
    | of_eq e => rw [e]; cases Act.run a ⟨P, fs, cx, ag⟩ vs σ cx <;> both_over
    | @fails why σ e is =>
      rw [e]
      exact .stop fun _ l => by rw [show stopsAtLimit (why.stop alg p) = isLimit why by cases why <;> rfl, is] at l; cases l
  | call d f es =>
    exact .with alg pc L dst fs cx ag h k p (f := callWith alg pc L dst fs cx ag k p ⟨P, fs, cx, ag⟩ H h d f σ)
      (g := callWith alg pc L (toward to fs dst) (onto to below fs) cx ag k p ⟨P.having defs index, onto to below fs, cx, ag⟩ H h d f σ) (evalArgs_over stands L es σ quiet) fun vs σ =>
         call_over alg pc L dst fs cx ag k p stands h d f _ σ vs
  | jump skip => both_over
  | loop back => both_over
  | branch c skip =>
    exact .with alg pc L dst fs cx ag h k p (f := branchOn alg pc L dst fs cx ag h k p skip) (g := branchOn alg pc L (toward to fs dst) (onto to below fs) cx ag h k p skip) (test_over stands L c σ quiet)
      fun b _ => by cases b <;> both_over
  | assert c =>
    exact .with alg pc L dst fs cx ag h k p (f := assertThat alg pc L dst fs cx ag h k p) (g := assertThat alg pc L (toward to fs dst) (onto to below fs) cx ag h k p) (test_over stands L c σ quiet)
      fun b _ => by cases b <;> both_over
  | next x r skip => simp only [exec, nextOf]; split <;> both_over
  | nextSuch x r c skip =>
    refine .with alg pc L dst fs cx ag h k p (f := nextFound alg pc L dst fs cx ag h k p skip) (g := nextFound alg pc L (toward to fs dst) (onto to below fs) cx ag h k p skip)
      (seekNext_over stands quiet x r _ L σ) fun q _ => ?_
    obtain ⟨o, L'⟩ := q
    cases o <;> both_over
  | first x r xs c skip =>
    have ⟨hx, hc⟩ := quiet_or quiet
    refine .with alg pc L dst fs cx ag h k p (f := firstFound alg pc L dst fs cx ag h k p skip) (g := firstFound alg pc L (toward to fs dst) (onto to below fs) cx ag h k p skip)
      (lookForFirst_over stands hc x L r hx σ) fun q _ => ?_
    obtain ⟨o, L'⟩ := q
    cases o <;> both_over
  | search what d x xs c =>
    have ⟨hx, hc⟩ := quiet_or quiet
    refine .with alg pc L dst fs cx ag h k p (f := searched alg pc L dst fs cx ag h k p what d x) (g := searched alg pc L (toward to fs dst) (onto to below fs) cx ag h k p what d x)
      (lookFor_over stands hc x L what hx σ) fun found _ => ?_
    simp only [searched]
    cases what.answer found <;> both_over
  | resume d c v =>
    refine .with alg pc L dst fs cx ag h k p (f := resumeWith alg pc L dst fs cx ag h k p d) (g := resumeWith alg pc L (toward to fs dst) (onto to below fs) cx ag h k p d)
      (evalAll_over stands L [c, v] σ quiet) fun vs σ => ?_
    have run (c : Ref) (σ : M.Store) (above : Option (List (Frame M.toSorts))) :
        StepOver below to limits (returnsTo fs dst) (runContext alg pc L dst fs cx ag h k p c d σ above) (runContext alg pc L (toward to fs dst) (onto to below fs) cx ag h k p c d σ above) := by
      cases above with
      | none => both_over
      | some above =>
        have next := StepOver.next (limits := limits) (below := below) (to := to) (c := (⟨above ++ .resumed c d :: .alg alg (pc + 1) L dst :: fs, cx, ag, M.setSuspended σ c [], h, k⟩ : Config M H))
          (returnsTo_append above _ 0)
        simp only [Config.onto, onto_append] at next
        exact next
    simp only [resumeWith]
    split
    · split <;> exact run _ _ _
    · both_over
    · next h => cases h
  | suspend d r v c =>
    refine .with alg pc L dst fs cx ag h k p (f := suspendWith alg pc L dst fs cx ag h k p d) (g := suspendWith alg pc L (toward to fs dst) (onto to below fs) cx ag h k p d)
      (evalAll_over stands L [r, v, c] σ quiet) fun vs σ => ?_
    simp only [suspendWith]
    split
    · next caller v c σ _ =>
      cases isRunningContext cx caller with
      | false => both_over
      | true =>
        cases hs : split fs [] with
        | none => exact .stop fun _ l => by cases l
        | some q =>
          obtain ⟨above, c', d', rest⟩ := q
          have here := toward_split (to := to) hs dst
          have ⟨hs, hd⟩ := split_over (below := below) (to := to) hs
          simp only [hs, here, ← hd dst]
          cases Nat.beq c c' with
          | true => exact returnValue_over ..
          | false => exact .stop fun _ l => by cases l
    · both_over
    · next h => cases h
  | unsupported => both_over

end

/-- The error for a limit that the piece throws is the same one. -/
theorem limitError_over (stands : Stands P Q) {H : HostOps M} {which : Name} {c : Config M H} {e : Value M} {σ : M.Store} {rest : List (Frame M.toSorts)} {d : Nat}
    (h : limitError P which c = some (e, σ, rest, d)) : limitError Q which (c.onto to below) = some (e, σ, onto to below rest, toward to rest d) ∧ returnsTo rest d = returnsTo c.frames 0 := by
  obtain ⟨fs, cx, ag, σ', hs, k⟩ := c
  rcases fs with _ | ⟨f, fs⟩
  · cases h
  cases f with
  | resumed => cases h
  | alg a pc L dst =>
    unfold limitError at h ⊢
    simp only [Config.onto, onto] at h ⊢
    cases hw : M.limits.error? which a with
    | none => rw [hw] at h; cases h
    | some error =>
      rw [hw] at h
      cases ht : thrower P (.alg a pc L dst :: fs) with
      | none => rw [ht] at h; cases h
      | some q =>
        obtain ⟨rest', d'⟩ := q
        have ⟨over, hd⟩ := thrower_over stands (below := below) (to := to) ht
        simp only [onto] at over
        rw [ht] at h
        rw [over]
        simp only at h ⊢
        rw [show Prim.newError ⟨Q, onto to below rest', cx, ag⟩ [.enum error] σ' = Prim.newError ⟨P, rest', cx, ag⟩ [.enum error] σ' from rfl]
        split at h
        · cases h; exact ⟨rfl, hd 0⟩
        · cases h

theorem step_seen (stands : Stands P Q) {H : HostOps M} {c : Config M H} (to : Nat)
    (quiet : ∀ q, nextAsks P c q = true → Sees P (c.frames.drop 1) Q (onto to below (c.frames.drop 1)) q) :
    StepOver below to false (returnsTo c.frames 0) (step P H c) (step Q H (c.onto to below)) := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  rcases fs with _ | ⟨f, fs⟩
  · exact .stop nofun
  cases f with
  | resumed => exact .stop nofun
  | alg alg pc L dst =>
    have quiet : ∀ q, (match fetch P alg pc with | some l => instrAsks q l.instr | none => false) = true → Sees P fs Q (onto to below fs) q := quiet
    show StepOver below to false (returnsTo fs dst) (runLine P H alg pc L dst fs cx ag σ h k (fetch P alg pc)) (runLine Q H alg pc L (toward to fs dst) (onto to below fs) cx ag σ h k (fetch Q alg pc))
    cases hl : fetch P alg pc with
    | none => exact .stop nofun
    | some l =>
      obtain ⟨p, i⟩ := l
      rw [hl] at quiet
      have hl' : fetch Q alg pc = some ⟨p, i⟩ := by
        unfold fetch at hl ⊢
        split at hl
        · next q hq => rw [stands.has hq]; exact hl
        · cases hl
      rw [hl']
      have done := exec_over (limits := true) alg pc L dst fs cx ag h (k + 1) p stands σ i quiet
      simp only [runLine]
      generalize exec alg pc L dst fs cx ag (k + 1) p H h ⟨P, fs, cx, ag⟩ σ i = x,
        exec alg pc L (toward to fs dst) (onto to below fs) cx ag (k + 1) p H h ⟨Q, onto to below fs, cx, ag⟩ σ i = y at done
      cases done with
      | next hd => exact .next hd
      | needs h hd => exact .needs h hd
      | @done v c =>
        have same : seenByProgram Q (k + 1) (returnValue to below c.context c.agent c.host c.steps v c.store) =
            returnValue to below c.context c.agent c.host c.steps v c.store := by unfold returnValue; split <;> rfl
        rw [same]; exact .done
      | @stop why c y same =>
        cases why with
        | limit which =>
          obtain ⟨rfl, frames⟩ := same rfl rfl
          simp only [seenByProgram]
          cases he : limitError P which c with
          | none => exact .stop nofun
          | some q =>
            obtain ⟨e, σ', rest, d⟩ := q
            have ⟨over, hd⟩ := limitError_over stands (below := below) (to := to) he
            rw [over, ← frames, ← hd]
            exact returnValue_over ..
        | _ => exact .stop nofun

/-- spec 020 FR5: what a step gives depends on the activations of this piece of the run alone, and not on those below it, when they make no difference to what it asks. Where the piece alone goes
on, asks for a choice or is done, it does so alike with these below it. -/
theorem step_onto (stands : Stands P Q) {H : HostOps M} {c : Config M H} (to : Nat) (quiet : ∀ q, nextAsks P c q = true → quietAbout Q below q = true) :
    StepOver below to false (returnsTo c.frames 0) (step P H c) (step Q H (c.onto to below)) :=
  step_seen stands to fun q h => sees_onto stands to _ (quiet q h)

theorem step_over {H : HostOps M} {c : Config M H} (quiet : ∀ q, nextAsks P c q = true → quietAbout P below q = true) :
    StepOver below (returnsTo c.frames 0) false (returnsTo c.frames 0) (step P H c) (step P H (c.over below)) := by
  rw [← c.onto_over]; exact step_onto (.refl P) _ quiet

theorem onto_nothing {H : HostOps M} (c : Config M H) : c.onto (returnsTo c.frames 0) [] = c := by
  rw [c.onto_over]; unfold Config.over; rw [List.append_nil]

/-- The activations behind the first one are the same when they have none below them, and the last one returns where it does. -/
theorem onto_rest : ∀ fs : List (Frame M.toSorts), onto (returnsTo fs 0) [] (fs.drop 1) = fs.drop 1
  | [] => rfl
  | [_] => rfl
  | f :: g :: fs => by
    have same : returnsTo (f :: g :: fs) 0 = returnsTo (g :: fs) 0 := by cases f <;> cases g <;> rfl
    rw [same]
    exact (onto_over [] (g :: fs)).trans (List.append_nil _)

/-- spec 020 FR5: a step that goes on is the same one in every program that the other one stands for, also when it looks for garbage. -/
theorem Stands.next (stands : Stands P Q) {H : HostOps M} {c c' : Config M H} (h : step P H c = .next c') : step Q H c = .next c' := by
  have over := step_seen (below := []) stands (c := c) (returnsTo c.frames 0) fun q _ => by rw [onto_rest]; exact stands.sees _ q
  rw [h, onto_nothing] at over
  generalize hy : step Q H c = y at over
  cases over with
  | next same => rw [← same, onto_nothing]

/-! ## Runs -/

variable {H : HostOps M}

theorem Step_over {c c' : Config M H} {x : Option H.Choice} (quiet : ∀ q, nextAsks P c q = true → quietAbout P below q = true) (h : Step P H c x c') :
    Step P H (c.over below) x (c'.over below) ∧ returnsTo c'.frames 0 = returnsTo c.frames 0 := by
  have over := step_over quiet
  rcases step_spec.1 h with ⟨hs, rfl⟩ | ⟨f, y, hs, rfl, hy⟩
  · rw [hs] at over
    generalize hy : step P H (c.over below) = y at over
    cases over with
    | @next d hd => exact ⟨step_spec.2 (.inl ⟨by rw [hy, ← hd, Config.onto_over], rfl⟩), hd⟩
  · rw [hs] at over
    generalize hg : step P H (c.over below) = y at over
    cases over with
    | needs hf hd =>
      rw [c.onto_over] at hg
      exact ⟨step_spec.2 (.inr ⟨_, _, hg, rfl, by rw [hf, hy, ← hd _ _ hy]; exact congrArg some (c'.onto_over below)⟩), hd _ _ hy⟩

/-- Nothing in the run from `c` looks for garbage. In ES2026 only `#collectGarbage` does, which comes before WeakRefDeref, and only when the host wants to take some. -/
def LooksForNoGarbage (P : Machine.Program) (c : Config M H) : Prop := ∀ cs x, Reaches P H c cs x → nextAsks P x .garbage = false

/-- spec 020 FR5: a piece of a run comes as far with other activations below it, with the same choices, when these are quiet. What it returns in the end goes to the same local all the way. -/
theorem reaches_over (quiet : quiet P below = true) {c w : Config M H} {cs : List H.Choice} (h : Reaches P H c cs w) (no : LooksForNoGarbage P c) :
    Reaches P H (c.over below) cs (w.over below) ∧ returnsTo w.frames 0 = returnsTo c.frames 0 := by
  induction h with
  | refl => exact ⟨.refl, rfl⟩
  | @step c c' w x cs hs _ ih =>
    have ⟨over, hd⟩ := Step_over (fun q hq => quiet_about quiet q fun e => by subst e; rw [no [] c .refl] at hq; cases hq) hs
    have ⟨rest, hd'⟩ := ih fun cs y hy => no _ y (.step hs hy)
    exact ⟨.step over rest, hd'.trans hd⟩

/-- When it is done, its value is in that local of the activation below it, and the run goes on there. -/
theorem returns_over {a : AlgId} {pc : Nat} {L : Locals M} {dst : Nat} (quiet : quiet P (.alg a pc L dst :: below) = true) {c w c' : Config M H} {cs : List H.Choice} {v : Value M}
    (h : Reaches P H c cs w) (done : step P H w = .done v c') (no : LooksForNoGarbage P c) :
    Reaches P H (c.over (.alg a pc L dst :: below)) cs
      ⟨.alg a pc (setLocal L (returnsTo c.frames 0) v) dst :: below, c'.context, c'.agent, c'.store, c'.host, c'.steps⟩ := by
  have ⟨over, hd⟩ := reaches_over quiet h no
  have last := step_over (c := w) (fun q hq => quiet_about quiet q fun e => by subst e; rw [no cs w h] at hq; cases hq)
  rw [done] at last
  generalize hy : step P H (w.over (.alg a pc L dst :: below)) = y at last
  cases last
  rw [hd] at hy
  have next {c w v : Config M H} {cs : List H.Choice} (h : Reaches P H c cs w) (hs : Step P H w none v) : Reaches P H c cs v := by
    induction h with
    | refl => exact .step hs .refl
    | step hs' _ ih => exact .step hs' (ih hs)
  exact next over (Step_of_next hy)

end

end Facts
