import Facts.Below
import Facts.Comes

/-!
# The execution contexts below

A piece of a run, such as the call of a function, goes on in the same way however many execution contexts are below its own (spec 031 DEC-4): nearly all steps look at the running one alone.
`instrReads` finds in the code the few that look further down, and those are refused. But for one: who makes a function asks for the topmost context that has a script, and when one of the piece's own
contexts has one, those below make no difference (`ownScript`). And an engine has room for so many contexts only, so the piece has to leave room for its own.

Where an engine gives up a context before a call in tail position, as §15.10.3 asks, it writes down how many there are. That is another number with others below, so nothing is said here of
such a step.
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

/-! ## What looks further down than the running context -/

/-- Whether a primitive looks at a context below the running one, or at how many there are. -/
def primReads : Notation.Prim → Bool
  | .secondContext | .executionContexts | .topScriptContext | .garbage => true
  | _ => false

mutual
/-- The same of an expression. -/
def expReads : Exp → Bool
  | .var _ | .lit _ | .closure _ _ => false
  | .list es | .record _ _ es | .childNodes es => allRead es
  | .field e _ | .elements e | .asCompletion e | .earlyErrors e => expReads e
  | .index a b | .same _ a b | .parse a b => expReads a || expReads b
  | .prim p es | .byValue p es => primReads p || allRead es
/-- And of one of some expressions. -/
def allRead : List Exp → Bool
  | [] => false
  | e :: es => expReads e || allRead es
end

mutual
/-- And of a condition. -/
def testReads : Test → Bool
  | .is a b | .compare _ a b | .contains a b | .compareByValue _ a b | .containsByValue a b => allRead [a, b]
  | .isOneOf a bs | .isByValue a bs => allRead (a :: bs)
  | .isA a _ | .hasField a _ | .hasSlot a _ | .hasInternalMethod a _ | .isInstanceOf a _ | .isAByValue a _ => expReads a
  | .isPresent a => allRead [a]
  | .not c => testReads c
  | .and cs | .or cs => testsRead cs
  | .implies c d => testReads c || testReads d
  | .pred _ es => allRead es
/-- And of one of some conditions. -/
def testsRead : List Test → Bool
  | [] => false
  | c :: cs => testReads c || testsRead cs
end

/-- And of an instruction. Where a call in tail position gives up its context, `tails` is true. -/
def instrReads (tails : Bool) : Instr → Bool
  | .eval _ e | .ret e | .returnIfAbrupt _ e | .mustBeNormal _ e => expReads e
  | .setField a _ b | .resume _ a b => allRead [a, b]
  | .setElem a b c | .suspend _ a b c => allRead [a, b, c]
  | .act .takeGarbage _ | .act .createIntrinsics _ => true
  | .act .discardResources es => tails || allRead es
  | .act _ es | .call _ _ es => allRead es
  | .branch c _ | .assert c | .nextSuch _ _ c _ => testReads c
  | .first _ _ xs c _ | .search _ _ _ xs c => expReads xs || testReads c
  | .jump _ | .loop _ | .next _ _ _ | .unsupported _ => false

section
variable {M : Model}

/-- Whether an instruction asks for the topmost context that has a script, and nothing else. -/
def asksScript : Instr → Bool
  | .eval _ (.prim .topScriptContext []) => true
  | _ => false

/-- Whether one of these contexts has a script or a module. So it's the topmost one that has, whatever is below. -/
def ownScript (σ : M.Store) : List Ref → Bool
  | [] => false
  | c :: cs => match M.field σ c n%"ScriptOrModule" with
    | .null | .absent => ownScript σ cs
    | .record _ => true
    | _ => false

theorem ownScript_deeper {σ : M.Store} (more : List Ref) : ∀ {cs : List Ref}, ownScript σ cs = true → Prim.scriptContext σ (cs ++ more) = Prim.scriptContext σ cs
  | [], h => by cases h
  | c :: cs, h => by
    unfold ownScript at h
    simp only [List.cons_append, Prim.scriptContext]
    revert h
    cases M.field σ c n%"ScriptOrModule" <;> intro h <;> first | rfl | cases h | exact ownScript_deeper more h

/-- Whether the next step looks at a context below. -/
def nextReads (P : Machine.Program) {H : HostOps M} (c : Config M H) : Bool :=
  match c.frames with
  | .alg a pc _ _ :: _ => match fetch P a pc with
    | some l => instrReads M.limits.tailCalls l.instr && !(asksScript l.instr && ownScript c.store c.context)
    | none => false
  | _ => false

theorem or_false {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := Bool.or_eq_false_iff.1 h

variable {P : Machine.Program} {fs : List (Frame M.toSorts)} {top : Ref} {cx : List Ref} {ag : Ref} (more : List Ref)

/-! ## What is evaluated -/

theorem lookUp_deeper (σ : M.Store) (is : Value M → Bool) : ∀ rows : List (Lit × Lit),
    Prim.lookUp ⟨P, fs, top :: (cx ++ more), ag⟩ is σ rows = Prim.lookUp ⟨P, fs, top :: cx, ag⟩ is σ rows
  | [] => rfl
  | (k, v) :: rows => by
    unfold Prim.lookUp
    rw [show Prim.literal ⟨P, fs, top :: (cx ++ more), ag⟩ σ k = Prim.literal ⟨P, fs, top :: cx, ag⟩ σ k from rfl,
      show Prim.literal ⟨P, fs, top :: (cx ++ more), ag⟩ σ v = Prim.literal ⟨P, fs, top :: cx, ag⟩ σ v from rfl, lookUp_deeper σ is rows]

theorem prim_deeper {p : Notation.Prim} (no : primReads p = false) (vs : List (Value M)) (σ : M.Store) :
    Prim.run p ⟨P, fs, top :: (cx ++ more), ag⟩ vs σ = Prim.run p ⟨P, fs, top :: cx, ag⟩ vs σ := by
  cases p
  case tableValue =>
    show Machine.Prim.tableValue _ vs σ = Machine.Prim.tableValue _ vs σ
    unfold Machine.Prim.tableValue
    split
    · simp only
      split
      · exact lookUp_deeper more σ _ _
      · rfl
    · rfl
  all_goals first | rfl | (cases vs <;> rfl) | cases no

mutual
theorem isAIn_deeper (σ : M.Store) (byValue : Bool) : ∀ (t : Ty) (v : Value M), isAIn byValue ⟨P, fs, top :: (cx ++ more), ag⟩ σ t v = isAIn byValue ⟨P, fs, top :: cx, ag⟩ σ t v
  | .any, _ | .undefined, _ | .null, _ | .boolean, _ | .string, _ | .symbol, _ | .number, _ | .bigint, _ | .object, _ | .node _, _ | .errorObject _, _ | .withSlot _, _ => by
    simp only [isAIn]
  | .record _, _ | .kind _, _ | .lit _, _ => by simp only [isAIn]; rfl
  | .recordWith ns ts, v => by simp only [isAIn, fieldsAreIn_deeper σ byValue]
  | .listOf t, v | .nonEmptyListOf t, v | .completion _ t, v => by simp only [isAIn, isAIn_deeper σ byValue t]
  | .either ts, v => by simp only [isAIn, isAnyOfIn_deeper σ byValue ts]
  | .butNot t u, v => by simp only [isAIn, isAIn_deeper σ byValue t, isAIn_deeper σ byValue u]
  | .interval t lo hi, v => by simp only [isAIn, isAIn_deeper σ byValue t]; rfl
theorem isAnyOfIn_deeper (σ : M.Store) (byValue : Bool) : ∀ (ts : List Ty) (v : Value M),
    isAnyOfIn byValue ⟨P, fs, top :: (cx ++ more), ag⟩ σ ts v = isAnyOfIn byValue ⟨P, fs, top :: cx, ag⟩ σ ts v
  | [], _ => by simp only [isAnyOfIn]
  | t :: ts, v => by simp only [isAnyOfIn, isAIn_deeper σ byValue t, isAnyOfIn_deeper σ byValue ts]
theorem fieldsAreIn_deeper (σ : M.Store) (byValue : Bool) (r : Ref) : ∀ (ns : List Name) (ts : List Ty),
    fieldsAreIn byValue ⟨P, fs, top :: (cx ++ more), ag⟩ σ r ns ts = fieldsAreIn byValue ⟨P, fs, top :: cx, ag⟩ σ r ns ts
  | n :: ns, t :: ts => by simp only [fieldsAreIn, isAIn_deeper σ byValue t, fieldsAreIn_deeper σ byValue r ns ts]
  | [], [] | [], _ :: _ | _ :: _, [] => by simp only [fieldsAreIn]
end

theorem isInRows_deeper (σ : M.Store) (is : Value M → Bool) : ∀ rows : List (Lit × Lit),
    Prim.isInRows ⟨P, fs, top :: (cx ++ more), ag⟩ is σ rows = Prim.isInRows ⟨P, fs, top :: cx, ag⟩ is σ rows
  | [] => rfl
  | (k, v) :: rows => by
    unfold Prim.isInRows
    rw [show Prim.literal ⟨P, fs, top :: (cx ++ more), ag⟩ σ k = Prim.literal ⟨P, fs, top :: cx, ag⟩ σ k from rfl, isInRows_deeper σ is rows]

theorem predicate_deeper {p : Notation.Pred} (vs : List (Value M)) (σ : M.Store) :
    predicate ⟨P, fs, top :: (cx ++ more), ag⟩ σ p vs = predicate ⟨P, fs, top :: cx, ag⟩ σ p vs := by
  unfold predicate
  split
  all_goals first
    | rfl
    | (simp only; split <;> first | exact isInRows_deeper more σ _ _ | rfl)

mutual
theorem eval_deeper (L : Locals M) : ∀ (e : Exp) (σ : M.Store), expReads e = false → eval ⟨P, fs, top :: (cx ++ more), ag⟩ L e σ = eval ⟨P, fs, top :: cx, ag⟩ L e σ
  | .var i, σ, _ => by simp only [eval]
  | .lit l, σ, _ => by simp only [eval]; rfl
  | .closure _ _, σ, _ => by simp only [eval]
  | .list es, σ, no | .record _ _ es, σ, no => by simp only [eval]; rw [evalAll_deeper L es σ no]
  | .field e f, σ, no => by
    simp only [eval]
    rw [eval_deeper L e σ no]
    cases eval ⟨P, fs, top :: cx, ag⟩ L e σ <;> rfl
  | .index e i, σ, no => by
    obtain ⟨he, hi⟩ := or_false no
    simp only [eval]
    rw [eval_deeper L e σ he]
    cases eval ⟨P, fs, top :: cx, ag⟩ L e σ with
    | fail => rfl
    | ok v σ =>
      simp only [getElement]
      split
      · rw [eval_deeper L i σ hi]
      · rfl
  | .prim p es, σ, no => by
    obtain ⟨hp, he⟩ := or_false no
    simp only [eval]
    rw [evalArgs_deeper L es σ he]
    cases evalArgs ⟨P, fs, top :: cx, ag⟩ L es σ with
    | fail => rfl
    | ok vs σ => exact prim_deeper more hp vs σ
  | .byValue p es, σ, no => by
    obtain ⟨hp, he⟩ := or_false no
    simp only [eval]
    rw [evalArgs_deeper L es σ he]
    cases evalArgs ⟨P, fs, top :: cx, ag⟩ L es σ with
    | fail => rfl
    | ok vs σ => exact prim_deeper more hp _ σ
  | .elements e, σ, no | .asCompletion e, σ, no => by simp only [eval]; rw [eval_deeper L e σ no]
  | .earlyErrors e, σ, no => by simp only [eval]; rw [eval_deeper L e σ no]
  | .childNodes es, σ, no => by simp only [eval]; rw [evalArgs_deeper L es σ no]
  | .parse a b, σ, no => by
    obtain ⟨ha, hb⟩ := or_false no
    simp only [eval]
    have hb := funext fun σ => eval_deeper L b σ hb
    rw [eval_deeper L a σ ha, hb]; rfl
  | .same how a b, σ, no => by
    obtain ⟨ha, hb⟩ := or_false no
    simp only [eval]
    have hb := funext fun σ => eval_deeper L b σ hb
    rw [eval_deeper L a σ ha, hb]
theorem evalAll_deeper (L : Locals M) : ∀ (es : List Exp) (σ : M.Store), allRead es = false → evalAll ⟨P, fs, top :: (cx ++ more), ag⟩ L es σ = evalAll ⟨P, fs, top :: cx, ag⟩ L es σ
  | [], σ, _ => by simp only [evalAll]
  | e :: es, σ, no => by
    obtain ⟨he, hs⟩ := or_false no
    simp only [evalAll]
    rw [eval_deeper L e σ he, funext fun σ => evalAll_deeper L es σ hs]
theorem evalArgs_deeper (L : Locals M) : ∀ (es : List Exp) (σ : M.Store), allRead es = false → evalArgs ⟨P, fs, top :: (cx ++ more), ag⟩ L es σ = evalArgs ⟨P, fs, top :: cx, ag⟩ L es σ
  | [], σ, _ => by simp only [evalArgs]
  | e :: es, σ, no => by
    obtain ⟨he, hs⟩ := or_false no
    have hs := funext fun σ => evalArgs_deeper L es σ hs
    have first := eval_deeper L e σ he
    cases e with
    | var i => simp only [evalArgs, hs]
    | _ => simp only [evalArgs, first, hs]
end

mutual
theorem test_deeper (L : Locals M) : ∀ (c : Test) (σ : M.Store), testReads c = false → test ⟨P, fs, top :: (cx ++ more), ag⟩ L c σ = test ⟨P, fs, top :: cx, ag⟩ L c σ
  | .is a b, σ, no | .compare _ a b, σ, no | .contains a b, σ, no | .compareByValue _ a b, σ, no | .containsByValue a b, σ, no => by
    simp only [test]; rw [evalAll_deeper more L [a, b] σ no]
  | .isOneOf a bs, σ, no | .isByValue a bs, σ, no => by simp only [test]; rw [evalAll_deeper more L (a :: bs) σ no]
  | .isA a t, σ, no => by
    simp only [test]
    rw [eval_deeper more L a σ no]
    cases eval ⟨P, fs, top :: cx, ag⟩ L a σ with
    | fail => rfl
    | ok v σ => exact congrArg (fun b => Res.ok b σ) (isAIn_deeper more σ false t v)
  | .isAByValue a t, σ, no => by
    simp only [test]
    rw [eval_deeper more L a σ no]
    cases eval ⟨P, fs, top :: cx, ag⟩ L a σ with
    | fail => rfl
    | ok v σ => exact congrArg (fun b => Res.ok b σ) (isAIn_deeper more σ true t v)
  | .hasField a _, σ, no | .hasSlot a _, σ, no | .isInstanceOf a _, σ, no => by simp only [test]; rw [eval_deeper more L a σ no]
  | .hasInternalMethod a _, σ, no => by
    simp only [test]
    rw [eval_deeper more L a σ no]
    cases eval ⟨P, fs, top :: cx, ag⟩ L a σ <;> rfl
  | .isPresent a, σ, no => by simp only [test]; rw [evalArgs_deeper more L [a] σ no]
  | .not c, σ, no => by simp only [test]; rw [test_deeper L c σ no]
  | .and cs, σ, no => by simp only [test]; exact testAll_deeper L cs σ no
  | .or cs, σ, no => by simp only [test]; exact testAny_deeper L cs σ no
  | .implies c d, σ, no => by
    obtain ⟨hc, hd⟩ := or_false no
    simp only [test]
    rw [test_deeper L c σ hc, funext fun σ => test_deeper L d σ hd]
  | .pred p es, σ, no => by
    simp only [test]
    rw [evalAll_deeper more L es σ no]
    cases evalAll ⟨P, fs, top :: cx, ag⟩ L es σ with
    | fail => rfl
    | ok vs σ => exact congrArg (Res.ofExcept σ) (predicate_deeper more vs σ)
theorem testAll_deeper (L : Locals M) : ∀ (cs : List Test) (σ : M.Store), testsRead cs = false → testAll ⟨P, fs, top :: (cx ++ more), ag⟩ L cs σ = testAll ⟨P, fs, top :: cx, ag⟩ L cs σ
  | [], σ, _ => by simp only [testAll]
  | c :: cs, σ, no => by
    obtain ⟨hc, hs⟩ := or_false no
    simp only [testAll]
    rw [test_deeper L c σ hc, funext fun σ => testAll_deeper L cs σ hs]
theorem testAny_deeper (L : Locals M) : ∀ (cs : List Test) (σ : M.Store), testsRead cs = false → testAny ⟨P, fs, top :: (cx ++ more), ag⟩ L cs σ = testAny ⟨P, fs, top :: cx, ag⟩ L cs σ
  | [], σ, _ => by simp only [testAny]
  | c :: cs, σ, no => by
    obtain ⟨hc, hs⟩ := or_false no
    simp only [testAny]
    rw [test_deeper L c σ hc, funext fun σ => testAny_deeper L cs σ hs]
end

/-! ## Searches -/

section
variable {c : Test} (no : testReads c = false) (x : Nat)
include no

theorem seek_deeper (wanted : Bool) : ∀ (vs : List (Value M)) (L : Locals M) (σ : M.Store),
    seek ⟨P, fs, top :: (cx ++ more), ag⟩ c x wanted vs L σ = seek ⟨P, fs, top :: cx, ag⟩ c x wanted vs L σ
  | [], _, _ => rfl
  | v :: vs, L, σ => by simp only [seek, test_deeper more _ c σ no, seek_deeper wanted vs]

theorem seekOne_deeper : ∀ (vs : List (Value M)) (found : Option (Value M)) (L : Locals M) (σ : M.Store),
    seekOne ⟨P, fs, top :: (cx ++ more), ag⟩ c x vs found L σ = seekOne ⟨P, fs, top :: cx, ag⟩ c x vs found L σ
  | [], _, _, _ => rfl
  | v :: vs, found, L, σ => by simp only [seekOne, test_deeper more _ c σ no, seekOne_deeper vs]

theorem seekFirst_deeper : ∀ (vs : List (Value M)) (L : Locals M) (σ : M.Store),
    seekFirst ⟨P, fs, top :: (cx ++ more), ag⟩ c x vs L σ = seekFirst ⟨P, fs, top :: cx, ag⟩ c x vs L σ
  | [], _, _ => rfl
  | v :: vs, L, σ => by simp only [seekFirst, test_deeper more _ c σ no, seekFirst_deeper vs]

theorem seekNext_deeper (r : Nat) : ∀ (most : Nat) (L : Locals M) (σ : M.Store),
    seekNext ⟨P, fs, top :: (cx ++ more), ag⟩ c x r most L σ = seekNext ⟨P, fs, top :: cx, ag⟩ c x r most L σ
  | 0, _, _ => rfl
  | most + 1, L, σ => by simp only [seekNext, test_deeper more _ c σ no, seekNext_deeper r most]

theorem lookFor_deeper (L : Locals M) (what : Search) {xs : Exp} (hx : expReads xs = false) (σ : M.Store) :
    lookFor ⟨P, fs, top :: (cx ++ more), ag⟩ L what x xs c σ = lookFor ⟨P, fs, top :: cx, ag⟩ L what x xs c σ := by
  unfold lookFor
  rw [eval_deeper more L (.elements xs) σ hx]
  cases eval ⟨P, fs, top :: cx, ag⟩ L (.elements xs) σ with
  | fail => rfl
  | ok v σ => cases v <;> first | rfl | (cases what <;> simp only [find, seek_deeper more no x, seekOne_deeper more no x])

theorem lookForFirst_deeper (L : Locals M) (r : Nat) {xs : Exp} (hx : expReads xs = false) (σ : M.Store) :
    lookForFirst ⟨P, fs, top :: (cx ++ more), ag⟩ L x r xs c σ = lookForFirst ⟨P, fs, top :: cx, ag⟩ L x r xs c σ := by
  unfold lookForFirst
  rw [eval_deeper more L (.elements xs) σ hx]
  cases eval ⟨P, fs, top :: cx, ag⟩ L (.elements xs) σ with
  | fail => rfl
  | ok v σ => simp only [goToFirst, seekFirst_deeper more no x]

end

/-! ## Actions -/

/-- What an action gives, with these contexts below the others. -/
def _root_.Ecma.Machine.Acted.deeper : Acted M → Acted M
  | .ok σ cx => .ok σ (cx ++ more)
  | .fail why σ => .fail why σ

/-- An action that does nothing to the contexts, or only pushes one, does the same whatever is below. -/
macro "keeps " f:ident : tactic => `(tactic| (
  simp only [Act.run]
  unfold $f
  (repeat' split) <;> first
    | rfl
    | (simp_all; done)
    | (simp_all; rfl)
    | (simp_all; generalize bindArgs (M := M) false _ _ _ = x; cases x <;> rfl)))

theorem forgetDepth_top (σ : M.Store) (c : Ref) (cx cx' : List Ref) : Act.forgetDepth σ (c :: cx) = Act.forgetDepth σ (c :: cx') := by
  have e : Act.depth? σ (c :: cx) = Act.depth? σ (c :: cx') := rfl
  unfold Act.forgetDepth
  rw [e]
  cases Act.depth? σ (c :: cx') <;> rfl

/-- An action gives the same, with these contexts below the others. Only who takes two contexts from the stack may find fewer of its own. -/
theorem action_deeper {a : Notation.Action} (vs : List (Value M)) (σ : M.Store) (no : instrReads M.limits.tailCalls (.act a []) = false) :
    Act.run a ⟨P, fs, top :: (cx ++ more), ag⟩ vs σ (top :: (cx ++ more)) = (Act.run a ⟨P, fs, top :: cx, ag⟩ vs σ (top :: cx)).deeper more ∨
      ∃ what σ', Act.run a ⟨P, fs, top :: cx, ag⟩ vs σ (top :: cx) = .fail (.stuck what) σ' := by
  cases a
  case takeGarbage => cases no
  case createIntrinsics => cases no
  case restoreContext =>
    simp only [Act.run]
    unfold Act.restoreContext
    cases cx with
    | nil =>
      refine .inr ?_
      (repeat' split) <;> first | exact ⟨_, _, rfl⟩ | (next e _ _ => cases e)
    | cons d cx =>
      refine .inl ?_
      simp only [List.cons_append]
      split
      · next e =>
        cases e
        split
        · rw [forgetDepth_top σ _ (_ :: (_ ++ more)) (_ :: _)]; rfl
        · rfl
      · next h => split <;> first | rfl | (next e => cases e; exact absurd rfl (h _ _ _ _ _ rfl))
  case removeContext =>
    refine .inl ?_
    simp only [Act.run]
    unfold Act.removeContext
    split
    · next e =>
      cases e
      split
      · rw [forgetDepth_top σ _ (_ ++ more) _]; rfl
      · rfl
    · next h => split <;> first | rfl | (next e => cases e; exact absurd rfl (h _ _ _ rfl))
  case resumeTopContext => exact .inl (by keeps Act.resumeTopContext)
  case discardResources =>
    have no : M.limits.tailCalls = false := (or_false no).1
    exact .inl (by simp only [Act.run]; unfold Act.discardResources; rw [no]; cases vs <;> rfl)
  case pushContext =>
    refine .inl ?_
    simp only [Act.run]
    unfold Act.pushContext
    rw [show Act.depth? σ (top :: (cx ++ more)) = Act.depth? σ (top :: cx) from rfl]
    cases Act.depth? σ (top :: cx) <;> split <;> rfl
  case enterCriticalSection => exact .inl rfl
  case leaveCriticalSection => exact .inl rfl
  case suspendAgent => exact .inl rfl
  case wakeAgent => exact .inl rfl
  case append => exact .inl (by keeps Act.append)
  case appendAll => exact .inl (by keeps Act.appendAll)
  case prepend => exact .inl (by keeps Act.prepend)
  case remove => exact .inl (by keeps Act.remove)
  case removeFirst => exact .inl (by keeps Act.removeFirst)
  case removeLast => exact .inl (by keeps Act.removeLast)
  case replace => exact .inl (by keeps Act.replace)
  case insertAt => exact .inl (by keeps Act.insertAt)
  case setOrdinaryMethods => exact .inl (by keeps Act.setOrdinaryMethods)
  case setInternalMethod => exact .inl (by keeps Act.setInternalMethod)
  case createDataProperty => exact .inl (by keeps Act.createDataProperty)
  case createAccessorProperty => exact .inl (by keeps Act.createAccessorProperty)
  case replaceWithAccessor => exact .inl (by keeps Act.replaceWithAccessor)
  case replaceWithData => exact .inl (by keeps Act.replaceWithData)
  case setAttributes => exact .inl (by keeps Act.setAttributes)
  case removeOwnProperty => exact .inl (by keeps Act.removeOwnProperty)
  case setFieldNamed => exact .inl (by keeps Act.setFieldNamed)
  case removeField => exact .inl (by keeps Act.removeField)
  case createMutable => exact .inl (by keeps Act.createMutable)
  case createImmutable => exact .inl (by keeps Act.createImmutable)
  case setBoundValue => exact .inl (by keeps Act.setBoundValue)
  case recordInitialized => exact .inl (by keeps Act.recordInitialized)
  case removeBinding => exact .inl (by keeps Act.removeBinding)
  case createIndirect => exact .inl (by keeps Act.createIndirect)
  case suspend => exact .inl (by keeps Act.suspend)
  case setComponent => exact .inl (by keeps Act.setComponent)
  case initializeContext => exact .inl (by keeps Act.initializeContext)
  case setResumption => exact .inl (by keeps Act.setResumption)
  case replaceEvaluation => exact .inl (by keeps Act.replaceEvaluation)
  case setMethodsOf => exact .inl (by keeps Act.setMethodsOf)
  case zeroBytes => exact .inl (by keeps Act.zeroBytes)
  case storeBytes => exact .inl (by keeps Act.storeBytes)
  case addEvent => exact .inl (by keeps Act.addEvent)
  case addSynchronization => exact .inl (by keeps Act.addSynchronization)
  case sortByKey => exact .inl (by keeps Act.sortByKey)

/-! ## Steps -/

section
variable {H : HostOps M}

/-- The same configuration, with these contexts below its own. -/
def _root_.Ecma.Machine.Config.deeper (c : Config M H) (more : List Ref) : Config M H := { c with context := c.context ++ more }

/-- What a step gives, with these contexts below the others. -/
def _root_.Ecma.Machine.StepResult.deeper (more : List Ref) : StepResult M H → StepResult M H
  | .next c => .next (c.deeper more)
  | .needs c f => .needs (c.deeper more) fun x => (f x).map (·.deeper more)
  | .done v c => .done v (c.deeper more)
  | .stop why c => .stop why (c.deeper more)

variable (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (h : H.State) (k : Nat) (p : StepPath)

theorem returnValue_deeper (cx : List Ref) (v : Value M) (σ : M.Store) : returnValue (H := H) dst fs (cx ++ more) ag h k v σ = (returnValue dst fs cx ag h k v σ).deeper more := by
  unfold returnValue
  cases deliver fs dst v <;> rfl

theorem tooMuch_deeper (room : (top :: cx).length + more.length < M.limits.callDepth) (σ : M.Store) (f : Callee) (vs : List (Value M)) :
    tooMuch σ (top :: (cx ++ more)) f vs = tooMuch σ (top :: cx) f vs := by
  have full : Nat.ble M.limits.callDepth (Act.contextDepth σ (top :: (cx ++ more))) = Nat.ble M.limits.callDepth (Act.contextDepth σ (top :: cx)) := by
    unfold Act.contextDepth
    rw [show Act.depth? σ (top :: (cx ++ more)) = Act.depth? σ (top :: cx) from rfl]
    cases Act.depth? σ (top :: cx) with
    | some n => rfl
    | none =>
      have le {n : Nat} (h : n < M.limits.callDepth) : Nat.ble M.limits.callDepth n = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
      rw [le (by simp only [List.length_cons, List.length_append] at room ⊢; omega), le (by simp only [List.length_cons] at room ⊢; omega)]
  cases f <;> first | rfl | (simp only [tooMuch, full])

theorem exec_deeper (plain : IsPlain P) (room : (top :: cx).length + more.length < M.limits.callDepth) (σ : M.Store) (i : Instr) (no : instrReads M.limits.tailCalls i = false) :
    exec alg pc L dst fs (top :: (cx ++ more)) ag k p H h ⟨P, fs, top :: (cx ++ more), ag⟩ σ i = (exec alg pc L dst fs (top :: cx) ag k p H h ⟨P, fs, top :: cx, ag⟩ σ i).deeper more ∨
      ∃ why c, exec alg pc L dst fs (top :: cx) ag k p H h ⟨P, fs, top :: cx, ag⟩ σ i = .stop why c ∧ stopsAtLimit why = false := by
  cases i with
  | act a es =>
    have parts : instrReads M.limits.tailCalls (.act a []) = false ∧ allRead es = false := by
      cases a <;> first
        | exact ⟨rfl, no⟩
        | cases no
        | exact ⟨Bool.or_eq_false_iff.2 ⟨(or_false no).1, rfl⟩, (or_false no).2⟩
    simp only [exec]
    rw [evalArgs_deeper more L es σ parts.2]
    cases evalArgs ⟨P, fs, top :: cx, ag⟩ L es σ with
    | fail => exact .inl rfl
    | ok vs σ =>
      simp only [actOn]
      rcases action_deeper more vs σ parts.1 (P := P) (fs := fs) (top := top) (cx := cx) (ag := ag) with e | ⟨what, σ', e⟩
      · rw [e]; cases Act.run a ⟨P, fs, top :: cx, ag⟩ vs σ (top :: cx) <;> exact .inl rfl
      · rw [e]; exact .inr ⟨_, _, rfl, rfl⟩
  | call d f es =>
    refine .inl ?_
    simp only [exec]
    rw [evalArgs_deeper more L es σ no]
    cases evalArgs ⟨P, fs, top :: cx, ag⟩ L es σ with
    | fail => rfl
    | ok vs σ =>
      simp only [callWith, tooMuch_deeper more room]
      cases tooMuch σ (top :: cx) f vs with
      | some which =>
        simp only
        rw [show callError ⟨P, fs, top :: (cx ++ more), ag⟩ which alg σ = callError ⟨P, fs, top :: cx, ag⟩ which alg σ from rfl]
        cases callError ⟨P, fs, top :: cx, ag⟩ which alg σ <;> rfl
      | none =>
        simp only
        rw [show resolve ⟨P, fs, top :: (cx ++ more), ag⟩ σ f vs = resolve ⟨P, fs, top :: cx, ag⟩ σ f vs from rfl]
        cases resolve ⟨P, fs, top :: cx, ag⟩ σ f vs with
        | error => rfl
        | ok t =>
          simp only [enter]
          cases hp : P.def? t.alg with
          | none => rfl
          | some df => cases df with
            | proc q =>
              simp only
              cases bindArgs t.lenient q.params t.args σ with
              | fail => rfl
              | ok vs σ => simp only [asked, Proc.known, plain _ _ hp]; rfl
            | host =>
              simp only
              cases H.op t.alg t.args k σ h with
              | value => rfl
              | call a args σ h =>
                simp only [answered]
                cases P.def? a with
                | none => rfl
                | some df => cases df with
                  | proc q => simp only; cases bindArgs false q.params args σ <;> rfl
                  | host => rfl
              | stop => rfl
              | choose answer =>
                simp only [answered, StepResult.deeper, StepResult.needs.injEq]
                exact ⟨rfl, funext fun x => by cases answer x <;> rfl⟩
  | eval d e => simp only [exec]; rw [eval_deeper more L e σ no]; cases eval ⟨P, fs, top :: cx, ag⟩ L e σ <;> exact .inl rfl
  | ret e =>
    simp only [exec]; rw [eval_deeper more L e σ no]
    cases eval ⟨P, fs, top :: cx, ag⟩ L e σ with
    | fail => exact .inl rfl
    | ok v σ => exact .inl (returnValue_deeper more dst h k (top :: cx) v σ)
  | returnIfAbrupt d e =>
    simp only [exec]; rw [eval_deeper more L e σ no]
    cases eval ⟨P, fs, top :: cx, ag⟩ L e σ with
    | fail => exact .inl rfl
    | ok v σ =>
      cases v with
      | completion t v w =>
        simp only [unwrapped]
        cases Nat.beq t n%"normal" with
        | true => exact .inl rfl
        | false => exact .inl (returnValue_deeper more dst h k (top :: cx) _ σ)
      | _ => exact .inl rfl
  | mustBeNormal d e =>
    simp only [exec]; rw [eval_deeper more L e σ no]
    cases eval ⟨P, fs, top :: cx, ag⟩ L e σ with
    | fail => exact .inl rfl
    | ok v σ => cases v <;> first
      | exact .inl rfl
      | (next t v w => simp only [normalOnly]; cases Nat.beq t n%"normal" <;> cases limitOf t w <;> exact .inl rfl)
  | setField r f e =>
    simp only [exec]; rw [evalAll_deeper more L [r, e] σ no]
    cases evalAll ⟨P, fs, top :: cx, ag⟩ L [r, e] σ with
    | fail => exact .inl rfl
    | ok vs σ => refine .inl ?_; simp only [putInField]; (repeat' split) <;> rfl
  | setElem l i e =>
    simp only [exec]; rw [evalAll_deeper more L [l, i, e] σ no]
    cases evalAll ⟨P, fs, top :: cx, ag⟩ L [l, i, e] σ with
    | fail => exact .inl rfl
    | ok vs σ => refine .inl ?_; simp only [putInList]; (repeat' split) <;> first | rfl | (simp_all; done)
  | jump | loop => exact .inl rfl
  | next x r skip => refine .inl ?_; simp only [exec, nextOf]; split <;> rfl
  | nextSuch x r c skip =>
    simp only [exec]; rw [seekNext_deeper more no x r]
    cases seekNext ⟨P, fs, top :: cx, ag⟩ c x r mostInAStep L σ with
    | fail => exact .inl rfl
    | ok q σ => obtain ⟨o, L'⟩ := q; cases o <;> exact .inl rfl
  | first x r xs c skip =>
    obtain ⟨hx, hc⟩ := or_false no
    simp only [exec]; rw [lookForFirst_deeper more hc x L r hx]
    cases lookForFirst ⟨P, fs, top :: cx, ag⟩ L x r xs c σ with
    | fail => exact .inl rfl
    | ok q σ => obtain ⟨o, L'⟩ := q; cases o <;> exact .inl rfl
  | search what d x xs c =>
    obtain ⟨hx, hc⟩ := or_false no
    simp only [exec]; rw [lookFor_deeper more hc x L what hx]
    cases lookFor ⟨P, fs, top :: cx, ag⟩ L what x xs c σ with
    | fail => exact .inl rfl
    | ok q σ => simp only [searched]; cases what.answer q <;> exact .inl rfl
  | branch t skip =>
    simp only [exec]; rw [test_deeper more L t σ no]
    cases test ⟨P, fs, top :: cx, ag⟩ L t σ with
    | fail => exact .inl rfl
    | ok b σ => cases b <;> exact .inl rfl
  | assert t =>
    simp only [exec]; rw [test_deeper more L t σ no]
    cases test ⟨P, fs, top :: cx, ag⟩ L t σ with
    | fail => exact .inl rfl
    | ok b σ => cases b <;> exact .inl rfl
  | resume d c v =>
    simp only [exec]; rw [evalAll_deeper more L [c, v] σ no]
    cases evalAll ⟨P, fs, top :: cx, ag⟩ L [c, v] σ with
    | fail => exact .inl rfl
    | ok vs σ => refine .inl ?_; simp only [resumeWith, runContext]; (repeat' split) <;> first | rfl | (simp_all; done)
  | suspend d r v c =>
    simp only [exec]; rw [evalAll_deeper more L [r, v, c] σ no]
    cases evalAll ⟨P, fs, top :: cx, ag⟩ L [r, v, c] σ with
    | fail => exact .inl rfl
    | ok vs σ =>
      refine .inl ?_
      simp only [suspendWith]
      split
      · rw [show isRunningContext (top :: (cx ++ more)) _ = isRunningContext (top :: cx) _ from rfl]
        split
        · split
          · exact returnValue_deeper more _ h k (top :: cx) _ _
          · rfl
        · rfl
      · rfl
      · next e => cases e
  | unsupported => exact .inl rfl

/-- So does one that asks for the topmost context with a script, when one of these has one. -/
theorem exec_script {σ : M.Store} {i : Instr} (is : asksScript i = true) (own : ownScript σ (top :: cx) = true) :
    exec alg pc L dst fs (top :: (cx ++ more)) ag k p H h ⟨P, fs, top :: (cx ++ more), ag⟩ σ i = (exec alg pc L dst fs (top :: cx) ag k p H h ⟨P, fs, top :: cx, ag⟩ σ i).deeper more := by
  unfold asksScript at is
  split at is
  case h_2 => cases is
  next d =>
  have same : Prim.scriptContext σ (top :: (cx ++ more)) = Prim.scriptContext σ (top :: cx) := ownScript_deeper more own
  show putIn alg pc L dst fs (top :: (cx ++ more)) ag h k p d (.ok (Prim.scriptContext σ (top :: (cx ++ more))) σ) = _
  rw [same]; rfl

/-- The error that a program sees at a limit is made for the realm of the running context. -/
theorem limitError_deeper {which : Name} {c : Config M H} {q : Value M × M.Store × List (Frame M.toSorts) × Nat} (he : limitError P which c = some q) : limitError P which (c.deeper more) = some q := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  unfold limitError at he ⊢
  simp only [Config.deeper] at he ⊢
  rcases cx with _ | ⟨top, cx⟩
  · rcases fs with _ | ⟨f, fs⟩
    · cases he
    cases f with
    | resumed => cases he
    | alg a pc L dst =>
      simp only at he
      split at he
      · next error fs' d _ _ =>
        have none_ : Prim.newError (M := M) ⟨P, fs', [], ag⟩ [.enum error] σ = .fail (.unsupported error) σ := rfl
        rw [none_] at he; cases he
      · cases he
  · exact he

/-- spec 031 DEC-4: a step that goes on goes on alike with more contexts below its own, when it doesn't look at them and the engine has room for all. -/
theorem step_deeper (plain : IsPlain P) {c c' : Config M H} (hs : step P H c = .next c') (no : nextReads P c = false) (has : c.context ≠ [])
    (room : c.context.length + more.length < M.limits.callDepth) : step P H (c.deeper more) = .next (c'.deeper more) := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  rcases fs with _ | ⟨f, fs⟩
  · cases hs
  cases f with
  | resumed => cases hs
  | alg alg pc L dst =>
    rcases cx with _ | ⟨top, cx⟩
    · exact absurd rfl has
    have no : (match fetch P alg pc with | some l => instrReads M.limits.tailCalls l.instr && !(asksScript l.instr && ownScript σ (top :: cx)) | none => false) = false := no
    have hs : runLine P H alg pc L dst fs (top :: cx) ag σ h k (fetch P alg pc) = .next c' := hs
    show runLine P H alg pc L dst fs (top :: (cx ++ more)) ag σ h k (fetch P alg pc) = _
    cases hl : fetch P alg pc with
    | none => rw [hl] at hs; cases hs
    | some l =>
      obtain ⟨p, i⟩ := l
      rw [hl] at hs no
      simp only [runLine] at hs ⊢
      have both : exec alg pc L dst fs (top :: (cx ++ more)) ag (k + 1) p H h ⟨P, fs, top :: (cx ++ more), ag⟩ σ i =
          (exec alg pc L dst fs (top :: cx) ag (k + 1) p H h ⟨P, fs, top :: cx, ag⟩ σ i).deeper more ∨
          ∃ why c, exec alg pc L dst fs (top :: cx) ag (k + 1) p H h ⟨P, fs, top :: cx, ag⟩ σ i = .stop why c ∧ stopsAtLimit why = false := by
        rcases Bool.and_eq_false_iff.1 no with no | no
        · exact exec_deeper more alg pc L dst h (k + 1) p plain room σ i no
        · rw [Bool.not_eq_false', Bool.and_eq_true] at no
          exact .inl (exec_script more alg pc L dst h (k + 1) p no.1 no.2)
      rcases both with e | ⟨why, c, e, is⟩
      · rw [e]
        generalize exec alg pc L dst fs (top :: cx) ag (k + 1) p H h ⟨P, fs, top :: cx, ag⟩ σ i = x at hs e
        cases x with
        | next c => cases hs; rfl
        | needs => cases hs
        | done => cases hs
        | stop why c =>
          cases why with
          | limit which =>
            simp only [seenByProgram] at hs ⊢
            cases he : limitError P which c with
            | none => rw [he] at hs; cases hs
            | some q =>
              obtain ⟨e, σ', rest, d⟩ := q
              rw [he] at hs
              simp only [StepResult.deeper, limitError_deeper more he]
              simp only at hs
              have := returnValue_deeper more (H := H) (fs := rest) (ag := c.agent) d c.host (k + 1) c.context e σ'
              rw [hs] at this
              exact this
          | _ => cases hs
      · rw [e] at hs
        cases why <;> first | cases hs | cases is

end

end

end Facts
