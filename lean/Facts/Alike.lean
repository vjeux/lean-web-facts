import Lean.Elab.Tactic
import Facts.Store

/-!
# When two results are alike

What an evaluation gives with unknowns, and what it gives with the values in their place (spec 020 FR8). A step that would
look into an unknown stops with a fault of its own, `unknownFault`, of which nothing is said: what comes there depends on what the
unknown is. At a limit of the implementation both runs stop, since a program can see that. And where nothing is an unknown, both stop
for the same reason, whatever it is (`Filling.both`): so nothing is refused there (spec 020 FR2).
-/

namespace Facts

open Ecma Ecma.Machine

/-- What stops a step that would look into an unknown. No step of lean-web's machine stops so. -/
def unknownFault : Fault := .unsupported n%"#unknown"

/-- Whether a fault is that something was too much for the implementation. A program can see that, as an exception. -/
def isLimit : Fault → Bool
  | .limit _ => true
  | _ => false

/-- Whether the run with the unknowns filled in has to fail for the same reason: always when it is a limit, which a program can see, and where both runs have to fail alike. -/
def Filling.fails {S : Sorts} (F : Filling S) (why : Fault) : Bool :=
  match isLimit why with
  | true => true
  | false => F.both

theorem Filling.both_of {S : Sorts} {F : Filling S} {why : Fault} (is : isLimit why = false) (fails : F.fails why = true) : F.both = true := by
  unfold Filling.fails at fails; rw [is] at fails; exact fails

theorem Filling.fails_of {S : Sorts} {F : Filling S} (both : F.both = true) (why : Fault) : F.fails why = true := by unfold Filling.fails; split <;> first | rfl | exact both

/-- Whether a result is that something fails with `why`, in a store of which `P` is so. -/
def _root_.Ecma.Machine.Res.FailsWith {M : Model} {α : Type} (why : Fault) (P : M.Store → Prop) : Res M α → Prop
  | .fail why' σ => why' = why ∧ P σ
  | .ok _ _ => False

def _root_.Ecma.Machine.Acted.FailsWith {M : Model} (why : Fault) (P : M.Store → Prop) : Acted M → Prop
  | .fail why' σ => why' = why ∧ P σ
  | .ok _ _ => False

/-- The same where no store comes of it. -/
def _root_.Except.FailsWith {ε α : Type} (why : ε) : Except ε α → Prop
  | .error why' => why' = why
  | .ok _ => False

theorem _root_.Ecma.Machine.Res.failsWith_eq {M : Model} {α : Type} {why : Fault} {P : M.Store → Prop} {x : Res M α} (h : x.FailsWith why P) : ∃ σ, x = .fail why σ ∧ P σ := by
  cases x with
  | fail _ σ => exact ⟨σ, by rw [h.1], h.2⟩
  | ok => cases h

theorem _root_.Ecma.Machine.Acted.failsWith_eq {M : Model} {why : Fault} {P : M.Store → Prop} {x : Acted M} (h : x.FailsWith why P) : ∃ σ, x = .fail why σ ∧ P σ := by
  cases x with
  | fail _ σ => exact ⟨σ, by rw [h.1], h.2⟩
  | ok => cases h

theorem _root_.Except.failsWith_eq {ε α : Type} {why : ε} {x : Except ε α} (h : x.FailsWith why) : x = .error why := by
  cases x with
  | error => exact congrArg _ h
  | ok => cases h

/-- Finds out whether a field is secret, when its name is written out. -/
simproc_decl notSecret (isSecret _) := fun e => do
  let some f ← Lean.Meta.getNatValue? (← Lean.instantiateMVars e.appArg!) | return .continue
  return .done { expr := Lean.toExpr (isSecret f), proof? := some (← Lean.Meta.mkEqRefl (Lean.toExpr (isSecret f))) }

/-- Shows of the other run that it fails alike, where it has to. -/
syntax "fails" : tactic

/-- The same where it fails for the reason of the machine, or since something isn't known (`Knowledge.reason`). Both can only be asked where nothing is unknown. -/
syntax "fails_known" : tactic

/-- Ends a goal that says of a failure that it is that one. -/
macro "failed" : tactic => `(tactic| first | exact rfl | exact ⟨rfl, by assumption⟩)

/-- When `x` gives something, `y` gives that with its unknowns filled in, and the stores after it go together. When `x` fails at a limit, `y` fails there, too, and the stores go
together. When it fails for another reason, nothing is said where something is an unknown: whoever runs with unknowns gives up there. So a function may refuse whatever it has no
proof for (spec 025 FR2). Where both runs have to fail alike, `y` fails for the same reason. -/
inductive Alike {M : Model} (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) {α β : Type} (to : α → β) : Res M α → Res M β → Prop where
  | ok {a : α} {σ τ : M.Store} (h : R σ τ) : Alike F R to (.ok a σ) (.ok (to a) τ)
  | fail {why : Fault} {σ : M.Store} {y : Res M β} (h : F.fails why = true → y.FailsWith why (R σ) := by fails) : Alike F R to (.fail why σ) y

/-- The same of what a step primitive gives. -/
inductive AlikeA {M : Model} (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) : Acted M → Acted M → Prop where
  | ok {σ τ : M.Store} {cx : List Ref} (h : R σ τ) : AlikeA F R (.ok σ cx) (.ok τ (cx.map F.addr))
  | fail {why : Fault} {σ : M.Store} {y : Acted M} (h : F.fails why = true → y.FailsWith why (R σ) := by fails) : AlikeA F R (.fail why σ) y

/-- What a result is alike to, when it is one. -/
theorem Alike.of_ok {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {α β : Type} {to : α → β} {a : α} {σ : M.Store} {x : Res M α} {y : Res M β}
    (h : Alike F R to x y) (hx : x = .ok a σ) : ∃ τ, y = .ok (to a) τ ∧ R σ τ := by
  cases h with
  | ok hR => cases hx; exact ⟨_, rfl, hR⟩
  | fail => cases hx

/-- What an evaluation reads besides the locals and the store, with the unknowns filled in. -/
def Filling.env {M : Model} (F : Filling M.toSorts) (E : Env M) : Env M :=
  ⟨E.prog, E.callers.map F.frame, E.context.map F.addr, F.addr E.agent⟩

/-- None of the arguments is an unknown. -/
def Known {S : Sorts} (F : Filling S) (vs : List (Val S)) : Prop := ∀ v ∈ vs, F.isUnknown v = false

theorem Known.head {S : Sorts} {F : Filling S} {v : Val S} {vs : List (Val S)} (h : Known F (v :: vs)) : F.isUnknown v = false := h v List.mem_cons_self
theorem Known.tail {S : Sorts} {F : Filling S} {v : Val S} {vs : List (Val S)} (h : Known F (v :: vs)) : Known F vs :=
  fun w hw => h w (List.mem_cons_of_mem _ hw)

theorem known_cons {S : Sorts} {F : Filling S} {v : Val S} {vs : List (Val S)} : Known F (v :: vs) ↔ F.isUnknown v = false ∧ Known F vs :=
  ⟨fun h => ⟨h.head, h.tail⟩, fun h w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact h.1
    · exact h.2 w hw⟩

theorem Filling.Pure.isUnknown {S : Sorts} {F : Filling S} (hF : F.Pure) (v : Val S) : F.isUnknown v = false := by
  cases v <;> first
    | rfl
    | exact F.isUnknown_sym.2 (hF.unknown _)
    | (refine F.isUnknown_real.2 ?_; unfold Filling.behind; rw [Option.bind_eq_none_iff]; exact fun r _ => hF.marks r)

/-- Where nothing is an unknown, nothing is asked of the arguments. -/
theorem Filling.Pure.known {S : Sorts} {F : Filling S} (hF : F.Pure) (vs : List (Val S)) : Known F vs := fun v _ => hF.isUnknown v

/-- A value that is known and is of the language keeps its kind. -/
theorem Filling.val_known {S : Sorts} (F : Filling S) {r : Ref} (h : F.isUnknown (.sym r) = false) : F.val (.sym r) = .sym (F.addr r) :=
  F.val_sym (F.isUnknown_sym.1 h)

theorem Filling.val_known_real {S : Sorts} (F : Filling S) {x : RealTerm} (h : F.isUnknown (.real x) = false) : F.val (.real x) = .real x :=
  F.val_real (F.isUnknown_real.1 h)

/-- Puts a Symbol or a real number in the place of what it stands for, when it is no unknown. -/
macro "known" h:term : tactic => `(tactic| first
  | rw [Filling.val_known _ $h]
  | rw [Filling.val_known_real _ $h])

/-- The same in something that is known. -/
macro "known_at" h:term:max e:ident : tactic => `(tactic| first
  | rw [Filling.val_known _ $h] at $e:ident
  | rw [Filling.val_known_real _ $h] at $e:ident)

/-- What an unknown is, or a Symbol: some value of the language. -/
theorem Filling.val_sym_lang {S : Sorts} (F : Filling S) (r : Ref) : ∃ w : LanguageValue S, F.val (.sym r) = w.val := by
  cases h : F.unknown r with
  | some w => exact ⟨w, F.val_sym_unknown h⟩
  | none => exact ⟨⟨.sym (F.addr r), rfl⟩, F.val_sym h⟩

namespace Tactic

open Lean Meta Elab Tactic

/-- What a term is stuck at: the value that the next `match` in it is about, when it is no constructor. Definitions are unfolded on the way. -/
partial def stuckAt (shared : Expr → Bool) (e : Expr) (fuel : Nat := 64) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let e ← Meta.whnfCore e
  let .const n _ := e.getAppFn | return none
  if (← isConstructorApp? e).isSome then return none
  if let some info ← getCasesInfo? n then
    let args := e.getAppArgs
    if h : info < args.size then
      let major ← whnfCore args[info]
      if major.isFVar then return some major
      if shared major then return some major
      -- the value may itself come from a `match`
      if let some x ← stuckAt shared major (fuel - 1) then return some x
      return some major
    return none
  match ← unfoldDefinition? e with
  | some e' => stuckAt shared e' (fuel - 1)
  | none => match ← delta? e with
    | some e' => stuckAt shared e' (fuel - 1)
    | none => return none
where
  /-- Where the value stands that a function goes by, if it is one that goes by cases. -/
  getCasesInfo? (n : Lean.Name) : MetaM (Option Nat) := do
    if let some (.recInfo r) := (← getEnv).find? n then return some r.getMajorIdx
    unless isCasesOnRecursor (← getEnv) n do return none
    let .inductInfo i ← getConstInfo n.getPrefix | return none
    return some (i.numParams + 1 + i.numIndices)

/-- The two sides of a goal that says of them that they are alike. -/
def sides (goal : MVarId) : MetaM (Option (Expr × Expr)) := do
  let args := (← instantiateMVars (← goal.getType)).consumeMData.getAppArgs
  if args.size < 2 then return none
  return some (args[args.size - 2]!, args[args.size - 1]!)

/-- `cases` on each value that the left side of the goal is stuck at. A value that is no variable is only taken when `all` is set: then it is
put in the place of what it is on both sides. -/
partial def peel (all : Bool) (fuel : Nat) (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  if fuel == 0 then return [goal]
  let some (lhs, rhs) ← sides goal | return [goal]
  let some x ← stuckAt (fun e => all && (rhs.find? (· == e)).isSome) lhs | return [goal]
  let (x, goal) ← match x with
    | .fvar x => pure (x, goal)
    | e =>
      unless all do return [goal]
      let (xs, goal) ← goal.generalize #[{ expr := e }]
      pure (xs[0]!, goal)
  let goals ← goal.cases x
  let mut out := []
  for g in goals do
    out := out ++ (← peel all (fuel - 1) g.mvarId)
  return out

/-- A term with its definitions unfolded and its matches taken, until it is a constructor or stuck. -/
partial def reduced (e : Expr) (fuel : Nat := 64) : MetaM Expr := do
  let e ← Meta.whnfCore e
  if fuel == 0 then return e
  if (← isConstructorApp? e).isSome then return e
  let .const n _ := e.getAppFn | return e
  if (← isProjectionFn n) then return e
  match ← unfoldDefinition? e with
  | some e' => reduced e' (fuel - 1)
  | none => match ← delta? e with
    | some e' => reduced e' (fuel - 1)
    | none => return e

/-- Puts both sides of the goal in that form. -/
def reduceSides (goal : MVarId) : MetaM MVarId := goal.withContext do
  let t := (← instantiateMVars (← goal.getType)).consumeMData
  let args := t.getAppArgs
  let n := args.size
  if n < 2 then return goal
  let args := (args.set! (n - 2) (← reduced args[n - 2]!)).set! (n - 1) (← reduced args[n - 1]!)
  goal.change (mkAppN t.getAppFn args)

/-- `reduce_sides`: unfolds both sides until they are results, or stuck. -/
elab "reduce_sides" : tactic => liftMetaTactic fun g => return [← reduceSides g]

/-- `results`: fails unless both sides are results. -/
elab "results" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some (l, r) ← sides g | throwError "no sides"
    unless (← isConstructorApp? l).isSome && (← isConstructorApp? r).isSome do throwError "a side is no result"

/-! ### That something fails -/

/-- Ends a goal by a hypothesis that says that something isn't so, when it is so by computation, or that two things are the same that aren't. -/
def byAbsurd (g : MVarId) : MetaM Bool := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if let some (_, a, b) := t.eq? then
      let a' ← reduced a
      let b' ← reduced b
      if let (some c, some c') := (← isConstructorApp? a', ← isConstructorApp? b') then
        if c.name != c'.name then
          let h ← mkExpectedTypeHint d.toExpr (← mkEq a' b')
          g.assign (← mkNoConfusion (← g.getType) h)
          return true
    else if t.isForall then
      let s ← saveState
      let (ms, _, body) ← forallMetaTelescope t
      if (← whnfR body).isFalse then
        let fits ← ms.allM fun m => do
          let p ← instantiateMVars (← inferType m)
          if let some (_, a, b) := p.eq? then
            if ← isDefEq a b then m.mvarId!.assign (← mkEqRefl a); return true
            else return false
          else return true
        if fits then
          let proof ← instantiateMVars (mkAppN d.toExpr ms)
          unless proof.hasExprMVar do
            g.assign (← mkFalseElim (← g.getType) proof)
            return true
      s.restore
  return false

/-- Ends a goal that says of a result that it is a certain failure, when it is that. -/
def byFailure (g : MVarId) : MetaM Bool := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isApp do return false
  let y ← reduced t.appArg!
  let s ← saveState
  try
    if y.isAppOf ``Except.error then
      unless ← isDefEq y.appArg! t.appFn!.appArg! do return false
      g.assign (← mkExpectedTypeHint (← mkEqRefl y.appArg!) (← g.getType))
      return true
    if y.isAppOf ``Ecma.Machine.Res.fail || y.isAppOf ``Ecma.Machine.Acted.fail then
      let args := y.getAppArgs
      let why := args[args.size - 2]!
      unless ← isDefEq why t.appFn!.appFn!.appArg! do return false
      let p := mkApp t.appFn!.appArg! args[args.size - 1]!
      let m ← mkFreshExprMVar p.headBeta
      m.mvarId!.assumption
      g.assign (← mkExpectedTypeHint (← mkAppM ``And.intro #[← mkEqRefl why, m]) (← g.getType))
      return true
  catch _ => s.restore
  return false

/-- What is read in the real run, as what is read in the other one. -/
def readsAlike : TacticM Unit := withMainContext do
  let mut lemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Facts.Fills 3 then
      let h ← Term.exprToSyntax d.toExpr
      let R := t.appArg!
      for e in ← getLCtx do
        if e.isImplementationDetail then continue
        let u ← instantiateMVars e.type
        if u.isApp && u.appFn!.isApp && u.appFn!.appFn! == R then
          let r ← Term.exprToSyntax e.toExpr
          lemmas := lemmas ++ #[← `(Lean.Parser.Tactic.simpLemma| Fills.said $h _ _ $r), ← `(Lean.Parser.Tactic.simpLemma| Fills.kind $h _ $r),
            ← `(Lean.Parser.Tactic.simpLemma| Fills.fields $h _ $r), ← `(Lean.Parser.Tactic.simpLemma| Fills.elems $h _ $r), ← `(Lean.Parser.Tactic.simpLemma| Fills.elem $h _ _ $r),
            ← `(Lean.Parser.Tactic.simpLemma| Fills.length $h _ $r), ← `(Lean.Parser.Tactic.simpLemma| Fills.prop $h _ _ $r), ← `(Lean.Parser.Tactic.simpLemma| Fills.propKeys $h _ $r),
            ← `(Lean.Parser.Tactic.simpLemma| Fills.binding $h _ _ $r), ← `(Lean.Parser.Tactic.simpLemma| Fills.suspended $h _ $r)]
          for b in ← getLCtx do
            if b.isImplementationDetail then continue
            let w ← instantiateMVars b.type
            if w.isAppOf ``Eq && (w.find? (·.isConstOf ``Facts.Filling.both)).isSome then
              let b ← Term.exprToSyntax b.toExpr
              lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| Fills.field_both $h $b _ _ $r))
    else if t.isAppOf ``Eq && (t.find? (·.isConstOf ``Facts.Filling.both)).isSome then
      let h ← Term.exprToSyntax d.toExpr
      lemmas := lemmas ++ #[← `(Lean.Parser.Tactic.simpLemma| Filling.both_sym _ $h), ← `(Lean.Parser.Tactic.simpLemma| Filling.both_real _ $h)]
  evalTactic (← `(tactic| try simp only [$lemmas,*, notSecret, List.map_cons, List.map_nil, Option.map_some, Option.map_none]))
  unless (← getGoals).isEmpty do
    evalTactic (← `(tactic| try simp only [Filling.val, Filling.vals_eq, Option.map_some, Option.map_none, Filling.env]))

/-- A term with its definitions unfolded as far as its matches can be taken, and what it is stuck at then. -/
partial def exposed (e : Expr) (fuel : Nat := 64) : MetaM (Expr × Option Expr) := do
  let e ← Meta.whnfCore e
  if fuel == 0 then return (e, none)
  if (← isConstructorApp? e).isSome then return (e, none)
  let .const n _ := e.getAppFn | return (e, if e.isFVar then some e else none)
  -- the elements of a List or an Option go through a function: what matters is what was there
  if (n == ``List.map || n == ``Option.map) && e.getAppNumArgs == 4 then
    let (xs, at?) ← exposed e.appArg! (fuel - 1)
    return (e.appFn!.app xs, at?)
  -- a number that a pattern compares
  if n == ``Decidable.decide then
    if let some (_, a, _) := (e.getArg! 0).eq? then
      if a.isFVar then return (e, some a)
  if n == ``Facts.Filling.val then
    let (v, at?) ← exposed e.appArg! (fuel - 1)
    unless (← isConstructorApp? v).isSome do return (e.appFn!.app v, at?)
  if let some info ← getCasesInfo? n then
    let args := e.getAppArgs
    if h : info < args.size then
      let (major, at?) ← exposed args[info] (fuel - 1)
      let e' := mkAppN e.getAppFn (args.set info major)
      if (← isConstructorApp? major).isSome then return ← exposed e' (fuel - 1)
      return (e', at?)
    return (e, none)
  if (← isProjectionFn n) then return (e, some e)
  match ← unfoldDefinition? e with
  | some e' => exposed e' (fuel - 1)
  | none => match ← delta? e with
    | some e' =>
      let r ← exposed e' (fuel - 1)
      return if r.2.isSome then r else (e, some e)
    | none => return (e, some e)
where
  getCasesInfo? (n : Lean.Name) : MetaM (Option Nat) := do
    if let some (.recInfo r) := (← getEnv).find? n then return some r.getMajorIdx
    unless isCasesOnRecursor (← getEnv) n do return none
    let .inductInfo i ← getConstInfo n.getPrefix | return none
    return some (i.numParams + 1 + i.numIndices)

/-- A term with its definitions unfolded until `x` can be seen in it. Its matches stay. -/
partial def surfaced (x e : Expr) (fuel : Nat := 64) : MetaM Expr := do
  let seen (e : Expr) : Bool := (e.find? (· == x)).isSome
  if fuel == 0 || seen e then return e
  let e ← Meta.whnfCore e
  if seen e then return e
  if let some app ← matchMatcherApp? e then
    return { app with discrs := ← app.discrs.mapM (surfaced x · (fuel - 1)) }.toExpr
  let .const n _ := e.getAppFn | return e
  if (n == ``List.map || n == ``Option.map) && e.getAppNumArgs == 4 then return e.appFn!.app (← surfaced x e.appArg! (fuel - 1))
  if (← isConstructorApp? e).isSome then return mkAppN e.getAppFn (← e.getAppArgs.mapM (surfaced x · (fuel - 1)))
  match ← unfoldDefinition? e with
  | some e' => surfaced x e' (fuel - 1)
  | none => return e

/-- Shows that something fails, by cases on what it is stuck at. -/
partial def showFailure (fuel : Nat) : TacticM Unit := do
  if ← byFailure (← getMainGoal) then replaceMainGoal []; return
  if ← byAbsurd (← getMainGoal) then replaceMainGoal []; return
  if fuel == 0 then throwError "no end of cases"
  readsAlike
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  if ← byFailure g then replaceMainGoal []; return
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isApp do throwError "no failure"
  let (_, some x) ← g.withContext (exposed t.appArg!) | throwError "stuck: {g}"
  let (x, g) ← match x with
    | .fvar x => pure (x, g)
    | e =>
      -- what is read there is what is read in the other run, and that is known or not
      let y ← g.withContext (surfaced e t.appArg!)
      let g ← g.change (t.appFn!.app y)
      setGoals [g]
      let before ← instantiateMVars (← g.getType)
      readsAlike
      let [g] ← getGoals | return
      if (← instantiateMVars (← g.getType)) != before then return ← showFailure (fuel - 1)
      g.withContext do
        let mut g := g
        let mut hyps := #[]
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let t ← instantiateMVars d.type
          if let some (_, a, b) := t.eq? then
            unless a.isFVar do
              let (_, some x) ← exposed a | continue
              if ← withReducible (isDefEq x e) then
                g ← g.replaceLocalDeclDefEq d.fvarId (← mkEq (← surfaced x a) b)
                hyps := hyps.push d.fvarId
                continue
          if (t.find? (· == e)).isSome then hyps := hyps.push d.fvarId
        let (_, xs, g') ← g.withContext (g.generalizeHyp #[{ expr := e }] hyps)
        pure (xs[0]!, g')
  let goals ← g.withContext do return (← g.cases x).toList.map (·.mvarId)
  for g in goals do
    setGoals [g]
    showFailure (fuel - 1)

/-- Shows that the right side is the failure that the goal speaks of, by cases on what it is stuck at, one after the other. What it reads from the store is what the left side reads
there. -/
elab "show_failure" : tactic => do
  let others := (← getGoals).tail
  showFailure 24
  setGoals others

/-- `peel n`: `cases` on the variables that the left side is stuck at, up to `n` one after the other. -/
elab "peel" n:num : tactic => liftMetaTactic fun g => peel false n.getNat g
/-- `peel! n`: the same, also of what is read from the store. -/
elab "peel!" n:num : tactic => liftMetaTactic fun g => peel true n.getNat g

end Tactic

/-! The ways in which `fails` shows that something fails alike. The last one is tried first. -/

-- something fails for the reason of the machine, or since something isn't known
macro_rules | `(tactic| fails) => `(tactic| fails_known)
-- by cases on the values that the right side looks at
macro_rules | `(tactic| fails) => `(tactic| (intro _; show_failure))
-- the same, where nothing is an unknown, since it isn't a limit
macro_rules | `(tactic| fails) => `(tactic| (intro both; replace both : Filling.both _ = true := both; show_failure))
-- a part of it has failed, and that one alike
macro_rules | `(tactic| fails) => `(tactic| (intro both; obtain ⟨_, e, _⟩ := Ecma.Machine.Res.failsWith_eq (‹_ = true → Ecma.Machine.Res.FailsWith _ _ _› both); subst e; failed))
-- something is an unknown here
macro_rules | `(tactic| fails) => `(tactic| exact fun both => Bool.noConfusion ((show Filling.both _ = true from both).symm.trans (by assumption) : true = false))
-- by computation
macro_rules | `(tactic| fails) => `(tactic| exact fun _ => ⟨rfl, by assumption⟩)
macro_rules | `(tactic| fails) => `(tactic| exact fun _ => rfl)

/-- Rewrites what the right side reads from the store to what the left side reads. -/
macro "fill" h:ident hR:ident "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [List.map_cons, List.map_nil, Filling.val, Filling.vals_eq, Option.map_some, Option.map_none, Fills.kind $h _ $hR,
    Fills.said $h _ _ $hR, notSecret, Fills.fields $h _ $hR, Fills.elems $h _ $hR, Fills.elem $h _ _ $hR, Fills.length $h _ $hR, Fills.propKeys $h _ $hR,
    Fills.binding $h _ _ $hR, Fills.suspended $h _ $hR, Filling.env, $ls,*])

section
variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## What many primitives are made of -/

theorem newList_alike (h : Fills M F R) (hR : R σ τ) (vs : List (Value M)) : Alike F R F.val (Prim.newList vs σ) (Prim.newList (vs.map F.val) τ) := by
  have hr : (M.alloc τ n%"List" []).1 = F.addr (M.alloc σ n%"List" []).1 := h.alloc_ref n%"List" [] hR
  have hs := h.alloc n%"List" [] hR
  show Alike F R F.val (.ok (.list (M.alloc σ n%"List" []).1) (M.setElems (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 vs))
    (.ok (.list (M.alloc τ n%"List" []).1) (M.setElems (M.alloc τ n%"List" []).2 (M.alloc τ n%"List" []).1 (vs.map F.val)))
  rw [hr]
  exact .ok (h.setElems _ vs hs (h.alloc_alone n%"List" [] hR))

/-- A new List of values that have no unknowns and no addresses in them. -/
theorem newList_alike' (h : Fills M F R) (hR : R σ τ) {vs : List (Value M)} (hv : vs.map F.val = vs) :
    Alike F R F.val (Prim.newList vs σ) (Prim.newList vs τ) := by
  have := newList_alike h hR vs
  rwa [hv] at this

theorem alloc_alike (h : Fills M F R) (hR : R σ τ) (k : Name) (fs : List (Name × Value M)) (to : Ref → Value M) (hto : ∀ r, F.val (to r) = to (F.addr r)) :
    Alike F R F.val (.ok (to (M.alloc σ k fs).1) (M.alloc σ k fs).2) (.ok (to (M.alloc τ k (F.fields fs)).1) (M.alloc τ k (F.fields fs)).2) := by
  rw [h.alloc_ref k fs hR, ← hto]
  exact .ok (h.alloc k fs hR)

theorem fieldOf_there {r : Ref} {f : Name} : M.field σ r f ≠ .absent → Prim.fieldOf σ r f = .ok (M.field σ r f) σ := by
  unfold Prim.fieldOf
  generalize M.field σ r f = v
  intro hv
  cases v <;> first
    | exact absurd rfl hv
    | rfl

theorem fieldOf_absent {r : Ref} {f : Name} (h : M.field σ r f = .absent) : Prim.fieldOf σ r f = .fail (.stuck f) σ := by
  unfold Prim.fieldOf
  rw [h]

theorem fieldOf_alike (h : Fills M F R) (hR : R σ τ) (r : Ref) (f : Name) (hn : F.hidden r f = false) :
    Alike F R F.val (Prim.fieldOf σ r f) (Prim.fieldOf τ (F.addr r) f) := by
  have hf := h.field r f hR hn
  by_cases ha : M.field σ r f = .absent
  · rw [fieldOf_absent ha, fieldOf_absent (hf.trans (by rw [ha]; rfl))]; exact .fail
  · rw [fieldOf_there ha, fieldOf_there (by rw [hf]; exact fun e => ha ((F.val_absent_iff _).1 e)), hf]
    exact .ok hR

/-- A result without unknowns or addresses in it. -/
theorem ok_same (hR : R σ τ) {v : Value M} (hv : F.val v = v) : Alike F R F.val (.ok v σ) (.ok v τ) := by
  have := Alike.ok (F := F) (to := F.val) (a := v) hR
  rwa [hv] at this

theorem newString_alike (hR : R σ τ) (us : List Nat) : Alike F R F.val (Prim.newString us σ : Res M (Value M)) (Prim.newString us τ) := by
  unfold Prim.newString
  split
  · exact .ok hR
  · exact .fail

theorem defined_alike (hR : R σ τ) (x : Option Math) : Alike F R F.val (Prim.defined x σ : Res M (Value M)) (Prim.defined x τ) := by
  cases x with
  | none => exact .fail
  | some x => exact .ok hR

end

/-- A primitive does with unknowns what it does with the values in their place, when none of its arguments is an unknown. -/
def Follows {M : Model} (p : Env M → List (Value M) → M.Store → Res M (Value M)) : Prop :=
  ∀ {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} (_ : Fills M F R) {E : Env M} {σ τ : M.Store} (_ : R σ τ) (args : List (Value M)),
    Known F args → Alike F R F.val (p E args σ) (p (F.env E) (args.map F.val) τ)

/-- Ends a goal in which both sides are results, or make a List or a String, or read a field. -/
macro "close" h:ident hR:ident : tactic => `(tactic| first
  | with_reducible exact newList_alike $h $hR _
  | ((with_reducible refine newList_alike' $h $hR ?_); rfl)
  | with_reducible exact fieldOf_alike $h $hR _ _
  | with_reducible exact newString_alike $hR _
  | with_reducible exact defined_alike $hR _
  | (reduce_sides; results; first
    | exact .fail
    | exact .ok $hR
    | exact .fail
    | exact alloc_alike $h $hR _ _ .record fun _ => rfl
    | exact alloc_alike $h $hR _ _ .obj fun _ => rfl))

/-- The same for a value from the store that a primitive takes for one of the specification's: an unknown is none of those. -/
macro "close_read" h:ident hR:ident : tactic => `(tactic| first
  | close $h $hR
  | exact .fail
  | (obtain ⟨⟨w, hw⟩, e⟩ := Filling.val_sym_lang _ _
     rw [e]
     cases w <;> first
       | (cases hw; done)
       | close $h $hR))

/-- Proves for a primitive that it follows, by cases on its arguments. -/
macro "prim_with" h:ident hR:ident hk:ident "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  peel 12
  all_goals (try simp only [known_cons, Filling.isUnknown, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at $hk:ident)
  all_goals first
    | (reduce_sides; results; exact .fail)
    | (fill $h $hR [$ls,*, $hk:ident]; first
      | close $h $hR
      | (simp only [← List.map_take, ← List.map_drop, ← List.map_reverse, ← List.map_append, ← List.map_replicate]; close $h $hR)
      | (peel! 12; all_goals first
        | close $h $hR
        | close_read $h $hR
        | (simp only [Filling.val, Filling.vals_eq, Option.map_some, Option.map_none, List.map_cons, List.map_nil, ← List.map_replicate]; close $h $hR)))))

/-- The same, without other lemmas about what it is made of. -/
macro "prim" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (intro F R h E σ τ hR args hk; prim_with h hR hk [$ls,*]))

end Facts
