import Facts.Counted
import Facts.Pages.DomHost
import Facts.Pages.ClickHost
import Facts.Pages.Rounds

/-!
# A page only adds to its log

An operation of lean-web's hosts logs nothing, or one entry with the number of the step that calls it. So the entries of a log are always in the order of their steps, and a step only adds
to what was logged (`Ledger.Adds`, spec 010 FR3). That is what two runs need that never end: these are compared by their logs (`ScriptRun.Rounds`).
-/

namespace Facts

open Ecma Ecma.Machine

/-! ## Ledgers -/

/-- What one operation does to a ledger in the step `k`: no entry, or a new one with this number. What led to what makes no difference here. -/
inductive Ledger.Adds (k : Nat) (l l' : Host.Ledger) : Prop where
  | none (he : l'.effects = l.effects) (hr : l'.errors = l.errors)
  | effect (e : Host.Effect) (c : Host.CauseId) (he : l'.effects = ⟨e, c, k⟩ :: l.effects) (hr : l'.errors = l.errors)
  | error (kind : Host.ErrorKind) (name message : String) (c : Host.CauseId) (he : l'.effects = l.effects) (hr : l'.errors = ⟨kind, name, message, c, k⟩ :: l.errors)

/-- What was logged is in the entries with their steps alone. -/
theorem Logged.of_same {l l' : Host.Ledger} {k : Nat} {es : List Entry} (h : Logged l k es) (he : effectsOf l' = effectsOf l) (hr : errorsOf l' = errorsOf l) : Logged l' k es := by
  obtain ⟨ts, ht, rfl⟩ := h
  exact ⟨ts, { ht with effects := he.trans ht.effects, errors := hr.trans ht.errors }, rfl⟩

namespace Ledger

variable {k : Nat} {l l' l'' : Host.Ledger}

theorem Adds.refl (k : Nat) (l : Host.Ledger) : Adds k l l := .none rfl rfl

/-- Another ledger with the same entries does as well. -/
theorem Adds.with_same (h : Adds k l l') (he : l''.effects = l'.effects) (hr : l''.errors = l'.errors) : Adds k l l'' := by
  cases h with
  | none he' hr' => exact .none (he.trans he') (hr.trans hr')
  | effect e c he' hr' => exact .effect e c (he.trans he') (hr.trans hr')
  | error kind name message c he' hr' => exact .error kind name message c (he.trans he') (hr.trans hr')

theorem Adds.with_first (h : Adds k l l') (he : l.effects = l''.effects) (hr : l.errors = l''.errors) : Adds k l'' l' := by
  cases h with
  | none he' hr' => exact .none (he'.trans he) (hr'.trans hr)
  | effect e c he' hr' => exact .effect e c (by rw [he', he]) (hr'.trans hr)
  | error kind name message c he' hr' => exact .error kind name message c (he'.trans he) (by rw [hr', hr])

/-- What a ledger has logged by then is in the other one, at the beginning. -/
theorem Adds.logged {es : List Entry} (h : Adds (k + 1) l l') (hl : Logged l k es) : ∃ more, Logged l' (k + 1) (es ++ more) := by
  cases h with
  | none he hr => exact ⟨[], by rw [List.append_nil]; exact (hl.later (Nat.le_succ k)).of_entries he hr⟩
  | effect e c he hr =>
    refine ⟨[.effect e], (hl.log e).of_same ?_ ?_⟩
    · simp only [effectsOf, he, Host.Ledger.log, List.reverse_cons, List.map_append]; rfl
    · simp only [errorsOf, hr, Host.Ledger.log]
  | error kind name message c he hr =>
    refine ⟨[.error kind name message], (hl.report kind name message).of_same ?_ ?_⟩
    · simp only [effectsOf, he, Host.Ledger.report]
    · simp only [errorsOf, hr, Host.Ledger.report, List.reverse_cons, List.map_append]; rfl

end Ledger

/-! ## Steps -/

section
variable {M : Model} {H : HostOps M} {P : Machine.Program}

/-- A step that goes on is one step more, with or without a choice. -/
theorem steps_of_step {c c' : Config M H} {x : Option H.Choice} (h : Step P H c x c') : c'.steps = c.steps + 1 := by
  cases x with
  | none => have := counted_step P c; rw [step_of_none h] at this; exact this.2
  | some x => obtain ⟨f, hs, hx⟩ := step_of_some h; have := counted_step P c; rw [hs] at this; exact (this _ _ hx).2

/-- What every operation of a host adds to a ledger, a step adds. -/
theorem adds_of_step {ledger : H.State → Host.Ledger} (each : ∀ alg args k σ s s', Host.Leads s' (H.op alg args k σ s) → Ledger.Adds k (ledger s) (ledger s'))
    {c c' : Config M H} {x : Option H.Choice} (h : Step P H c x c') : Ledger.Adds (c.steps + 1) (ledger c.host) (ledger c'.host) := by
  rcases host_only_through_op h with e | ⟨alg, args, σ, hl⟩
  · rw [e]; exact .refl _ _
  · exact each _ _ _ _ _ _ hl

end

end Facts

/-! ## The operations of lean-web's test host -/

namespace Host.Test

open Ecma

variable {M : Model}

/-- An operation of the test host logs one entry at most, in its step. -/
def LogsOne (f : Op M (State M)) : Prop := ∀ (k : Nat) (σ : M.Store) (s s' : State M), Leads s' (f k σ s) → Facts.Ledger.Adds k s.ledger s'.ledger

/-- Goes through the cases of an operation that is unfolded in `h`, where no entry is new. -/
macro "logs_nothing" h:ident : tactic => `(tactic| (repeat' split at $h:ident) <;> first
  | exact False.elim $h
  | (cases $h:ident; exact .none rfl rfl))

theorem LogsOne.waiting {f : Op M (State M)} (h : Waiting.Does waitingIn f fun _ => Waiting.Keeps) : LogsOne f := fun k σ s s' hl => by
  rcases h k σ s s' hl with rfl | ⟨w, rfl, _⟩ <;> exact .none rfl rfl

theorem LogsOne.pure (v : Value M) : LogsOne (Op.pure v) := fun _ _ _ _ h => by cases h; exact .none rfl rfl
theorem LogsOne.list (vs : List (Value M)) : LogsOne (Op.list vs) := fun _ _ _ _ h => by cases h; exact .none rfl rfl
theorem LogsOne.unsupported (what : Name) : LogsOne (M := M) (Op.unsupported what) := fun _ _ _ _ h => False.elim h
theorem LogsOne.ofImplementation (alg : AlgId) (args : List (Value M)) : LogsOne (Op.ofImplementation alg args) := fun _ _ _ _ h => by unfold Op.ofImplementation at h; logs_nothing h

theorem LogsOne.printLine (text : Value M) : LogsOne (printLine text) := fun k σ s s' h => by
  unfold Test.printLine at h
  split at h
  · cases h; exact .effect _ _ rfl rfl
  · exact False.elim h

theorem LogsOne.reportError (error : Value M) : LogsOne (reportError error) := fun k σ s s' h => by cases h; exact .error _ _ _ _ rfl rfl

theorem LogsOne.awaitThat (ready : State M → Bool) : LogsOne (awaitThat ready) := fun k σ s s' h => by
  unfold Test.awaitThat Op.wait at h
  split at h
  · cases h; exact .none rfl rfl
  · obtain ⟨_, _, _, h⟩ := h; cases h

theorem LogsOne.goOnFrom (t : Nat) (value : Nat → Value M) : LogsOne (Waiting.goOnFrom waitingIn t value) := .waiting (Waiting.goOnFrom_keeps waitingIn t value)
theorem LogsOne.readClock (value : Nat → Value M) : LogsOne (Waiting.readClock waitingIn value) := .goOnFrom _ _
theorem LogsOne.currentTime : LogsOne (M := M) (Waiting.currentTime waitingIn) := .readClock _
theorem LogsOne.currentTimeInNanoseconds : LogsOne (M := M) (Waiting.currentTimeInNanoseconds waitingIn) := .readClock _
theorem LogsOne.monotonicNow : LogsOne (M := M) monotonicNow := .readClock _
theorem LogsOne.isInCriticalSection (WL : Option (Value M)) : LogsOne (Waiting.isInCriticalSection waitingIn WL) := .waiting (Waiting.isInCriticalSection_keeps _ _)
theorem LogsOne.waitUntil (time : Math) : LogsOne (M := M) (Waiting.waitUntil waitingIn time) := fun k σ s s' h => by
  unfold Waiting.waitUntil at h
  split at h
  · exact LogsOne.goOnFrom _ _ k σ s s' h
  · obtain ⟨_, _, _, h⟩ := h; cases h

theorem LogsOne.takeJob : LogsOne (M := M) takeJob := fun k σ s s' h => by
  unfold Test.takeJob at h
  split at h
  · next job ledger jobs hd =>
    cases h
    unfold Jobs.dequeue at hd
    split at hd <;> cases hd
    exact .none rfl rfl
  · exact False.elim h

theorem LogsOne.takeTask : LogsOne (M := M) takeTask := fun k σ s s' h => by
  unfold Test.takeTask at h
  split at h
  · cases h; exact .none rfl rfl
  · split at h
    · exact (LogsOne.goOnFrom _ _ k _ _ s' h).with_first rfl rfl
    · obtain ⟨_, _, _, h⟩ := h; cases h

/-- For a table that is written down, that is one fact for each of its operations. -/
def EachLogsOne : List (Name × Atom M) → Prop
  | [] => True
  | (_, a) :: as => LogsOne a.op ∧ EachLogsOne as

theorem EachLogsOne.named {alg : AlgId} : ∀ {as : List (Name × Atom M)}, EachLogsOne as → ∀ {a : Atom M}, named alg as = some a → LogsOne a.op
  | [], _, _, ha => by cases ha
  | (n, b) :: as, h, a, ha => by
    unfold Test.named at ha
    split at ha
    · cases ha; exact h.1
    · exact h.2.named ha

theorem LogsOne.ofEveryProgram (args : List (Value M)) : EachLogsOne (ofEveryProgram args) := by
  unfold Test.ofEveryProgram
  split
  · refine ⟨.currentTime, .currentTimeInNanoseconds, ?_, .isInCriticalSection none, .pure _, ?_, trivial⟩
    · rintro k σ s s' ⟨ch, v, σ', h⟩
      obtain ⟨_, h⟩ := choose_valid.mp h
      cases h; exact .none rfl rfl
    · intro k σ s s' h; cases h; exact .none rfl rfl
  · refine ⟨.waiting (Waiting.enterCriticalSection_keeps _ _), .waiting (Waiting.leaveCriticalSection_keeps _ _), .isInCriticalSection _,
      .waiting (Waiting.suspendAgent_keeps _ _), .waiting (Waiting.wakeAgent_keeps _ _), ?_, ?_, trivial⟩
    · intro k σ s s' h
      dsimp only at h
      unfold hostReferences at h
      logs_nothing h
    · intro k σ s s' h
      dsimp only at h
      unfold garbageToTake at h
      split at h
      · obtain ⟨ch, v, σ', h⟩ := h
        obtain ⟨_, h⟩ := choose_valid.mp h
        cases h; exact .none rfl rfl
      · exact False.elim h
  · exact ⟨.waiting (Waiting.waiterList_keeps _ _ _), trivial⟩
  · trivial

theorem LogsOne.ofTestHost (args : List (Value M)) : EachLogsOne (ofTestHost args) := by
  unfold Test.ofTestHost
  split
  · refine ⟨?_, .takeJob, ?_, ?_, .takeTask, ?_, ?_, .awaitThat _, .monotonicNow, trivial⟩ <;> (intro k σ s s' h; cases h; exact .none rfl rfl)
  · next a =>
    refine ⟨.printLine a, .reportError a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · intro k σ s s' h; dsimp only at h; unfold startRead at h; logs_nothing h
    · rintro k σ s s' ⟨ch, v, σ', h⟩
      obtain ⟨_, h⟩ := choose_valid.mp h
      cases h; exact .none rfl rfl
    · intro k σ s s' h
      dsimp only at h
      unfold awaitAgent at h
      split at h
      · exact LogsOne.awaitThat _ k σ s s' h
      · exact False.elim h
    · intro k σ s s' h; dsimp only at h; unfold Test.begin at h; logs_nothing h
    · intro k σ s s' h
      dsimp only at h
      unfold Test.retrieve at h
      split at h
      · exact False.elim h
      · cases h; exact .none rfl rfl
      · obtain ⟨_, _, _, h⟩ := h; cases h
    · intro k σ s s' h; dsimp only at h; unfold Test.takeReport at h; logs_nothing h
    · intro k σ s s' h
      dsimp only at h
      unfold timeAfter at h
      split at h
      · exact LogsOne.goOnFrom _ _ k σ s s' h
      · exact False.elim h
    · intro k σ s s' h
      dsimp only at h
      unfold sleepUntil at h
      split at h
      · exact LogsOne.waitUntil _ k σ s s' h
      · exact False.elim h
  · refine ⟨?_, ?_, trivial⟩
    · intro k σ s s' h; dsimp only at h; unfold resolveSpecifier at h; logs_nothing h
    · intro k σ s s' h; dsimp only at h; unfold Test.report at h; logs_nothing h
  · refine ⟨?_, ?_, ?_, trivial⟩
    · intro k σ s s' h; cases h; exact .none rfl rfl
    · intro k σ s s' h; dsimp only at h; unfold startAgent at h; logs_nothing h
    · intro k σ s s' h; dsimp only at h; unfold broadcast at h; logs_nothing h
  · trivial

/-- spec 010 FR3: an operation of lean-web's test host logs one entry at most, in its step. -/
theorem logs_one (alg : AlgId) (args : List (Value M)) : LogsOne ((environment M).op alg args) := by
  unfold Environment.op
  cases hf : (environment M).hooks.run alg args with
  | some f =>
    refine Hooks.run_induction (motive := LogsOne) hooks (fun _ => .pure _) (fun _ => ?_) (fun _ _ _ => ?_) (fun _ _ => ?_) (fun _ _ => .unsupported _) (fun _ _ _ => ?_)
      (fun _ => .unsupported _) (fun _ => .list _) (fun _ _ => .pure _) (fun _ _ _ _ => .unsupported _) (.list _) (fun _ _ _ _ => .pure _) (fun _ _ _ _ _ _ _ => .pure _)
      (fun _ => .pure _) (fun _ => .pure _) (fun _ _ => .pure _) (fun _ _ => .pure _) (fun _ _ => .pure _) hf
    · intro k σ s s' h; cases h; exact .none rfl rfl
    · intro k σ s s' h; change Leads s' (Jobs.callJobCallback _ _ _ _ _ k σ s) at h; unfold Jobs.callJobCallback at h; logs_nothing h
    · intro k σ s s' h; change Leads s' (enqueueGenericJob _ _ k σ s) at h; unfold enqueueGenericJob at h; logs_nothing h
    · intro k σ s s' h; change Leads s' (enqueueTimeoutJob _ _ _ k σ s) at h; unfold enqueueTimeoutJob at h; logs_nothing h
  | none =>
    cases ha : atom? alg args with
    | some a =>
      have hf : (environment M).own alg args = some a.op := by simp only [environment, ha]; rfl
      simp only [hf]
      unfold atom? at ha
      split at ha
      · next hg => cases ha; exact (LogsOne.ofTestHost args).named hg
      · exact (LogsOne.ofEveryProgram args).named ha
    | none =>
      have hf : (environment M).own alg args = none := by simp only [environment, ha]; rfl
      simp only [hf]
      exact .ofImplementation alg args

end Host.Test

/-! ## The operations of lean-web's page -/

namespace Web

open Ecma Host

variable {M : Model}

/-- An operation of a page logs one entry at most, in its step. -/
def LogsOne (f : Op M (State M)) : Prop := ∀ (k : Nat) (σ : M.Store) (s s' : State M), Leads s' (f k σ s) → Facts.Ledger.Adds k s.ledger s'.ledger

/-- Goes through the cases of an operation that is unfolded in `h`, where no entry is new. -/
macro "web_logs_nothing" h:ident : tactic => `(tactic| (repeat' split at $h:ident) <;> first
  | exact False.elim $h
  | (cases $h:ident; exact .none rfl rfl))

theorem LogsOne.pure (v : Value M) : LogsOne (Op.pure v) := fun _ _ _ _ h => by cases h; exact .none rfl rfl
theorem LogsOne.unsupported (what : Name) : LogsOne (M := M) (Op.unsupported what) := fun _ _ _ _ h => False.elim h
theorem LogsOne.wrong (op why : Name) : LogsOne (M := M) (wrong op why) := fun _ _ _ _ h => False.elim h
theorem LogsOne.ofImplementation (alg : AlgId) (args : List (Value M)) : LogsOne (Op.ofImplementation alg args) := fun _ _ _ _ h => by unfold Op.ofImplementation at h; web_logs_nothing h

theorem LogsOne.drawn {allowed : Choice → Bool} {value : Choice → Value M} : LogsOne (drawn allowed value : Op M (State M)) := fun _ _ _ _ h => by
  obtain ⟨ch, v, σ', h⟩ := h
  obtain ⟨_, h⟩ := choose_valid.mp h
  cases h; exact .none rfl rfl

/-- What happens where a page waits is no entry of its own. -/
theorem logs_happen (k : Nat) (σ : M.Store) (s : State M) (ch : Choice) : Facts.Ledger.Adds k s.ledger (happen σ s ch).2.2.ledger := by
  unfold happen
  (repeat' split) <;> first | exact .none rfl rfl | (dsimp only; exact .none rfl rfl)

theorem LogsOne.reported (σ : M.Store) (l : Ledger) (k : Nat) (kind : ErrorKind) (string : M.Str) (thrown : Value M) : Facts.Ledger.Adds k l (reported σ l k kind string thrown) := by
  unfold Web.reported
  split <;> exact .error _ _ _ _ rfl rfl

theorem LogsOne.startSteps (id : State M → Nat) (source : Name) (waiting : State M → Waiting) (steps : Value M) : LogsOne (startSteps id source waiting steps) := fun _ _ _ _ h => by
  unfold Web.startSteps at h; web_logs_nothing h

/-- For a table that is written down, that is one fact for each of its operations. -/
def EachLogsOne : List (Name × Op M (State M)) → Prop
  | [] => True
  | (_, f) :: fs => LogsOne f ∧ EachLogsOne fs

theorem EachLogsOne.named {alg : AlgId} : ∀ {fs : List (Name × Op M (State M))}, EachLogsOne fs → ∀ {f : Op M (State M)}, named alg fs = some f → LogsOne f
  | [], _, _, h => by cases h
  | (n, g) :: fs, each, f, h => by
    unfold Web.named at h
    split at h
    · cases h; exact each.1
    · exact each.2.named h

/-- The same for a table with one operation, which has a name. -/
theorem logs_named {alg : AlgId} {fs : List (Name × Op M (State M))} {f : Op M (State M)} (h : named alg fs = some f) (each : EachLogsOne fs) : LogsOne f := each.named h

theorem logs_noArgs : EachLogsOne (M := M) noArgs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .drawn, .drawn, .drawn, ?_, trivial⟩
  · intro k σ s s' h
    unfold nextWork at h
    split at h
    · obtain ⟨ch, v, σ', h⟩ := h
      obtain ⟨_, h⟩ := choose_valid.mp h
      have := logs_happen k σ s ch
      rwa [h] at this
    · exact False.elim h
  · intro k σ s s' h; cases h; exact .none rfl rfl
  · intro k σ s s' h; unfold theChosenTaskQueue at h; web_logs_nothing h
  · intro k σ s s' h; unfold hasAMicrotask at h; web_logs_nothing h
  · intro k σ s s' h; unfold dequeueAMicrotask at h; web_logs_nothing h
  · intro k σ s s' h; unfold leaveTheCause at h; web_logs_nothing h
  · intro k σ s s' h; cases h; exact .none rfl rfl
  · intro k σ s s' h; cases h; exact .none rfl rfl
  · intro k σ s s' h; cases h; exact .none rfl rfl
  · intro k σ s s' h; cases h; exact .none rfl rfl
  · intro k σ s s' h; cases h; exact .none rfl rfl

theorem logs_oneArg (a : Value M) : EachLogsOne (oneArg a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, .startSteps _ _ _ _, ?_, ?_, ?_, ?_, .unsupported _, ?_, ?_, ?_, trivial⟩
  · intro k σ s s' h; unfold hostReferences at h; web_logs_nothing h
  · intro k σ s s' h
    unfold garbageToTake at h
    split at h
    · obtain ⟨ch, v, σ', h⟩ := h
      obtain ⟨_, h⟩ := choose_valid.mp h
      cases h; exact .none rfl rfl
    · exact False.elim h
  · intro k σ s s' h; unfold enqueueAMicrotask at h; web_logs_nothing h
  · intro k σ s s' h; unfold keepTheCause at h; web_logs_nothing h
  · intro k σ s s' h
    unfold enterTheCause at h
    split at h
    · exact False.elim h
    · cases h; dsimp only; split <;> exact .none rfl rfl
  · intro k σ s s' h
    split at h
    · unfold enterTheCauses at h; web_logs_nothing h
    · exact False.elim h
  · intro k σ s s' h; unfold listOfBytes at h; web_logs_nothing h
  · intro k σ s s' h; unfold byteSequenceOf at h; web_logs_nothing h
  · intro k σ s s' h
    split at h
    · cases h; exact .none rfl rfl
    · exact False.elim h
  · intro k σ s s' h
    split at h
    · unfold takeTheFirstRunnableTask at h; web_logs_nothing h
    · exact False.elim h
  · intro k σ s s' h; split at h <;> first | exact False.elim h | (cases h; exact .none rfl rfl)
  · intro k σ s s' h; split at h <;> first | exact False.elim h | (cases h; exact .none rfl rfl)
  · intro k σ s s' h; split at h <;> first | exact False.elim h | (cases h; exact .none rfl rfl)

theorem logs_own {alg : AlgId} {args : List (Value M)} {f : Op M (State M)} (h : own alg args = some f) : LogsOne f := by
  unfold own at h
  split at h
  · exact logs_noArgs.named h
  · exact (logs_oneArg _).named h
  · refine logs_named h ⟨?_, .startSteps _ _ _ _, trivial⟩
    intro k σ s s' h; unfold appendToTaskQueue at h; web_logs_nothing h
  · refine logs_named h ⟨?_, trivial⟩
    intro k σ s s' h
    unfold logARequest at h
    split at h
    · exact False.elim h
    · cases h; exact .effect _ _ rfl rfl
  · refine logs_named h ⟨?_, trivial⟩
    intro k σ s s' h
    unfold logAnError at h
    split at h
    · cases h; exact LogsOne.reported ..
    · cases h; exact LogsOne.reported ..
    · exact False.elim h
  · refine logs_named h ⟨?_, trivial⟩
    intro k σ s s' h
    unfold waitForAnAnswer at h
    split at h
    · exact False.elim h
    · exact LogsOne.startSteps _ _ _ _ k σ s s' h
  · refine logs_named h ⟨?_, trivial⟩
    intro k σ s s' h
    unfold startATimer at h
    split at h
    · exact LogsOne.startSteps _ _ _ _ k σ s s' h
    · exact False.elim h
    · exact False.elim h
  · refine logs_named h ⟨?_, trivial⟩
    intro k σ s s' h; cases h; exact .none rfl rfl
  · refine logs_named h ⟨?_, trivial⟩
    intro k σ s s' h; cases h; exact .none rfl rfl
  · cases h

/-- spec 010 FR3: an operation of lean-web's page logs one entry at most, in its step. -/
theorem logs_one (more : StoreOps M) (assembly : AssemblyOps M) (alg : AlgId) (args : List (Value M)) : LogsOne ((environment M more assembly).op alg args) := by
  unfold Environment.op
  split
  · next f hf =>
    exact Hooks.run_induction (motive := LogsOne) hooks (fun _ => .unsupported _) (fun _ => .unsupported _) (fun _ _ _ => .unsupported _) (fun _ _ => .unsupported _) (fun _ _ => .unsupported _)
      (fun _ _ _ => .unsupported _) (fun _ => .unsupported _) (fun _ => .unsupported _) (fun _ _ => .pure _) (fun _ _ _ _ => .unsupported _) (.unsupported _) (fun _ _ _ _ => .unsupported _)
      (fun _ _ _ _ _ _ _ => .unsupported _) (fun _ => .unsupported _) (fun _ => .pure _) (fun _ _ => .pure _) (fun _ _ => .pure _) (fun _ _ => .unsupported _) hf
  · split
    · next f hf =>
      dsimp only [environment] at hf
      split at hf
      · next ho => cases hf; exact logs_own ho
      · split at hf
        · cases hf
          intro k σ s s' h; unfold onAssembly at h; web_logs_nothing h
        · obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp hf
          intro k σ s s' h; unfold onStore at h; web_logs_nothing h
    · exact .ofImplementation alg args

end Web

/-! ## The two pages -/

namespace Facts

open Ecma Ecma.Machine

section
variable {M : Model} {H : HostOps M} {P : Machine.Program} {ledger : H.State → Host.Ledger}

/-- What a page has logged until now is in the order of its steps, and there is nothing in its ledger that a later step could have logged. -/
def InOrder (ledger : H.State → Host.Ledger) (c : Config M H) : Prop := ∃ es, Logged (ledger c.host) c.steps es

/-- After a step that is so again, and whatever was logged is still there, at the beginning. -/
theorem InOrder.step (each : ∀ alg args k σ s s', Host.Leads s' (H.op alg args k σ s) → Ledger.Adds k (ledger s) (ledger s')) {c c' : Config M H} {x : Option H.Choice}
    (h : Step P H c x c') {es : List Entry} (hl : Logged (ledger c.host) c.steps es) : ∃ more, Logged (ledger c'.host) c'.steps (es ++ more) := by
  rw [steps_of_step h]
  exact (adds_of_step each h).logged hl

end

theorem leads_inside {M : Model} {State State' Choice : Type} {f : State → State'} {s' : State'} {x : HostAnswer M State Choice} (h : Host.Leads s' (answerInside f x)) :
    ∃ s, Host.Leads s x ∧ s' = f s := by
  cases x with
  | value | call => exact ⟨_, rfl, h⟩
  | stop => exact False.elim h
  | choose answer =>
    obtain ⟨ch, v, σ, h⟩ := h
    obtain ⟨⟨v', σ', s⟩, ha, h⟩ := Option.map_eq_some_iff.mp h
    cases h; exact ⟨s, ⟨ch, _, _, ha⟩, rfl⟩

/-- Whether a page only adds to its log: what is shown of it says what is in the ledger of its host, and each operation of that logs one entry at most. -/
structure LogsOnly {M : Model} (S : ScriptRun M) (ledger : S.H.State → Host.Ledger) : Prop where
  shows : ∀ {c : Config M S.H} {es : List Entry}, Logged (ledger c.host) c.steps es → S.logOf c = es
  each : ∀ alg args k σ s s', Host.Leads s' (S.H.op alg args k σ s) → Ledger.Adds k (ledger s) (ledger s')

theorem LogsOnly.grows {M : Model} {S : ScriptRun M} {ledger : S.H.State → Host.Ledger} (h : LogsOnly S ledger) : S.Grows (InOrder ledger) := fun c c' x ⟨es, hl⟩ hs => by
  obtain ⟨more, hl'⟩ := InOrder.step h.each hs hl
  refine ⟨⟨_, hl'⟩, ?_⟩
  rw [h.shows hl, h.shows hl']
  exact List.prefix_append _ _

/-- spec 010 FR3: the page with a button only adds to its log. -/
theorem Click.logs_only (p : EcmaEngine.Profile) (P : Machine.Program) : LogsOnly (Click.page p P) fun s : Host.Test.State (Page.M p) => s.ledger where
  shows hl := congrArg Shown.log (hl.shown "")
  each alg args k σ s s' hl := by
    change Host.Leads s' (match Nat.beq alg n%"Click.AwaitClick" with
      | true => .choose (Host.choose isClick fun _ => (.enum n%"unused", σ, s))
      | false => (Host.Test.environment (Page.M p)).op alg args k σ s) at hl
    split at hl
    · obtain ⟨ch, v, σ', hl⟩ := hl
      obtain ⟨_, hl⟩ := Host.choose_valid.mp hl
      cases hl; exact .none rfl rfl
    · exact Host.Test.logs_one alg args k σ s s' hl

/-- spec 010 FR3: and so does the one on lean-web's DOM. -/
theorem Dom.logs_only {p : EcmaEngine.Profile} (m : Dom.Made p) : LogsOnly (Dom.scriptRun m) fun s : Web.State (Page.M p) => s.ledger where
  shows hl := congrArg Shown.log (hl.shown _)
  each alg args k σ s s' hl := by
    change Host.Leads s' (match Nat.beq alg n%"Dom.TheElementThatIsClicked" with
      | true => Dom.theElementThatIsClicked k σ s
      | false => Facts.answerInside Dom.forget ((Web.environment (Page.M p) (Web.Bindings.bindings m.source _)).op alg args k σ s)) at hl
    split at hl
    · unfold Dom.theElementThatIsClicked at hl
      split at hl
      · obtain ⟨ch, v, σ', hl⟩ := hl
        obtain ⟨o, _, hl⟩ := Option.map_eq_some_iff.mp hl
        cases hl; exact .none rfl rfl
      · exact False.elim hl
      · exact False.elim hl
    · obtain ⟨t, ht, rfl⟩ := Facts.leads_inside hl
      exact (Web.logs_one _ _ alg args k σ s t ht).with_same rfl rfl

end Facts
