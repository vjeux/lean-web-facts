import Facts.Ground
import Facts.Inside
import Host.Test.State

/-!
# Promise jobs, with unknowns

lean-web's test host keeps the promise jobs that wait (§9.5.5), and it notes why each of them runs: the number of what led to it is in the queue, and in the
[[HostDefined]] field of each JobCallback Record (§9.5.1). When some values aren't known, a host does the same with its jobs, since it never looks into them. `jobs_go`
says so for every host that has such a queue, whatever else it keeps (spec 020 FR8, spec 025 FR2): an `async` function of a page that gets an answer, and a `then` of one
that waits for clicks.

The numbers only grow. A page that is to come back to a state in which it was has a host that forgets them after each operation (`Jobs.forget`), and then the real one has
to forget them, too. Nobody can see them (spec 010 FR3).
-/

namespace Facts

open Ecma Ecma.Machine
open Host.Test (State)

/-! ## The queue -/

/-- A promise job that hasn't run yet (`Host.PendingJob`): what is called, its realm, and the script or module that is active then. `cause` is the number of what led to
it. -/
structure Job (S : Sorts) where
  job : Val S
  realm : Val S
  scriptOrModule : Val S
  cause : Nat

/-- The promise jobs that wait, the next one first. `causes` is how many numbers there are, and `current` is the number of what led to what runs now. -/
structure Jobs (S : Sorts) where
  queue : List (Job S) := []
  causes : Nat := 1
  current : Nat := 0

/-- The same jobs, as if nothing had led to anything so far. -/
def Jobs.forget {S : Sorts} (js : Jobs S) : Jobs S := { js with causes := 1, current := 0 }

/-- Whether each address in the jobs is below `n`, but for the unknowns. -/
def Knowledge.withinJobs {S : Sorts} (K : Knowledge S) (n : Nat) (js : Jobs S) : Bool :=
  js.queue.all fun j => K.within n j.job && K.within n j.realm && K.within n j.scriptOrModule

theorem Knowledge.withinJobs_mono {S : Sorts} {K K' : Knowledge S} {n m : Nat} (hK : K.Less K') (hn : n ≤ m) {js : Jobs S} (h : K.withinJobs n js = true) :
    K'.withinJobs m js = true := List.all_eq_true.2 fun j hj => by
  have := List.all_eq_true.1 h j hj
  simp only [Bool.and_eq_true] at this ⊢
  exact ⟨⟨Knowledge.within_mono hK hn this.1.1, Knowledge.within_mono hK hn this.1.2⟩, Knowledge.within_mono hK hn this.2⟩

section
variable {M : Model} {F G : Filling M.toSorts} {K : Knowledge M.toSorts} {js : Jobs M.toSorts} {t : State M} {n : Nat}

/-- A job with its unknowns filled in. -/
def Filling.job (F : Filling M.toSorts) (j : Job M.toSorts) : Host.PendingJob M :=
  { job := F.val j.job, realm := F.val j.realm, cause := j.cause, scriptOrModule := F.val j.scriptOrModule }

/-- The jobs of the real host are these, with the unknowns filled in. -/
structure Jobs.Are (F : Filling M.toSorts) (js : Jobs M.toSorts) (t : State M) : Prop where
  queue : t.jobs = js.queue.map F.job
  causes : t.ledger.causes.next = js.causes
  current : t.ledger.current = js.current

/-- The jobs that a host has. -/
def Jobs.of (t : State M) : Jobs M.toSorts :=
  { queue := t.jobs.map fun j => ⟨j.job, j.realm, j.scriptOrModule, j.cause⟩, causes := t.ledger.causes.next, current := t.ledger.current }

/-- They are those jobs, when the filling changes nothing. -/
theorem Jobs.of_are (h : ∀ v, F.val v = v) (t : State M) : (Jobs.of t).Are F t where
  queue := by
    unfold Jobs.of
    rw [List.map_map]
    exact ((List.map_congr_left fun j _ => by simp only [Function.comp, Filling.job, h]).trans (List.map_id' _)).symm
  causes := rfl
  current := rfl

/-- Another filling that says the same of the addresses and the unknowns in them does as well. -/
theorem Jobs.Are.agree (h : js.Are F t) (hA : Agree K n F G) (hw : K.withinJobs n js = true) : js.Are G t where
  queue := h.queue.trans <| List.map_congr_left fun j hj => by
    have := List.all_eq_true.1 hw j hj
    simp only [Bool.and_eq_true] at this
    simp only [Filling.job, hA.val this.1.1, hA.val this.1.2, hA.val this.2]
  causes := h.causes
  current := h.current

/-- The real host's state, as if nothing had led to anything so far. -/
def forgetCauses (t : State M) : State M := { t with ledger := { t.ledger with causes := Host.Ledger.start.causes, current := Host.Ledger.start.current } }

theorem Jobs.Are.forget (h : js.Are F t) : js.forget.Are F (forgetCauses t) := ⟨h.queue, rfl, rfl⟩

/-- Only the jobs have changed, and what is noted of why something runs. -/
def OnlyJobs (t t' : State M) : Prop := ∃ jobs causes current, t' = { t with jobs, ledger := { t.ledger with causes, current } }

theorem OnlyJobs.refl (t : State M) : OnlyJobs t t := ⟨t.jobs, t.ledger.causes, t.ledger.current, rfl⟩

theorem OnlyJobs.effects {t' : State M} (h : OnlyJobs t t') : t'.ledger.effects = t.ledger.effects := by obtain ⟨_, _, _, rfl⟩ := h; rfl
theorem OnlyJobs.errors {t' : State M} (h : OnlyJobs t t') : t'.ledger.errors = t.ledger.errors := by obtain ⟨_, _, _, rfl⟩ := h; rfl

/-- Nothing but promise jobs can wait: there is no task and no timer, and nobody waits for a notification. -/
structure Idle (t : State M) : Prop where
  tasks : t.tasks = []
  timers : t.timers = []
  lists : t.waiting.lists = []

/-- Whether that is so. -/
def idle (t : State M) : Bool := t.tasks.isEmpty && t.timers.isEmpty && t.waiting.lists.isEmpty

theorem idle_spec (h : idle t = true) : Idle t := by
  simp only [idle, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem Idle.only {t' : State M} (h : Idle t) (ho : OnlyJobs t t') : Idle t' := by obtain ⟨_, _, _, rfl⟩ := ho; exact ⟨h.tasks, h.timers, h.lists⟩

end

/-! ## Its operations -/

/-- What `Jobs.op` answers. -/
def jobNames : List Name := [n%"HostHasJob", n%"HostTakeJob", n%"HostHasTask", n%"HostAwaitsTask", n%"HostMakeJobCallback", n%"HostSchedulePromiseJob", n%"HostCallJobCallback"]

/-- What a host in which nothing but promise jobs can wait does with them: as lean-web's operations (`Host.Jobs`, `Host.Test.takeJob`). `none` stands for every other
operation. -/
def Jobs.op (M : Model) {Choice : Type} (a : AlgId) (args : List (Value M)) (σ : M.Store) (js : Jobs M.toSorts) : Option (HostAnswer M (Jobs M.toSorts) Choice) :=
  match args with
  | [] => match Nat.beq a n%"HostHasJob", Nat.beq a n%"HostTakeJob", Nat.beq a n%"HostHasTask" || Nat.beq a n%"HostAwaitsTask" with
    | true, _, _ => some (.value (.bool !js.queue.isEmpty) σ js)
    | false, true, _ => match js.queue with
      | [] => some (.stop (.unsupported a))
      | j :: queue =>
        let made := M.alloc σ n%"Record" [(n%"Job", j.job), (n%"Realm", j.realm), (n%"ScriptOrModule", j.scriptOrModule)]
        some (.value (.record made.1) made.2 { js with queue, current := j.cause })
    | false, false, true => some (.value (.bool false) σ js)
    | false, false, false => none
  | [callback] => match Nat.beq a n%"HostMakeJobCallback" with
    | true =>
      let made := M.alloc σ n%"JobCallback Record" [(n%"Callback", callback), (n%"HostDefined", Host.Jobs.causeValue js.current)]
      some (.value (.record made.1) made.2 js)
    | false => none
  | [x, y, z] => match Nat.beq a n%"HostSchedulePromiseJob", Nat.beq a n%"HostCallJobCallback" with
    | true, _ => some (.value Host.unused σ { js with queue := js.queue ++ [⟨x, y, z, js.current⟩] })
    | false, true => match x with
      | .record r => match Host.Jobs.cause? (M.field σ r n%"HostDefined") with
        | some c => match Nat.blt c js.causes with
          | true => some (.call n%"Call" [M.field σ r n%"Callback", y, z] σ { js with causes := js.causes + 1, current := js.causes })
          | false => some (.stop (.unsupported a))
        | none => some (.stop (.unsupported a))
      | _ => some (.stop (.unsupported a))
    | false, false => none
  | _ => none

section
variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {js : Jobs M.toSorts} {t : State M} {Choice : Type}

theorem Jobs.op_named {a : AlgId} {args : List (Value M)} {x : HostAnswer M (Jobs M.toSorts) Choice} (h : js.op M a args σ = some x) : a ∈ jobNames := by
  have is {n : Name} (hn : n ∈ jobNames) (h : Nat.beq a n = true) : a ∈ jobNames := Nat.beq_eq.mp h ▸ hn
  unfold Jobs.op at h
  split at h
  · split at h
    · next ha => exact is (by decide) ha
    · next ha => exact is (by decide) ha
    · next ha =>
      rcases Bool.or_eq_true_iff.1 ha with ha | ha
      · exact is (by decide) ha
      · exact is (by decide) ha
    · cases h
  · split at h
    · next ha => exact is (by decide) ha
    · cases h
  · split at h
    · next ha => exact is (by decide) ha
    · next ha => exact is (by decide) ha
    · cases h
  · cases h

/-! ## The real host does the same -/

theorem op_hasJob (k : Nat) (σ : M.Store) (s : State M) : (Host.Test.environment M).toOps.op n%"HostHasJob" [] k σ s = .value (.bool !s.jobs.isEmpty) σ s := rfl
theorem op_takeJob (k : Nat) (σ : M.Store) (s : State M) : (Host.Test.environment M).toOps.op n%"HostTakeJob" [] k σ s = Host.Test.takeJob k σ s := rfl
theorem op_hasTask (k : Nat) (σ : M.Store) (s : State M) : (Host.Test.environment M).toOps.op n%"HostHasTask" [] k σ s = Host.Test.hasTask k σ s := rfl
theorem op_awaitsTask (k : Nat) (σ : M.Store) (s : State M) : (Host.Test.environment M).toOps.op n%"HostAwaitsTask" [] k σ s = Host.Test.awaitsTask k σ s := rfl
theorem op_makeJobCallback (v : Value M) (k : Nat) (σ : M.Store) (s : State M) :
    (Host.Test.environment M).toOps.op n%"HostMakeJobCallback" [v] k σ s = Host.Jobs.makeJobCallback State.ledger v k σ s := rfl
theorem op_schedulePromiseJob (v w x : Value M) (k : Nat) (σ : M.Store) (s : State M) :
    (Host.Test.environment M).toOps.op n%"HostSchedulePromiseJob" [v, w, x] k σ s = Host.Test.schedulePromiseJob v w x k σ s := rfl
theorem op_callJobCallback (v w x : Value M) (k : Nat) (σ : M.Store) (s : State M) :
    (Host.Test.environment M).toOps.op n%"HostCallJobCallback" [v, w, x] k σ s = Host.Jobs.callJobCallback State.ledger State.setLedger v w x k σ s := rfl

theorem Idle.hasTask (h : Idle t) (k : Nat) (σ : M.Store) : Host.Test.hasTask k σ t = .value (.bool false) σ t := by
  unfold Host.Test.hasTask
  rw [h.tasks, h.timers]; rfl

theorem Idle.awaitsTask (h : Idle t) (k : Nat) (σ : M.Store) : Host.Test.awaitsTask k σ t = .value (.bool false) σ t := by
  unfold Host.Test.awaitsTask Host.Test.awaitsNotification
  rw [h.tasks, h.timers, h.lists]; rfl

/-- spec 025 FR2: whatever else a host keeps, the real one does with its promise jobs what is done here, with the values in the place of the unknowns. -/
theorem jobs_go {Choice' : Type} {to : Host.Choice → Choice' → Prop} (nb : F.both = false) (h : Fills M F R) (hR : R σ τ) (hj : js.Are F t) (hi : Idle t) {a : AlgId}
    {args : List (Value M)} {x : HostAnswer M (Jobs M.toSorts) Choice'} (hx : js.op M a args σ = some x) (k' : Nat) :
    AnswersAlike to F R (fun js' t' => js'.Are F t' ∧ OnlyJobs t t') x ((Host.Test.environment M).toOps.op a (args.map F.val) k' τ t) := by
  unfold Jobs.op at hx
  split at hx
  · split at hx
    · next ha =>
      obtain rfl := Nat.beq_eq.mp ha
      cases hx
      rw [List.map_nil, op_hasJob, hj.queue, List.isEmpty_map]
      exact .value (v := .bool _) hR ⟨hj, .refl t⟩
    · next ha =>
      obtain rfl := Nat.beq_eq.mp ha
      split at hx
      · cases hx; exact .stop
      · next j queue hq =>
        cases hx
        have hjobs : t.jobs = F.job j :: queue.map F.job := by rw [hj.queue, hq]; rfl
        rw [List.map_nil, op_takeJob]
        unfold Host.Test.takeJob Host.Jobs.dequeue
        rw [hjobs]
        have hr := h.alloc_ref n%"Record" [(n%"Job", j.job), (n%"Realm", j.realm), (n%"ScriptOrModule", j.scriptOrModule)] hR
        show AnswersAlike to F R _ _ (.value (.record (M.alloc τ n%"Record" (F.fields [(n%"Job", j.job), (n%"Realm", j.realm), (n%"ScriptOrModule", j.scriptOrModule)])).1) _ _)
        rw [hr]
        exact .value (v := .record _) (h.alloc n%"Record" [(n%"Job", j.job), (n%"Realm", j.realm), (n%"ScriptOrModule", j.scriptOrModule)] hR) ⟨⟨rfl, hj.causes, rfl⟩, _, _, _, rfl⟩
    · next ha =>
      cases hx
      rcases Bool.or_eq_true_iff.1 ha with ha | ha
      · obtain rfl := Nat.beq_eq.mp ha
        rw [List.map_nil, op_hasTask, hi.hasTask]
        exact .value (v := .bool _) hR ⟨hj, .refl t⟩
      · obtain rfl := Nat.beq_eq.mp ha
        rw [List.map_nil, op_awaitsTask, hi.awaitsTask]
        exact .value (v := .bool _) hR ⟨hj, .refl t⟩
    · cases hx
  · next callback =>
    split at hx
    · next ha =>
      obtain rfl := Nat.beq_eq.mp ha
      cases hx
      rw [List.map_cons, List.map_nil, op_makeJobCallback]
      have hr := h.alloc_ref n%"JobCallback Record" [(n%"Callback", callback), (n%"HostDefined", Host.Jobs.causeValue js.current)] hR
      have hs := h.alloc n%"JobCallback Record" [(n%"Callback", callback), (n%"HostDefined", Host.Jobs.causeValue js.current)] hR
      unfold Host.Jobs.makeJobCallback
      rw [hj.current]
      show AnswersAlike to F R _ _ (.value (.record (M.alloc τ n%"JobCallback Record" (F.fields [(n%"Callback", callback), (n%"HostDefined", Host.Jobs.causeValue js.current)])).1) _ _)
      rw [hr]
      exact .value (v := .record _) hs ⟨hj, .refl t⟩
    · cases hx
  · next x y z =>
    split at hx
    · next ha =>
      obtain rfl := Nat.beq_eq.mp ha
      cases hx
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, op_schedulePromiseJob]
      unfold Host.Test.schedulePromiseJob Host.Jobs.enqueue
      refine .value (v := .enum _) hR ⟨⟨?_, hj.causes, hj.current⟩, _, _, _, rfl⟩
      show t.jobs ++ _ = _
      rw [hj.queue, List.map_append, hj.current]; rfl
    · next ha =>
      obtain rfl := Nat.beq_eq.mp ha
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, op_callJobCallback]
      split at hx
      · next r =>
        split at hx
        · next c hc =>
          split at hx
          · next hlt =>
            cases hx
            have he : M.field τ (F.addr r) n%"HostDefined" = M.field σ r n%"HostDefined" := by
              rw [h.plain r n%"HostDefined" hR]
              revert hc
              generalize M.field σ r n%"HostDefined" = v
              intro hc
              unfold Host.Jobs.cause? at hc
              split at hc
              · rfl
              · cases hc
            show AnswersAlike to F R _ _ (Host.Jobs.callJobCallback State.ledger State.setLedger (.record (F.addr r)) (F.val y) (F.val z) k' τ t)
            unfold Host.Jobs.callJobCallback
            simp only [he, hc, hj.causes, hlt]
            have hv : [M.field τ (F.addr r) n%"Callback", F.val y, F.val z] = [M.field σ r n%"Callback", y, z].map F.val := by rw [h.plain r n%"Callback" hR]; rfl
            rw [hv]
            refine .call hR ⟨⟨hj.queue, ?_, ?_⟩, _, _, _, rfl⟩
            · show Nat.succ t.ledger.causes.next = _; rw [hj.causes]
            · exact hj.causes
          · cases hx; exact .stop
        · cases hx; exact .stop
      · cases hx; exact .stop
    · cases hx
  · cases hx

end

end Facts
