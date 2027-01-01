import Facts.Web.Page

/-!
# Tasks, timers and what happens next, with unknowns

Which task may run, which timer may fire and what the user may do says the host of a page from the sources, the numbers and the times of what waits, and never from what it
does. So the real page has the same choices as a run with unknowns, and after each of them the two are alike again (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## What waits -/

theorem takeTask_map (source : Name) : ∀ ts : List (Web.Task M), Web.takeTask source (ts.map F.task) = (Web.takeTask source ts).map fun p => (F.task p.1, p.2.map F.task)
  | [] => rfl
  | t :: ts => by
    have ih := takeTask_map source ts
    simp only [List.map_cons, Web.takeTask]
    show (match Nat.beq t.source source with | true => _ | false => _) = _
    cases Nat.beq t.source source with
    | true => rfl
    | false =>
      simp only [ih]
      cases Web.takeTask source ts <;> rfl

theorem takeParallel_map (id : Nat) : ∀ ps : List (Web.Parallel M),
    Web.takeParallel id (ps.map F.parallel) = (Web.takeParallel id ps).map fun p => (F.parallel p.1, p.2.map F.parallel)
  | [] => rfl
  | p :: ps => by
    have ih := takeParallel_map id ps
    simp only [List.map_cons, Web.takeParallel]
    show (match Nat.beq p.id id with | true => _ | false => _) = _
    cases Nat.beq p.id id with
    | true => rfl
    | false =>
      simp only [ih]
      cases Web.takeParallel id ps <;> rfl

theorem isInUse_map (id : Nat) : ∀ ps : List (Web.Parallel M), Web.State.isInUse id (ps.map F.parallel) = Web.State.isInUse id ps
  | [] => rfl
  | p :: ps => by
    show (Nat.beq p.id id || Web.State.isInUse id (ps.map F.parallel)) = (Nat.beq p.id id || Web.State.isInUse id ps)
    rw [isInUse_map id ps]

theorem hasTask_map (source : Name) : ∀ ts : List (Web.Task M), Web.State.hasTask source (ts.map F.task) = Web.State.hasTask source ts
  | [] => rfl
  | t :: ts => by
    show (match Nat.beq t.source source with | true => true | false => Web.State.hasTask source (ts.map F.task)) = _
    rw [hasTask_map source ts]; rfl

theorem runnable_map (ts : List (Web.Task M)) : ∀ (sources : List Name) (i : Nat), Web.State.runnable (ts.map F.task) sources i = Web.State.runnable ts sources i
  | [], _ => rfl
  | source :: rest, i => by simp only [Web.State.runnable, hasTask_map, runnable_map ts rest]

theorem mayQueue_map (source : Name) (since : Nat) : ∀ ts : List (Web.Task M), Web.State.mayQueue source since (ts.map F.task) = Web.State.mayQueue source since ts
  | [] => rfl
  | t :: ts => by
    show (match Nat.beq t.source source && Nat.blt t.made since with | true => false | false => Web.State.mayQueue source since (ts.map F.task)) = _
    rw [mayQueue_map source since ts]; rfl

theorem waitsFor_map (ordering : Utf16) (milliseconds : Nat) : ∀ ps : List (Web.Parallel M),
    Web.State.waitsFor ordering milliseconds (ps.map F.parallel) = Web.State.waitsFor ordering milliseconds ps
  | [] => rfl
  | p :: ps => by
    have ih := waitsFor_map ordering milliseconds ps
    simp only [List.map_cons, Web.State.waitsFor, ih]
    rfl

theorem isUserBusy_map : ∀ ps : List (Web.Parallel M), Web.State.isUserBusy (ps.map F.parallel) = Web.State.isUserBusy ps
  | [] => rfl
  | p :: ps => by
    have ih := isUserBusy_map ps
    simp only [List.map_cons, Web.State.isUserBusy, ih]
    rfl

theorem nextDue_map (clock : Nat) : ∀ ps : List (Web.Parallel M), Web.State.nextDue clock (ps.map F.parallel) = Web.State.nextDue clock ps
  | [] => rfl
  | p :: ps => by
    have ih := nextDue_map clock ps
    simp only [List.map_cons, Web.State.nextDue, ih]
    rfl

section
variable {s : Web.State M} {o : Outside} (he : ∀ ch, ch ∈ Web.State.happening o.events ↔ ch ∈ Web.State.happening s.events) (hv : o.server = s.server)
include hv

theorem goingOn_page (older : List (Web.Parallel M)) (p : Web.Parallel M) :
    Web.State.goingOn (F.page s o) (older.map F.parallel) (F.parallel p) = Web.State.goingOn s older p := by
  have hs : (F.page s o).server = s.server := hv
  have hp : (F.page s o).parallel = s.parallel.map F.parallel := rfl
  have hw : (F.parallel p).waiting = p.waiting := rfl
  unfold Web.State.goingOn
  simp only [hs, hp, hw, waitsFor_map, isInUse_map]
  rfl

theorem arriving_page : ∀ (ps older : List (Web.Parallel M)),
    Web.State.arriving (F.page s o) (older.map F.parallel) (ps.map F.parallel) = Web.State.arriving s older ps
  | [], _ => rfl
  | p :: ps, older => by
    have ih := arriving_page ps (p :: older)
    have ht : (F.page s o).tasks = s.tasks.map F.task := rfl
    simp only [List.map_cons] at ih
    simp only [List.map_cons, Web.State.arriving, ih, ht, mayQueue_map, goingOn_page hv]
    rfl

include he

/-- The same may happen in the real page, when the scenario allows the same events there and has the same answers. -/
theorem offers_page (ch : Host.Choice) : ch ∈ (F.page s o).offers ↔ ch ∈ s.offers := by
  have h₁ : Web.State.arriving (F.page s o) [] (F.page s o).parallel = Web.State.arriving s [] s.parallel := arriving_page hv s.parallel []
  have h₂ : Web.State.nextDue (F.page s o).clock (F.page s o).parallel = Web.State.nextDue s.clock s.parallel := nextDue_map s.clock s.parallel
  have h₃ : Web.State.runnable (F.page s o).tasks Web.State.sources 0 = Web.State.runnable s.tasks Web.State.sources 0 := runnable_map s.tasks _ 0
  have h₄ : Web.State.isUserBusy (F.page s o).parallel = Web.State.isUserBusy s.parallel := isUserBusy_map s.parallel
  have h₅ : ch ∈ Web.State.happening (F.page s o).events ↔ ch ∈ Web.State.happening s.events := he ch
  unfold Web.State.offers Web.State.ticking
  rw [h₁, h₂, h₃, h₄]
  cases Web.State.isUserBusy s.parallel with
  | true => rfl
  | false => simp only [List.mem_append, h₅]

end

/-! ## The task queues -/

section
variable {O : Outside → Outside → Prop} {s t : Web.State M} {to : Host.Choice → Host.Choice → Prop} (hR : R σ τ) (hh : PageFilled F O s t) (k k' : Nat)
include hR hh

theorem isAnyTaskRunnable_alike : AnswersAlike to F R (PageFilled F O) (Web.isAnyTaskRunnable k σ s) (Web.isAnyTaskRunnable k' τ t) := by
  unfold Web.isAnyTaskRunnable
  rw [hh.tasks, List.isEmpty_map]
  exact .value (v := .bool _) hR hh

theorem theChosenTaskQueue_alike : AnswersAlike to F R (PageFilled F O) (Web.theChosenTaskQueue k σ s) (Web.theChosenTaskQueue k' τ t) := by
  unfold Web.theChosenTaskQueue
  rw [hh.turn]
  split
  · exact .value (v := .enum _) hR hh
  · exact .value (v := .enum _) hR hh
  · exact .stop

theorem takeTheFirstRunnableTask_alike (source : Name) :
    AnswersAlike to F R (PageFilled F O) (Web.takeTheFirstRunnableTask source k σ s) (Web.takeTheFirstRunnableTask source k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  unfold Web.takeTheFirstRunnableTask
  have ht : Web.takeTask source (F.page s o).tasks = _ := takeTask_map source s.tasks
  have hc : Web.isChosen source (F.page s o).turn = Web.isChosen source s.turn := rfl
  rw [ht, hc]
  cases Web.isChosen source s.turn with
  | false => exact .stop
  | true => cases Web.takeTask source s.tasks with
    | none => exact .stop
    | some p => exact .value hR { hh with tasks := rfl, turn := rfl, causes := rfl, current := rfl }

theorem isOfThePage_sound (h : Fills M F R) {task : Value M} (hp : Web.isOfThePage σ s task = true) : Web.isOfThePage τ t (F.val task) = true := by
  cases task with
  | record r =>
    simp only [Web.isOfThePage] at hp
    simp only [notSecret, Filling.val, Web.isOfThePage, h.said r _ hR, hh.documents]
    revert hp
    generalize M.field σ r n%"document" = d
    intro hp
    cases d with
    | null => rfl
    | obj d =>
      obtain ⟨r, hm, hr⟩ := List.any_eq_true.1 hp
      obtain rfl : d = r := Nat.eq_of_beq_eq_true hr
      exact List.any_eq_true.2 ⟨F.addr d, List.mem_map_of_mem hm, Nat.beq_refl _⟩
    | _ => cases hp
  | _ => cases hp

theorem appendToTaskQueue_alike (nb : F.both = false) (h : Fills M F R) (source : Name) (task : Value M) :
    AnswersAlike to F R (PageFilled F O) (Web.appendToTaskQueue source task k σ s) (Web.appendToTaskQueue source (F.val task) k' τ t) := by
  unfold Web.appendToTaskQueue
  cases Web.State.isSource source with
  | false => exact .stop
  | true => cases hp : Web.isOfThePage σ s task with
    | false => exact .stop
    | true =>
      rw [isOfThePage_sound hR hh h hp]
      obtain ⟨o, rfl, hh⟩ := hh.to_page
      obtain ⟨ledger, tasks, microtasks, parallel, clock, made, turn, returning, resume, page, documents, events, server, registered, assembly⟩ := s
      cases turn with
      | nothing => exact .value (v := .enum _) hR { hh with tasks := map_snoc F.task tasks ⟨⟨task, ledger.current⟩, source, made⟩, made := rfl }
      | steps expected =>
        simp only [Filling.page]
        cases Nat.beq source expected with
        | true => exact .value (v := .enum _) hR { hh with tasks := rfl, made := rfl, turn := rfl }
        | false => exact .stop
      | more expected last =>
        simp only [Filling.page]
        cases Nat.beq source expected with
        | true =>
          exact .value (v := .enum _) hR { hh with
            parallel := map_snoc F.parallel parallel { item := task, cause := ledger.current, id := made, since := 0, source, waiting := .task last }, made := rfl, turn := rfl }
        | false => exact .stop
      | task => exact .stop

theorem keepTheDocument_alike (document : Ref) :
    AnswersAlike to F R (PageFilled F O) (Web.keepTheDocument document k σ s) (Web.keepTheDocument (F.addr document) k' τ t) :=
  .value (v := .enum _) hR { hh with documents := by show t.documents ++ [F.addr document] = _; rw [hh.documents]; exact map_snoc F.addr s.documents document }

/-! ## Steps in parallel -/

theorem startSteps_alike {id id' : Web.State M → Nat} (source : Name) {waiting waiting' : Web.State M → Web.Waiting} (steps : Value M) (hi : id' t = id s)
    (hw : waiting' t = waiting s) :
    AnswersAlike to F R (PageFilled F O) (Web.startSteps id source waiting steps k σ s) (Web.startSteps id' source waiting' (F.val steps) k' τ t) := by
  unfold Web.startSteps
  rw [hi, hw]
  generalize id s = id, waiting s = waiting
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  obtain ⟨ledger, tasks, microtasks, parallel, clock, made, turn, returning, resume, page, documents, events, server, registered, assembly⟩ := s
  cases Web.State.isSource source with
  | false => exact .stop
  | true => cases turn with
    | nothing =>
      exact .value (v := .enum _) hR { hh with
        parallel := map_snoc F.parallel parallel
          { item := steps, cause := ledger.current, id, source, waiting, since := match waiting with | .user => 0 | _ => made }
        made := rfl }
    | _ => exact .stop

theorem startATimer_alike (key : Nat) (ordering : M.Str) (milliseconds : Nat) (steps : Value M) :
    AnswersAlike to F R (PageFilled F O) (Web.startATimer key ordering milliseconds steps k σ s) (Web.startATimer key ordering milliseconds (F.val steps) k' τ t) := by
  unfold Web.startATimer
  rw [hh.made, hh.parallel, isInUse_map]
  cases Web.timeoutSource (Web.packed ordering) with
  | none => exact .stop
  | some source => cases Nat.blt key s.made with
    | false => exact .stop
    | true => cases Web.State.isInUse key s.parallel with
      | true => exact .stop
      | false => exact startSteps_alike hR hh k k' source steps rfl (by rw [hh.clock])

theorem inParallel_alike (source : Name) (steps : Value M) :
    AnswersAlike to F R (PageFilled F O) (Web.inParallel source steps k σ s) (Web.inParallel source (F.val steps) k' τ t) :=
  startSteps_alike hR hh k k' source steps hh.made rfl

theorem theUserGoesOn_alike (steps : Value M) : AnswersAlike to F R (PageFilled F O) (Web.theUserGoesOn steps k σ s) (Web.theUserGoesOn (F.val steps) k' τ t) :=
  startSteps_alike hR hh k k' _ steps hh.made rfl

end

/-! ## What happens next -/

theorem newHeaders_makes (h : Fills M F R) : ∀ hs : List (ByteArray × ByteArray), MakesAlike R (List.map F.val) (Web.newHeaders hs) (Web.newHeaders hs)
  | [] => .pure []
  | (name, value) :: hs => by
    have same : Web.newHeaders (M := M) ((name, value) :: hs) =
        Web.Bindings.list [Web.bytes name, Web.bytes value] >>= fun pair => Web.newHeaders hs >>= fun pairs => Pure.pure (pair :: pairs) := rfl
    rw [same]
    exact (list_makes' h rfl).bind fun pair => (newHeaders_makes h hs).bind fun pairs => .pure (pair :: pairs)

/-- What the network answers has no unknowns in it. -/
theorem answer_makes (h : Fills M F R) (r : Host.ResponseSpec) : MakesAlike R F.val (Web.answer r) (Web.answer r) := by
  cases r with
  | networkError => exact .pure (Val.enum n%"network error")
  | response r =>
    have same : Web.answer (M := M) (.response r) = Web.newHeaders r.headers >>= fun pairs => Web.Bindings.list pairs >>= fun headers =>
        Web.Bindings.record [(n%"status", .math (.int (.ofNat r.status))), (n%"status message", Web.bytes r.statusText), (n%"headers", headers),
          (n%"body", Web.bytes r.body)] := rfl
    rw [same]
    exact (newHeaders_makes h r.headers).bind fun pairs => (list_makes h pairs).bind fun headers =>
      record_makes h [(_, .math _), (_, .text _), (_, headers), (_, .text _)]

theorem give_val (v : Value M) {f : Value M} (seen : F.hides f = false) : F.val (Web.give v f) = Web.give (F.val v) (F.val f) := by
  cases f with
  | closure alg captured => simp only [Web.give, Filling.val, F.vals_eq, List.map_append]; rfl
  | sym r =>
    show F.val (.sym r) = _
    obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
    rw [e]
    cases w <;> first
      | (cases hw; done)
      | rfl
  | real x =>
    show F.val (.real x) = _
    by_real seen
  | _ => rfl

theorem takeParallel_mem {id : Nat} {p : Web.Parallel M} : ∀ {ps rest : List (Web.Parallel M)}, Web.takeParallel id ps = some (p, rest) → p ∈ ps
  | [], _, h => by cases h
  | q :: ps, rest, h => by
    unfold Web.takeParallel at h
    split at h
    · cases h; exact .head _
    · split at h
      · next hq => cases h; exact .tail _ (takeParallel_mem hq)
      · cases h

theorem userEvent_val (ev : Host.UserEvent) : F.val (Web.userEvent ev) = (Web.userEvent ev : Value M) := by cases ev <;> rfl

section
variable {O : Outside → Outside → Prop} {s t : Web.State M} (h : Fills M F R) (hR : R σ τ) (hh : PageFilled F O s t)
  (hO : ∀ ev, O { outside s with events := Web.spend ev s.events } { outside t with events := Web.spend ev t.events })
include h hR hh hO

/-- A choice does to the real page what it does to the one with unknowns. What an answer of the network is given to must not be hidden. -/
theorem happen_alike (seen : ∀ p ∈ s.parallel, F.hides p.item = false) (ch : Host.Choice) : ∃ τ' t', Web.happen τ t ch = (F.val (Web.happen σ s ch).1, τ', t') ∧ R (Web.happen σ s ch).2.1 τ' ∧
    PageFilled F O (Web.happen σ s ch).2.2 t' := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  have take (id : Nat) : Web.takeParallel id (F.page s o).parallel = _ := takeParallel_map id s.parallel
  cases ch with
  | nextTask i =>
    simp only [Web.happen]
    cases Web.State.sources[i]? with
    | none => exact ⟨_, _, rfl, hR, hh⟩
    | some source => exact ⟨_, _, rfl, hR, { hh with turn := rfl }⟩
  | timerFires id =>
    simp only [Web.happen, take]
    cases Web.takeParallel id s.parallel with
    | none => exact ⟨_, _, rfl, hR, hh⟩
    | some p => exact ⟨_, _, rfl, hR, { hh with parallel := rfl, turn := rfl, causes := rfl, current := rfl }⟩
  | goesOn id =>
    simp only [Web.happen, take]
    cases Web.takeParallel id s.parallel with
    | none => exact ⟨_, _, rfl, hR, hh⟩
    | some p =>
      obtain ⟨⟨⟨item, cause⟩, id, since, source, waiting⟩, rest⟩ := p
      cases waiting with
      | task after => exact ⟨_, _, rfl, hR, { hh with parallel := rfl, turn := rfl, current := rfl, tasks := rfl, made := rfl }⟩
      | _ => exact ⟨_, _, rfl, hR, { hh with parallel := rfl, turn := rfl, current := rfl }⟩
  | response id r =>
    simp only [Web.happen, take]
    cases hp : Web.takeParallel id s.parallel with
    | none => exact ⟨_, _, rfl, hR, hh⟩
    | some p =>
      obtain ⟨h₁, h₂⟩ := (answer_makes h r).made hR
      refine ⟨(Web.answer r τ).2,
        { F.page s o with parallel := p.2.map F.parallel, turn := .steps p.1.source, ledger := (F.page s o).ledger.begin (.response id) [p.1.cause] }, ?_, h₂,
        { hh with parallel := rfl, turn := rfl, causes := rfl, current := rfl }⟩
      show (Web.give (Web.answer r τ).1 (F.val p.1.item), _, _) = (F.val (Web.give (Web.answer r σ).1 p.1.item), _, _)
      rw [give_val _ (seen p.1 (takeParallel_mem hp)), h₁]; rfl
  | userEvent ev =>
    refine ⟨τ, { F.page s o with turn := .steps n%"user interaction task source", events := Web.spend ev o.events, ledger := (F.page s o).ledger.begin (.userEvent ev) [] }, ?_, hR,
      { hh with outside := hO ev, turn := rfl, causes := rfl, current := rfl }⟩
    show (Web.userEvent ev, _, _) = (F.val (Web.userEvent ev), _, _)
    rw [userEvent_val]; rfl
  | now n => exact ⟨_, _, rfl, hR, { hh with clock := rfl }⟩
  | _ => exact ⟨_, _, rfl, hR, hh⟩

/-- `NextWork` when some values are not known. An answer of the network is given to what waits for it, so that must not be hidden. -/
def Knowledge.nextWork (K : Knowledge M.toSorts) : Host.Op M (Web.State M) := fun step σ s => match s.parallel.any fun p => K.isHidden p.item with
  | true => .stop (.unsupported n%"#unknown")
  | false => Web.nextWork step σ s

/-- `NextWork` asks for the same choices in the real page, and each of them does the same there, when the scenario allows the same events and has the same answers. It can allow
an event more often than the run with unknowns does: `hO` says what becomes of what is left. -/
theorem nextWork_alike (nb : F.both = false) (hF : F.Knows K) (he : ∀ ch, ch ∈ Web.State.happening t.events ↔ ch ∈ Web.State.happening s.events) (hv : t.server = s.server) (k k' : Nat) :
    AnswersAlike Eq F R (PageFilled F O) (K.nextWork k σ s) (Web.nextWork k' τ t) := by
  unfold Knowledge.nextWork
  split
  · exact .stop
  next seen =>
  have seen : ∀ p ∈ s.parallel, F.hides p.item = false := fun p hp => hF.hides (Bool.not_eq_true _ ▸ List.any_eq_false.1 seen p hp)
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  have ht : (F.page s o).turn = s.turn := rfl
  unfold Web.nextWork
  rw [ht]
  cases s.turn with
  | nothing =>
    refine .choose fun ch _ hx => ?_
    cases hx
    have hc : decide (ch ∈ (F.page s o).offers) = decide (ch ∈ s.offers) := decide_eq_decide.2 (offers_page he hv ch)
    unfold Host.choose
    simp only [hc]
    cases decide (ch ∈ s.offers) with
    | false => exact .inl ⟨rfl, rfl⟩
    | true =>
      obtain ⟨τ', t', e, hR', hh'⟩ := happen_alike h hR hh hO seen ch
      exact .inr ⟨_, _, _, _, _, rfl, congrArg some e, hR', hh'⟩
  | _ => exact .stop

end

/-! ## Time and chance -/

/-- A value that is a choice, when it has no unknowns and no addresses in it. -/
theorem drawn_alike {O : Outside → Outside → Prop} {s t : Web.State M} (hR : R σ τ) (hh : PageFilled F O s t) (k k' : Nat) (allowed : Host.Choice → Bool)
    {value : Host.Choice → Value M} (hv : ∀ ch, F.val (value ch) = value ch) :
    AnswersAlike Eq F R (PageFilled F O) (Host.drawn allowed value k σ s) (Host.drawn allowed value k' τ t) := by
  refine .choose fun ch _ hx => ?_
  cases hx
  unfold Host.choose
  cases allowed ch with
  | false => exact .inl ⟨rfl, rfl⟩
  | true => exact .inr ⟨value ch, σ, τ, s, t, rfl, by rw [hv], hR, hh⟩

/-! ## Garbage -/

/-- The values that the host of a page refers to are the same ones in the real page. -/
theorem values_page (s : Web.State M) (o : Outside) : (F.page s o).values = s.values.map F.val := by
  have h₁ : (s.tasks.map F.task).map (·.item) = (s.tasks.map (·.item)).map F.val := by rw [List.map_map, List.map_map]; rfl
  have h₂ : (s.microtasks.map F.work).map (·.item) = (s.microtasks.map (·.item)).map F.val := by rw [List.map_map, List.map_map]; rfl
  have h₃ : (s.parallel.map F.parallel).map (·.item) = (s.parallel.map (·.item)).map F.val := by rw [List.map_map, List.map_map]; rfl
  have h₄ : (s.documents.map F.addr).map Val.obj = (s.documents.map Val.obj : List (Value M)).map F.val := by rw [List.map_map, List.map_map]; rfl
  have h₅ : (F.assembly s.assembly).values = s.assembly.values.map F.val := by
    simp only [Web.Assembly.values, Filling.assembly, List.map_append, List.map_map]; rfl
  show (s.tasks.map F.task).map (·.item) ++ (s.microtasks.map F.work).map (·.item) ++ (s.parallel.map F.parallel).map (·.item) ++ (s.documents.map F.addr).map Val.obj ++
    (F.assembly s.assembly).values = (_ ++ _ ++ _ ++ _ ++ _ : List (Value M)).map F.val
  rw [h₁, h₂, h₃, h₄, h₅, List.map_append, List.map_append, List.map_append, List.map_append]

section
variable {O : Outside → Outside → Prop} {s t : Web.State M} {to : Host.Choice → Host.Choice → Prop} (hR : R σ τ) (hh : PageFilled F O s t) (k k' : Nat)
include hR hh

theorem registersForCleanup_alike : AnswersAlike to F R (PageFilled F O) (Web.registersForCleanup k σ s) (Web.registersForCleanup k' τ t) :=
  .value (v := .enum _) hR { hh with registered := rfl }

theorem collectGarbageBetweenTasks_alike : AnswersAlike to F R (PageFilled F O) (Web.collectGarbageBetweenTasks k σ s) (Web.collectGarbageBetweenTasks k' τ t) :=
  .call (args := [.bool true]) hR hh

theorem hostReferences_alike (h : Fills M F R) (isRequested : Value M) :
    AnswersAlike to F R (PageFilled F O) (Web.hostReferences isRequested k σ s) (Web.hostReferences (F.val isRequested) k' τ t) := by
  cases isRequested with
  | bool asked =>
    simp only [Filling.val, Web.hostReferences, hh.registered]
    cases asked && !s.registered with
    | true => exact .value (v := .enum _) hR hh
    | false =>
      obtain ⟨h₁, h₂⟩ := (list_makes h s.values).made hR
      have ht : t.values = s.values.map F.val := by rw [hh.eq]; exact values_page s _
      show AnswersAlike to F R (PageFilled F O) (.value (Web.Bindings.list s.values σ).1 (Web.Bindings.list s.values σ).2 s)
        (.value (Web.Bindings.list t.values τ).1 (Web.Bindings.list t.values τ).2 t)
      rw [ht, h₁]
      exact .value h₂ hh
  | _ => exact .stop

end

/-- `#garbageToTake` when some values are not known. A choice names what it takes by the addresses, and those differ between the two runs: so this one answers where there is
nothing to take, and nothing can be chosen then but nothing. -/
def garbageToTake (garbage : Value M) : Host.Op M (Web.State M) := fun step σ s => match (match garbage with | .list r => (M.elems σ r).isEmpty | _ => false) with
  | true => Host.garbageToTake garbage step σ s
  | false => .stop (.unsupported n%"#unknown")

theorem garbageToTake_alike (nb : F.both = false) {O : Outside → Outside → Prop} {s t : Web.State M} (h : Fills M F R) (hR : R σ τ) (hh : PageFilled F O s t) (k k' : Nat) (garbage : Value M) :
    AnswersAlike Eq F R (PageFilled F O) (garbageToTake garbage k σ s) (Host.garbageToTake (F.val garbage) k' τ t) := by
  unfold garbageToTake
  cases garbage with
  | list r =>
    dsimp only
    cases he : (M.elems σ r).isEmpty with
    | false => exact .stop
    | true =>
      have he := List.isEmpty_iff.1 he
      have h₁ : Host.addressesIn σ (.list r) = [] := by show Val.refsOfList (M.elems σ r) = []; rw [he]; rfl
      have h₂ : Host.addressesIn τ (.list (F.addr r)) = [] := by show Val.refsOfList (M.elems τ (F.addr r)) = []; rw [h.elems r hR, he]; rfl
      obtain ⟨h₃, h₄⟩ := (list_makes h []).made hR
      simp only [Filling.val, Host.garbageToTake, h₁, h₂]
      refine .choose fun ch _ hx => ?_
      cases hx
      cases ch with
      | collect objs => cases objs with
        | nil =>
          have nothing (vs : List (Value M)) : Host.collected vs (.collect []) = [] := by
            show vs.filter (fun v => v.refs.any fun r => false) = []
            rw [List.filter_eq_nil_iff]
            intro v _
            simp
          refine .inr ⟨(Web.Bindings.list [] σ).1, (Web.Bindings.list [] σ).2, (Web.Bindings.list [] τ).2, s, t, ?_, ?_, h₄, hh⟩
          · show some (Val.list _, M.setElems _ _ (Host.collected _ (.collect [])), s) = some _
            rw [nothing]; rfl
          · show some (Val.list _, M.setElems _ _ (Host.collected _ (.collect [])), t) = some _
            rw [nothing, ← h₃]; rfl
        | cons => exact .inl ⟨rfl, rfl⟩
      | _ => exact .inl ⟨rfl, rfl⟩
  | _ => exact .stop

end Facts
