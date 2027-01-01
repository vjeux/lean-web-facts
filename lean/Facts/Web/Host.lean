import Facts.Web.Log

/-!
# The host of a page, with unknowns

`Knowledge.page` is the host for a run with unknowns on a page of lean-web: each operation that has its theorem stands for itself, some after a check, and every other one is
refused. `page_goes` says that lean-web's page (`Web.environment`) does the same with any values in the place of the unknowns, so that a run with unknowns on it says what every
real run does (spec 020 FR8, spec 025 FR2).

What was logged and what the scenario allows is set apart: whoever follows a run says of it what he needs (`Outsides`), and how that goes on.
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## The outside, as the runs go on -/

/-- `O` says what the two sides have to do with each other outside, after so many steps of each run, and it goes on: with more steps, when an event happens, and when something
is logged. -/
structure Outsides (O : Nat → Nat → Outside → Outside → Prop) : Prop where
  lasts : ∀ {k k' o p} j, O k k' o p → O (k + 1) (k' + 1 + j) o p
  /-- the same events may happen in both -/
  happening : ∀ {k k' o p}, O k k' o p → ∀ ch, ch ∈ Web.State.happening p.events ↔ ch ∈ Web.State.happening o.events
  spend : ∀ {k k' o p} ev, O k k' o p → O k k' { o with events := Web.spend ev o.events } { p with events := Web.spend ev p.events }
  server : ∀ {k k' o p}, O k k' o p → p.server = o.server
  page : ∀ {k k' o p}, O k k' o p → p.page = o.page
  logged : ∀ {k k' o p} e c, O k k' o p → O (k + 1) (k' + 1) (o.logged (k + 1) e c) (p.logged (k' + 1) e c)
  reported : ∀ {k k' o p} kind name message c, O k k' o p → O (k + 1) (k' + 1) (o.reported (k + 1) kind name message c) (p.reported (k' + 1) kind name message c)

theorem Outsides.lasts_page {O : Nat → Nat → Outside → Outside → Prop} (hO : Outsides O) : Lasts fun k k' => PageFilled F (O k k') :=
  fun j hh => { hh with outside := hO.lasts j hh.outside }

/-- The simplest that can be said of the outside: the same was logged, whatever the numbers of the steps are, and the scenario has the same left. -/
structure SameOutside (o p : Outside) : Prop where
  effects : (p.effects.map fun e => (e.effect, e.cause)) = o.effects.map fun e => (e.effect, e.cause)
  errors : (p.errors.map fun e => (e.kind, e.name, e.message, e.cause)) = o.errors.map fun e => (e.kind, e.name, e.message, e.cause)
  events : p.events = o.events
  server : p.server = o.server
  page : p.page = o.page

theorem sameOutside : Outsides fun _ _ => SameOutside where
  lasts _ h := h
  happening h _ := by rw [h.events]
  spend _ h := { h with events := by rw [h.events] }
  server h := h.server
  page h := h.page
  logged _ _ h := { h with effects := congrArg (List.cons _) h.effects }
  reported _ _ _ _ h := { h with errors := congrArg (List.cons _) h.errors }

/-! ## The operations by name -/

/-- What runs in the place of the operations of a page (`Web.own`) when some values are not known. -/
def Knowledge.pageOps (K : Knowledge M.toSorts) (alg : AlgId) (args : List (Value M)) : Option (Host.Op M (Web.State M)) :=
  match args with
  | [] => Web.named alg [
      (n%"NextWork", K.nextWork), (n%"IsAnyTaskRunnable", Web.isAnyTaskRunnable), (n%"TheChosenTaskQueue", Web.theChosenTaskQueue),
      (n%"HasAMicrotask", Web.hasAMicrotask), (n%"DequeueAMicrotask", Web.dequeueAMicrotask), (n%"LeaveTheCause", Web.leaveTheCause),
      (n%"UnsafeSharedCurrentTime", Web.unsafeSharedCurrentTime), (n%"ThePageToOpen", Web.thePageToOpen),
      (n%"#registersForCleanup", Web.registersForCleanup), (n%"#currentTime", Host.currentTime), (n%"#currentTimeInNanoseconds", Host.currentTimeInNanoseconds),
      (n%"#random", Host.random), (n%"CollectGarbageBetweenTasks", Web.collectGarbageBetweenTasks), (n%"WaitAWhile", Web.waited n%"WaitAWhile")]
  | [a] => Web.named alg [
      (n%"#hostReferences", Web.hostReferences a), (n%"#garbageToTake", garbageToTake a), (n%"EnqueueAMicrotask", Web.enqueueAMicrotask a),
      (n%"KeepTheCause", K.keepTheCause a), (n%"EnterTheCause", Web.enterTheCause a),
      (n%"EnterTheCauses", match a with | .list r => Web.enterTheCauses r | _ => Web.wrong n%"EnterTheCauses" n%"not a List"),
      (n%"TheUserGoesOn", Web.theUserGoesOn a), (n%"BytesOf", Web.listOfBytes a), (n%"ByteSequenceOf", Web.byteSequenceOf a),
      (n%"KeepTheDocument", match a with | .obj o => Web.keepTheDocument o | _ => Web.wrong n%"KeepTheDocument" n%"not an object"),
      (n%"TakeTheFirstRunnableTask", match a with
        | .enum source => Web.takeTheFirstRunnableTask source
        | _ => Web.wrong n%"TakeTheFirstRunnableTask" n%"not a task queue"),
      (n%"PublicSuffixByTheList", match a with | .str host => Web.publicSuffixByTheList host | _ => Web.wrong n%"PublicSuffixByTheList" n%"not a String"),
      (n%"RegistrableDomainByTheList", match a with | .str host => Web.registrableDomainByTheList host | _ => Web.wrong n%"RegistrableDomainByTheList" n%"not a String")]
  | [.enum source, a] => Web.named alg [(n%"AppendToTaskQueue", Web.appendToTaskQueue source a), (n%"InParallel", Web.inParallel source a)]
  | [.str destination, .str initiator, method, .str url] => Web.named alg [(n%"LogARequest", Web.logARequest destination initiator method url)]
  | [.enum kind, thrown, .str string] => Web.named alg [(n%"LogAnError", K.logAnError kind thrown string)]
  | [.obj _, .math _] => Web.named alg [(n%"WaitUntilItHasBeenActiveFor", Web.waited n%"WaitUntilItHasBeenActiveFor")]
  | [.obj _, .str _, .math _] => Web.named alg [(n%"WaitForTheEarlierOnes", Web.waited n%"WaitForTheEarlierOnes")]
  | [.text method, .str url, steps] => Web.named alg [(n%"WaitForAnAnswer", Web.waitForAnAnswer (.text method) url steps)]
  | [.str ordering, .math (.int (.ofNat n)), steps] => Web.named alg [(n%"StartATimer", Web.startATimer ordering n steps)]
  | [.str domain, .bool checkHyphens, .bool checkBidi, .bool checkJoiners, .bool useStd3AsciiRules, .bool transitionalProcessing, .bool verifyDnsLength,
      .bool ignoreInvalidPunycode] =>
    Web.named alg [(n%"UnicodeToASCII",
      Web.unicodeToASCII domain { checkHyphens, checkBidi, checkJoiners, useStd3AsciiRules, transitionalProcessing, verifyDnsLength, ignoreInvalidPunycode })]
  | [.str domain, .bool checkHyphens, .bool checkBidi, .bool checkJoiners, .bool useStd3AsciiRules, .bool transitionalProcessing, .bool ignoreInvalidPunycode] =>
    Web.named alg [(n%"UnicodeToUnicode",
      Web.unicodeToUnicode domain { checkHyphens, checkBidi, checkJoiners, useStd3AsciiRules, transitionalProcessing, ignoreInvalidPunycode })]
  | _ => none

theorem named_mem {alg : AlgId} : ∀ {fs : List (Name × Host.Op M (Web.State M))} {f : Host.Op M (Web.State M)}, Web.named alg fs = some f → (alg, f) ∈ fs
  | [], _, h => by cases h
  | (n, g) :: fs, f, h => by
    unfold Web.named at h
    split at h
    · next hn => cases h; rw [Nat.eq_of_beq_eq_true hn]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (named_mem h)

/-! Where the last argument can be anything, the operation is found by cases on it. -/

theorem op_waitForAnAnswer (more : Web.StoreOps M) (assembly : Web.AssemblyOps M) (method url : M.Str) (steps : Value M) :
    (Web.environment M more assembly).toOps.op n%"WaitForAnAnswer" [.text method, .str url, steps] = Web.waitForAnAnswer (.text method) url steps := by cases steps <;> rfl

theorem op_startATimer (more : Web.StoreOps M) (assembly : Web.AssemblyOps M) (ordering : M.Str) (n : Nat) (steps : Value M) :
    (Web.environment M more assembly).toOps.op n%"StartATimer" [.str ordering, .math (.int (.ofNat n)), steps] = Web.startATimer ordering n steps := by cases steps <;> rfl

/-- spec 020 FR8: what runs in the place of an operation of a page does what lean-web's page does with any values in the place of the unknowns. -/
theorem pageOps_go (nb : F.both = false) (h : Fills M F R) (hF : F.Knows K) {O : Nat → Nat → Outside → Outside → Prop} (hO : Outsides O) {alg : AlgId} {args : List (Value M)}
    {f : Host.Op M (Web.State M)} (hf : K.pageOps alg args = some f) (more : Web.StoreOps M) (assembly : Web.AssemblyOps M) {s t : Web.State M} {k k' : Nat} (hR : R σ τ)
    (hh : PageFilled F (O k k') s t) : AnswersAlike Eq F R (PageFilled F (O (k + 1) (k' + 1))) (f (k + 1) σ s)
      ((Web.environment M more assembly).toOps.op alg (args.map F.val) (k' + 1) τ t) := by
  have next : PageFilled F (O (k + 1) (k' + 1)) s t := hO.lasts_page 0 hh
  unfold Knowledge.pageOps at hf
  split at hf
  · have hm := named_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact nextWork_alike h hR next (nb := nb) (hF := hF) (fun ev => hO.lasts 0 (hO.spend ev hh.outside)) (hO.happening hh.outside) (hO.server hh.outside) (k + 1) (k' + 1)
    · exact isAnyTaskRunnable_alike hR next (k + 1) (k' + 1)
    · exact theChosenTaskQueue_alike hR next (k + 1) (k' + 1)
    · exact hasAMicrotask_alike hR next (k + 1) (k' + 1)
    · exact dequeueAMicrotask_alike hR next (k + 1) (k' + 1)
    · exact leaveTheCause_alike hR next (k + 1) (k' + 1)
    · exact unsafeSharedCurrentTime_alike hR next (k + 1) (k' + 1)
    · exact thePageToOpen_alike hR next (k + 1) (k' + 1) h (hO.page hh.outside)
    · exact registersForCleanup_alike hR next (k + 1) (k' + 1)
    · exact drawn_alike hR next (k + 1) (k' + 1) _ fun _ => rfl
    · exact drawn_alike hR next (k + 1) (k' + 1) _ fun _ => rfl
    · exact drawn_alike hR next (k + 1) (k' + 1) _ fun _ => rfl
    · exact collectGarbageBetweenTasks_alike hR next (k + 1) (k' + 1)
    · exact waited_alike hR next (k + 1) (k' + 1) _
  · next a =>
    have hm := named_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact hostReferences_alike hR next (k + 1) (k' + 1) h a
    · exact garbageToTake_alike nb h hR next (k + 1) (k' + 1) a
    · exact enqueueAMicrotask_alike hR next (k + 1) (k' + 1) a
    · exact keepTheCause_alike hR next (k + 1) (k' + 1) nb h hF a
    · exact enterTheCause_alike h hR next (k + 1) (k' + 1) nb a
    · cases a with
      | list r => exact enterTheCauses_alike h hR next (k + 1) (k' + 1) nb r
      | _ => exact .stop
    · exact theUserGoesOn_alike hR next (k + 1) (k' + 1) a
    · exact listOfBytes_alike hR next (k + 1) (k' + 1) nb h a
    · exact byteSequenceOf_alike hR next (k + 1) (k' + 1) nb h a
    · cases a with
      | obj o => exact keepTheDocument_alike hR next (k + 1) (k' + 1) o
      | _ => exact .stop
    · cases a with
      | enum source => exact takeTheFirstRunnableTask_alike hR next (k + 1) (k' + 1) source
      | _ => exact .stop
    · cases a with
      | str host => exact same_alike hR next rfl
      | _ => exact .stop
    · cases a with
      | str host => exact registrableDomainByTheList_alike hR next (k + 1) (k' + 1) host
      | _ => exact .stop
  · next source a =>
    have hm := named_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact appendToTaskQueue_alike hR next (k + 1) (k' + 1) nb h source a
    · exact inParallel_alike hR next (k + 1) (k' + 1) source a
  · next destination initiator method url =>
    have hm := named_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact logARequest_alike hR hh (k + 1) (k' + 1) nb (fun e c => hO.logged e c hh.outside) destination initiator method url
  · next kind thrown string =>
    have hm := named_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact logAnError_alike hR hh (k + 1) (k' + 1) nb h hF (fun kind name message c => hO.reported kind name message c hh.outside) kind thrown string
  · have hm := named_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact waited_alike hR next (k + 1) (k' + 1) _
  · have hm := named_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact waited_alike hR next (k + 1) (k' + 1) _
  · next method url steps =>
    have hm := named_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    show AnswersAlike Eq F R _ _ ((Web.environment M more assembly).toOps.op n%"WaitForAnAnswer" [.text method, .str url, F.val steps] (k' + 1) τ t)
    rw [op_waitForAnAnswer]
    exact waitForAnAnswer_alike hR next (k + 1) (k' + 1) nb (.text method) url steps
  · next ordering n steps =>
    have hm := named_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    show AnswersAlike Eq F R _ _ ((Web.environment M more assembly).toOps.op n%"StartATimer" [.str ordering, .math (.int (.ofNat n)), F.val steps] (k' + 1) τ t)
    rw [op_startATimer]
    exact startATimer_alike hR next (k + 1) (k' + 1) ordering n steps
  · have hm := named_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact domain_alike hR next _
  · have hm := named_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact domain_alike hR next _
  · cases hf

/-! ## The operations on the store -/

/-- The names of the operations of `Web.Bindings.bindings`. -/
def bindingNames : List Name := [n%"DeclareTheInterfaces", n%"TheIDLDeclarations", n%"TheInterface", n%"TheIDLType", n%"TheAlgorithmsOfAllTexts", n%"WasCreatedBefore",
  n%"PerformTheMethodSteps", n%"OwnStringKeysInOrder", n%"NamesOfWhatAnObjectHas", n%"PerformTheStepsGiven", n%"StartRecordingTaskTime"]

/-- Neither a hook of the standard nor an operation of a page has the name of one of these. -/
theorem bindings_alone {S : Web.Bindings.Source} {agent : Ref} {alg : AlgId} {args : List (Value M)} {g : Web.StoreOp M} (hg : Web.Bindings.bindings S agent alg args = some g) :
    alg ∈ bindingNames ∧ Web.hooks.run alg args = none ∧ Web.own alg args = none := by
  unfold Web.Bindings.bindings at hg
  split at hg
  · have hm := called_mem hg
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨by decide, rfl, rfl⟩
  · have hm := called_mem hg
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨by decide, rfl, rfl⟩
  · have hm := called_mem hg
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, -⟩ := hm
    exact ⟨by decide, rfl, rfl⟩
  · next operation this values =>
    have hm := called_mem hg
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, -⟩ := hm
    refine ⟨by decide, rfl, ?_⟩
    cases this with
    | math x => cases x with
      | int n => cases n <;> rfl
      | _ => rfl
    | _ => rfl
  · have hm := called_mem hg
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨by decide, rfl, rfl⟩
  · have hm := called_mem hg
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, -⟩ := hm
    exact ⟨by decide, rfl, rfl⟩
  · have hm := called_mem hg
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, -⟩ := hm
    exact ⟨by decide, rfl, rfl⟩
  · cases hg

/-- What a page answers to something that only its operations on the store have. -/
theorem op_onStore {more : Web.StoreOps M} {assembly : Web.AssemblyOps M} {alg : AlgId} {args : List (Value M)} {g : Web.StoreOp M} (hg : more alg args = some g)
    (hh : Web.hooks.run alg args = none) (ho : Web.own alg args = none) (ha : assembly alg args = none) : (Web.environment M more assembly).toOps.op alg args = Web.onStore g := by
  simp only [Host.Environment.toOps, Host.Environment.op, Web.environment, hh, ho, ha, hg, Option.map_some]

theorem onStore_alike {to : Host.Choice → Host.Choice → Prop} {HR : Web.State M → Web.State M → Prop} {f g : Web.StoreOp M} (hf : StoreAlike F R (f σ) (g τ)) {s t : Web.State M}
    (hh : HR s t) (k k' : Nat) : AnswersAlike to F R HR (Web.onStore f k σ s) (Web.onStore g k' τ t) := by
  unfold Web.onStore
  revert hf
  generalize f σ = x, g τ = y
  intro hf
  cases hf with
  | value hR => exact .value hR hh
  | call hR => exact .call hR hh
  | choose => exact .stop
  | stop hy => exact .stop fun both => by rw [hy both]

/-- WebAssembly has none of these names. -/
theorem assembly_alone (args : List (Value M)) : ∀ alg ∈ bindingNames, Web.Assembly.own alg args = none := by
  simp only [bindingNames, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The host -/

variable (M) in
/-- The host of a page for a run with unknowns, with these operations on the store. What has no theorem is refused. -/
@[reducible] def Knowledge.page (K : Knowledge M.toSorts) (more : Web.StoreOps M) : HostOps M where
  State := Web.State M
  Choice := Host.Choice
  op alg args step σ s := match K.pageOps alg args with
    | some f => f step σ s
    | none => match more alg args with
      | some f => Web.onStore f step σ s
      | none => .stop (.unsupported n%"#unknown")

/-- spec 025 FR2: a page of lean-web does what the host with unknowns does, with any values in their place, when what the texts declare is the same. `more` can have other
operations on the store, and so can WebAssembly. Nobody can ask that the page stops where this host refuses something. -/
theorem page_goes (nb : F.both = false) (h : Fills M F R) (hF : F.Knows K) {O : Nat → Nat → Outside → Outside → Prop} (hO : Outsides O) (S : Web.Bindings.Source) (agent : Ref)
    {more : Web.StoreOps M} {assembly : Web.AssemblyOps M} (hm : ∀ {alg args g}, Web.Bindings.bindings S (F.addr agent) alg args = some g → more alg args = some g)
    (ha : ∀ args, ∀ alg ∈ bindingNames, assembly alg args = none) :
    HostGoes (K.page M (K.bindings S agent)) (Web.environment M more assembly).toOps (fun _ _ => Eq) F R fun k k' => PageFilled F (O k k') := by
  intro alg args σ τ s t k k' hR hh
  show AnswersAlike Eq F R _ (match K.pageOps alg args with
    | some f => f (k + 1) σ s
    | none => match K.bindings S agent alg args with
      | some f => Web.onStore f (k + 1) σ s
      | none => .stop (.unsupported n%"#unknown")) _
  split
  · next f hf => exact pageOps_go nb h hF hO hf more assembly hR hh
  · split
    · next f hf =>
      obtain ⟨g, hg, hfg⟩ := bindings_go nb h hF S agent hf
      obtain ⟨hn, hh', ho⟩ := bindings_alone hg
      rw [op_onStore (hm hg) hh' ho (ha _ alg hn)]
      exact onStore_alike (hfg hR) (hO.lasts_page 0 hh) (k + 1) (k' + 1)
    · exact .stop

/-! ## The page's agent

The declarations are in the Record of the agent, so the host of a real page is made for the address where that one is. -/

theorem AnswersAlike.imp {State State' Choice Choice' : Type} {to : Choice' → Choice → Prop} {HR HR' : State → State' → Prop} {x : HostAnswer M State Choice}
    {y : HostAnswer M State' Choice'} (h : AnswersAlike to F R HR x y) (hi : ∀ {s t}, HR s t → HR' s t) : AnswersAlike to F R HR' x y := by
  cases h with
  | value hR hh => exact .value hR (hi hh)
  | call hR hh => exact .call hR (hi hh)
  | stop hy => exact .stop hy
  | choose h =>
    exact .choose fun ch x hx => (h ch x hx).imp id fun ⟨v, σ, τ, s, t, h₁, h₂, hR, hh⟩ => ⟨v, σ, τ, s, t, h₁, h₂, hR, hi hh⟩

/-- What the state of the host with unknowns and that of the real page have to do with each other, for a run as it goes on: the page's agent is where the filling says, and its
state is the other one filled in. What `O` says of the outside can depend on what the unknowns are. -/
structure PageUnder (agent agent' : Ref) (O : (Ref → Option (LanguageValue M.toSorts)) → Nat → Nat → Outside → Outside → Prop) (F : Filling M.toSorts) (k k' : Nat)
    (s t : Web.State M) : Prop where
  agent : F.addr agent = agent'
  page : PageFilled F (O F.unknown k k') s t

/-- Whether the addresses that the host has are below `n`. -/
def Knowledge.insidePage (K : Knowledge M.toSorts) (agent : Ref) (n : Nat) (s : Web.State M) : Bool := Nat.blt agent n && K.withinPage n s

namespace PageUnder

variable {agent agent' : Ref} {O : (Ref → Option (LanguageValue M.toSorts)) → Nat → Nat → Outside → Outside → Prop} (hO : ∀ u, Outsides (O u))

include hO in
theorem lasts : Lasts (PageUnder (M := M) agent agent' O F) := fun j hh => ⟨hh.agent, (hO _).lasts_page j hh.page⟩

theorem agree {n k k' : Nat} {s t : Web.State M} {G : Filling M.toSorts} (hh : PageUnder agent agent' O F k k' s t) (hG : G.unknown = F.unknown) (hA : Agree K n F G)
    (hi : K.insidePage agent n s = true) : PageUnder agent agent' O G k k' s t := by
  simp only [Knowledge.insidePage, Bool.and_eq_true, Nat.blt_eq] at hi
  exact ⟨(hA.addr agent hi.1).symm.trans hh.agent, by rw [hG]; exact hh.page.agree hA hi.2⟩

include hO in
/-- spec 025 FR2: `page_goes` for a page whose host is made for its own agent. -/
theorem goes (nb : F.both = false) (h : Fills M F R) (hF : F.Knows K) (S : Web.Bindings.Source) {more : Web.StoreOps M} {assembly : Web.AssemblyOps M}
    (hm : ∀ {alg args g}, Web.Bindings.bindings S agent' alg args = some g → more alg args = some g) (ha : ∀ args, ∀ alg ∈ bindingNames, assembly alg args = none) :
    HostGoes (K.page M (K.bindings S agent)) (Web.environment M more assembly).toOps (fun _ _ => Eq) F R (PageUnder agent agent' O F) := by
  intro alg args σ τ s t k k' hR hh
  obtain ⟨rfl, hh⟩ := hh
  exact (page_goes nb h hF (hO F.unknown) S agent hm ha k k' hR hh).imp fun hh => ⟨rfl, hh⟩

end PageUnder

/-! ## A page inside of another host -/

/-- The answer of a host that is a part of another one, when `f` puts its state where it is in that one's. A shell has operations of its own beside those of a page. -/
def answerInside {State State' Choice : Type} (f : State → State') : HostAnswer M State Choice → HostAnswer M State' Choice
  | .value v σ s => .value v σ (f s)
  | .call alg args σ s => .call alg args σ (f s)
  | .choose answer => .choose fun ch => (answer ch).map fun (v, σ, s) => (v, σ, f s)
  | .stop why => .stop why

theorem AnswersAlike.inside {State State' Whole Whole' Choice Choice' : Type} {to : Choice' → Choice → Prop} {HR : State → State' → Prop} {HR' : Whole → Whole' → Prop}
    {x : HostAnswer M State Choice} {y : HostAnswer M State' Choice'} (h : AnswersAlike to F R HR x y) {f : State → Whole} {g : State' → Whole'}
    (hf : ∀ {s t}, HR s t → HR' (f s) (g t)) : AnswersAlike to F R HR' (answerInside f x) (answerInside g y) := by
  cases h with
  | value hR hh => exact .value hR (hf hh)
  | call hR hh => exact .call hR (hf hh)
  | stop hy => exact .stop fun both => by rw [hy both]; rfl
  | choose h =>
    refine .choose fun ch x hx => ?_
    rcases h ch x hx with ⟨h₁, h₂⟩ | ⟨v, σ, τ, s, t, h₁, h₂, hR, hh⟩
    · exact .inl ⟨by rw [h₁]; rfl, by rw [h₂]; rfl⟩
    · exact .inr ⟨v, σ, τ, f s, g t, by rw [h₁]; rfl, by rw [h₂]; rfl, hR, hf hh⟩

end Facts
