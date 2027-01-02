import Facts.Web.Interfaces
import Facts.Within
import Web.Ops

/-!
# The state of a page, and its operations, with unknowns

The host of a page keeps the tasks and microtasks that wait, the steps that run in parallel, the clock, and the cause of each (`Web.State`). In the closures and Records that
wait can be unknowns, and addresses of cells that are elsewhere in the real page. `PageFilled` says that one state is another one with all that filled in. lean-web's own
operations keep it so: none of them looks into what waits, so each stands for itself in a run with unknowns (spec 020 FR8).

What a page has to do with the world is set apart (`Outside`): what it logged, whose entries have the number of the step they come from, and what the scenario still allows.
Most operations leave that as it is, and then whatever a proof says of it stays true.
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F G : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## The state -/

/-- What a page has to do with the world: what was logged, the events and answers that the scenario still has, and the page that is opened. -/
structure Outside where
  effects : List Host.EffectEntry
  errors : List Host.ErrorReport
  events : List (Host.UserEvent × Nat)
  server : List Web.Route
  page : Web.PageSource

def outside (s : Web.State M) : Outside := ⟨s.ledger.effects, s.ledger.errors, s.events, s.server, s.page⟩

namespace Filling

variable (F : Filling M.toSorts)

/-- Work that waits, with its unknowns filled in. -/
def work (w : Web.Work M) : Web.Work M := { w with item := F.val w.item }

def task (t : Web.Task M) : Web.Task M := { t with item := F.val t.item }

def parallel (p : Web.Parallel M) : Web.Parallel M := { p with item := F.val p.item }

/-- The port in whose queue a task is, where that one really is. -/
def mailbox (b : Web.Mailbox) : Web.Mailbox := { b with port := F.addr b.port }

/-- A task of a port. -/
def letter (l : Web.Letter M) : Web.Letter M := { l with item := F.val l.item, box := F.mailbox l.box }

/-- What an agent has of WebAssembly: the closures that it calls, and where the Data Blocks are. -/
def assembly (a : Web.Assembly M) : Web.Assembly M :=
  { a with hosts := ⟨a.hosts.toList.map F.val⟩, blocks := a.blocks.map fun p => (p.1, F.addr p.2), lengths := a.lengths.map fun p => (p.1, F.addr p.2) }

end Filling

/-- The state `t` of a page is `s` with its unknowns filled in, and with its addresses where the cells really are. `O` says what there is outside. -/
structure PageFilled (F : Filling M.toSorts) (O : Outside → Outside → Prop) (s t : Web.State M) : Prop where
  outside : O (outside s) (outside t)
  causes : t.ledger.causes = s.ledger.causes
  current : t.ledger.current = s.ledger.current
  tasks : t.tasks = s.tasks.map F.task
  mail : t.mail = s.mail.map F.letter
  microtasks : t.microtasks = s.microtasks.map F.work
  parallel : t.parallel = s.parallel.map F.parallel
  clock : t.clock = s.clock
  made : t.made = s.made
  turn : t.turn = s.turn
  returning : t.returning = s.returning
  resume : t.resume = s.resume
  documents : t.documents = s.documents.map F.addr
  registered : t.registered = s.registered
  assembly : t.assembly = F.assembly s.assembly

/-- A state of a page with its unknowns filled in, where `o` is outside. -/
def Filling.page (F : Filling M.toSorts) (s : Web.State M) (o : Outside) : Web.State M where
  ledger := { causes := s.ledger.causes, current := s.ledger.current, effects := o.effects, errors := o.errors }
  tasks := s.tasks.map F.task
  mail := s.mail.map F.letter
  microtasks := s.microtasks.map F.work
  parallel := s.parallel.map F.parallel
  clock := s.clock
  made := s.made
  turn := s.turn
  returning := s.returning
  resume := s.resume
  page := o.page
  documents := s.documents.map F.addr
  events := o.events
  server := o.server
  registered := s.registered
  assembly := F.assembly s.assembly

theorem PageFilled.eq {O : Outside → Outside → Prop} {s t : Web.State M} (hh : PageFilled F O s t) : t = F.page s (Facts.outside t) := by
  obtain ⟨⟨causes, current, effects, errors⟩, tasks, mail, microtasks, parallel, clock, made, turn, returning, resume, page, documents, events, server, registered, assembly⟩ := t
  obtain ⟨-, h₁, h₂, h₃, h₀, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ := hh
  simp only at h₁ h₂ h₃ h₀ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  subst h₁ h₂ h₃ h₀ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  rfl

/-- What two states of a page have to do with each other is said for that one, too. -/
theorem PageFilled.to_page {O : Outside → Outside → Prop} {s t : Web.State M} (hh : PageFilled F O s t) : ∃ o, t = F.page s o ∧ PageFilled F O s (F.page s o) :=
  ⟨_, hh.eq, hh.eq ▸ hh⟩

/-! ### Other fillings -/

/-- Whether each address in what an agent has of WebAssembly is below `n`. -/
def Knowledge.withinAssembly (K : Knowledge M.toSorts) (n : Nat) (a : Web.Assembly M) : Bool :=
  K.withins n a.hosts.toList && a.blocks.all (fun p => Nat.blt p.2 n) && a.lengths.all (fun p => Nat.blt p.2 n)

/-- Whether each address in the state of a page is below `n`, but for the unknowns. -/
def Knowledge.withinPage (K : Knowledge M.toSorts) (n : Nat) (s : Web.State M) : Bool :=
  s.tasks.all (fun t => K.within n t.item) && s.microtasks.all (fun t => K.within n t.item) && s.parallel.all (fun p => K.within n p.item) &&
    s.documents.all (fun r => Nat.blt r n) && K.withinAssembly n s.assembly && s.mail.all fun l => K.within n l.item && Nat.blt l.box.port n

theorem addrs_agree {n : Nat} {α : Type} (hA : Agree K n F G) {ps : List (α × Ref)} (hp : ps.all (fun p => Nat.blt p.2 n) = true) :
    (ps.map fun p => (p.1, F.addr p.2)) = ps.map fun p => (p.1, G.addr p.2) :=
  List.map_congr_left fun p hm => by rw [hA.addr p.2 (by simpa only [Nat.blt_eq] using List.all_eq_true.1 hp p hm)]

/-- Another filling that says the same of the addresses and the unknowns in the state of a page does as well. -/
theorem PageFilled.agree {O : Outside → Outside → Prop} {s t : Web.State M} {n : Nat} (hh : PageFilled F O s t) (hA : Agree K n F G) (hw : K.withinPage n s = true) :
    PageFilled G O s t := by
  simp only [Knowledge.withinPage, Knowledge.withinAssembly, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, ⟨h₅, h₆⟩, h₇⟩, h₈⟩ := hw
  refine { hh with tasks := ?_, mail := ?_, microtasks := ?_, parallel := ?_, documents := ?_, assembly := ?_ }
  · rw [hh.tasks]
    exact List.map_congr_left fun t hm => by simp only [Filling.task, hA.val (List.all_eq_true.1 h₁ t hm)]
  · rw [hh.mail]
    refine List.map_congr_left fun l hm => ?_
    obtain ⟨hv, hp⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h₈ l hm)
    simp only [Filling.letter, Filling.mailbox, hA.val hv, hA.addr l.box.port (by simpa only [Nat.blt_eq] using hp)]
  · rw [hh.microtasks]
    exact List.map_congr_left fun t hm => by simp only [Filling.work, hA.val (List.all_eq_true.1 h₂ t hm)]
  · rw [hh.parallel]
    exact List.map_congr_left fun p hm => by simp only [Filling.parallel, hA.val (List.all_eq_true.1 h₃ p hm)]
  · rw [hh.documents]
    exact List.map_congr_left fun r hm => hA.addr r (by simpa only [Nat.blt_eq] using List.all_eq_true.1 h₄ r hm)
  · rw [hh.assembly]
    simp only [Filling.assembly, hA.map h₅, addrs_agree hA h₆, addrs_agree hA h₇]

/-! ### One filling after another -/

theorem assembly_comp (a : Web.Assembly M) : G.assembly (F.assembly a) = (G.comp F).assembly a := by
  have refs {α : Type} (ps : List (α × Ref)) : ((ps.map fun p => (p.1, F.addr p.2)).map fun p => (p.1, G.addr p.2)) = ps.map fun p => (p.1, (G.comp F).addr p.2) := List.map_map ..
  simp only [Filling.assembly, refs, Filling.comp_map]

/-- When `t` is `s` filled in, and `u` is `t` filled in, `u` is `s` with both, one after the other. What is outside is for the one who follows the runs to say. -/
theorem PageFilled.comp {O O' O'' : Outside → Outside → Prop} {s t u : Web.State M} (h : PageFilled F O s t) (h' : PageFilled G O' t u)
    (ho : O'' (Facts.outside s) (Facts.outside u)) : PageFilled (G.comp F) O'' s u where
  outside := ho
  causes := h'.causes.trans h.causes
  current := h'.current.trans h.current
  tasks := by rw [h'.tasks, h.tasks, List.map_map]; exact List.map_congr_left fun t _ => by simp only [Function.comp, Filling.task, Filling.comp_val]
  mail := by rw [h'.mail, h.mail, List.map_map]; exact List.map_congr_left fun l _ => by simp only [Function.comp, Filling.letter, Filling.mailbox, Filling.comp_val]; rfl
  microtasks := by rw [h'.microtasks, h.microtasks, List.map_map]; exact List.map_congr_left fun t _ => by simp only [Function.comp, Filling.work, Filling.comp_val]
  parallel := by rw [h'.parallel, h.parallel, List.map_map]; exact List.map_congr_left fun t _ => by simp only [Function.comp, Filling.parallel, Filling.comp_val]
  clock := h'.clock.trans h.clock
  made := h'.made.trans h.made
  turn := h'.turn.trans h.turn
  returning := h'.returning.trans h.returning
  resume := h'.resume.trans h.resume
  documents := by rw [h'.documents, h.documents, List.map_map]; rfl
  registered := h'.registered.trans h.registered
  assembly := by rw [h'.assembly, h.assembly, assembly_comp]

/-! ## Microtasks -/

theorem map_snoc {α β : Type} (f : α → β) (l : List α) (a : α) : l.map f ++ [f a] = (l ++ [a]).map f := by rw [List.map_append]; rfl

section
variable {O : Outside → Outside → Prop} {s t : Web.State M} {to : Host.Choice → Host.Choice → Prop} (hR : R σ τ) (hh : PageFilled F O s t) (k k' : Nat)
include hR hh

theorem enqueueAMicrotask_alike (task : Value M) :
    AnswersAlike to F R (PageFilled F O) (Web.enqueueAMicrotask task k σ s) (Web.enqueueAMicrotask (F.val task) k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  obtain ⟨ledger, tasks, mail, microtasks, parallel, clock, made, turn, returning, resume, page, documents, events, server, registered, assembly⟩ := s
  cases turn with
  | nothing => exact .value (v := .enum _) hR { hh with microtasks := map_snoc F.work microtasks ⟨task, ledger.current⟩ }
  | _ => exact .stop

theorem hasAMicrotask_alike : AnswersAlike to F R (PageFilled F O) (Web.hasAMicrotask k σ s) (Web.hasAMicrotask k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  obtain ⟨ledger, tasks, mail, microtasks, parallel, clock, made, turn, returning, resume, page, documents, events, server, registered, assembly⟩ := s
  cases microtasks with
  | cons w ws => exact .value (v := .bool true) hR hh
  | nil => cases resume with
    | none => exact .value (v := .bool false) hR hh
    | some c => exact .value (v := .bool false) hR { hh with current := rfl, resume := rfl }

theorem dequeueAMicrotask_alike : AnswersAlike to F R (PageFilled F O) (Web.dequeueAMicrotask k σ s) (Web.dequeueAMicrotask k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  obtain ⟨ledger, tasks, mail, microtasks, parallel, clock, made, turn, returning, resume, page, documents, events, server, registered, assembly⟩ := s
  cases microtasks with
  | nil => exact .stop
  | cons w ws => exact .value hR { hh with microtasks := rfl, causes := rfl, current := rfl, resume := rfl }

/-! ## The clock -/

/-- Each reading of the clock has the same choices in both, and the clock is then where the choice says. -/
theorem unsafeSharedCurrentTime_alike : AnswersAlike Eq F R (PageFilled F O) (Web.unsafeSharedCurrentTime k σ s) (Web.unsafeSharedCurrentTime k' τ t) := by
  unfold Web.unsafeSharedCurrentTime
  rw [hh.clock]
  refine .choose fun ch _ hx => ?_
  cases hx
  unfold Host.choose
  cases Web.isTimeFrom s.clock ch with
  | false => exact .inl ⟨rfl, rfl⟩
  | true => exact .inr ⟨Web.milliseconds (Web.timeOf ch), σ, τ, _, _, rfl, rfl, hR, { hh with clock := rfl }⟩

/-! ## Causes -/

theorem leaveTheCause_alike : AnswersAlike to F R (PageFilled F O) (Web.leaveTheCause k σ s) (Web.leaveTheCause k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  obtain ⟨ledger, tasks, mail, microtasks, parallel, clock, made, turn, returning, resume, page, documents, events, server, registered, assembly⟩ := s
  cases returning with
  | nil => exact .stop
  | cons c cs => exact .value (v := .enum _) hR { hh with returning := rfl, current := rfl }

/-- Keeps the cause in something that may change (`Filling.fixed`). -/
def Knowledge.keepTheCause (K : Knowledge M.toSorts) (x : Value M) : Host.Op M (Web.State M) := fun k σ s =>
  match x with
  | .record r | .obj r => match K.fixes r with
    | false => Web.keepTheCause x k σ s
    | true => .stop (.unsupported n%"#unknown")
  | x => Web.keepTheCause x k σ s

theorem keepTheCause_alike (nb : F.both = false) (h : Fills M F R) (hF : F.Knows K) (x : Value M) :
    AnswersAlike to F R (PageFilled F O) (K.keepTheCause x k σ s) (Web.keepTheCause (F.val x) k' τ t) := by
  have kept (r : Ref) (alone : F.fixed r = false) : R (M.setField σ r Web.kept (Host.Jobs.causeValue s.ledger.current)) (M.setField τ (F.addr r) Web.kept (Host.Jobs.causeValue t.ledger.current)) := by
    rw [hh.current]; exact h.setField r Web.kept (Host.Jobs.causeValue s.ledger.current) hR alone
  cases x with
  | record r =>
    unfold Knowledge.keepTheCause
    simp only
    cases hs : K.fixes r with
    | true => exact .stop
    | false => exact .value (v := .record r) (kept r (hF.may (by rw [hs]; rfl))) hh
  | obj r =>
    unfold Knowledge.keepTheCause
    simp only
    cases hs : K.fixes r with
    | true => exact .stop
    | false => exact .value (v := .obj r) (kept r (hF.may (by rw [hs]; rfl))) hh
  | _ => exact .stop

end

theorem cause?_val {v : Value M} {c : Host.CauseId} (hc : Host.Jobs.cause? v = some c) : Host.Jobs.cause? (F.val v) = some c := by
  unfold Host.Jobs.cause? at hc
  split at hc
  · exact hc
  · cases hc

/-- The cause that a value keeps is the same one in the real page. -/
theorem keptBy_sound (h : Fills M F R) (hR : R σ τ) (s : Web.State M) (o : Outside) {x : Value M} {c : { c : Host.CauseId // c < s.ledger.causes.next }}
    (hc : Web.keptBy σ s x = some c) : Web.keptBy τ (F.page s o) (F.val x) = some c := by
  have same (r : Ref) (hc : Web.keptBy σ s (.record r) = some c) : Web.keptBy τ (F.page s o) (.record (F.addr r)) = some c := by
    unfold Web.keptBy at hc ⊢
    cases hv : Host.Jobs.cause? (M.field σ r Web.kept) with
    | none => simp only [hv] at hc; cases hc
    | some n =>
      simp only [hv] at hc
      simp only [h.plain r Web.kept hR, cause?_val hv]
      exact hc
  cases x with
  | record r => exact same r hc
  | obj r => exact same r hc
  | _ => cases hc

theorem keptByAll_sound (h : Fills M F R) (hR : R σ τ) (s : Web.State M) (o : Outside) : ∀ {xs : List (Value M)} {cs : List { c : Host.CauseId // c < s.ledger.causes.next }},
    Web.keptByAll σ s xs = some cs → Web.keptByAll τ (F.page s o) (xs.map F.val) = some cs
  | [], cs, hc => hc
  | x :: xs, cs, hc => by
    unfold Web.keptByAll at hc
    rw [List.map_cons]
    unfold Web.keptByAll
    split at hc
    · next d ds hd hds =>
      rw [keptBy_sound h hR s o hd, keptByAll_sound h hR s o hds]
      exact hc
    · cases hc

section
variable {O : Outside → Outside → Prop} {s t : Web.State M} {to : Host.Choice → Host.Choice → Prop} (h : Fills M F R) (hR : R σ τ) (hh : PageFilled F O s t) (k k' : Nat)
include h hR hh

theorem enterTheCause_alike (nb : F.both = false) (x : Value M) : AnswersAlike to F R (PageFilled F O) (Web.enterTheCause x k σ s) (Web.enterTheCause (F.val x) k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  unfold Web.enterTheCause
  cases hc : Web.keptBy σ s x with
  | none => exact .stop
  | some c =>
    obtain ⟨c, hlt⟩ := c
    have origin : Web.enterTheCause.origin τ (F.val x) = Web.enterTheCause.origin σ x := by
      cases x with
      | record r => simp only [Filling.val, Web.enterTheCause.origin, h.kind r hR]
      | obj r => rfl
      | _ => cases hc
    have same : (F.page s o).ledger.causes.isCausedBy (F.page s o).ledger.current c = s.ledger.causes.isCausedBy s.ledger.current c := rfl
    rw [keptBy_sound h hR s o hc, origin]
    simp only [same]
    cases s.ledger.causes.isCausedBy s.ledger.current c with
    | true => exact .value (v := .enum _) hR { hh with returning := rfl }
    | false => exact .value (v := .enum _) hR { hh with returning := rfl, causes := rfl, current := rfl }

theorem enterTheCauses_alike (nb : F.both = false) (list : Ref) : AnswersAlike to F R (PageFilled F O) (Web.enterTheCauses list k σ s) (Web.enterTheCauses (F.addr list) k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  unfold Web.enterTheCauses
  rw [h.elems list hR]
  cases hc : Web.keptByAll σ s (M.elems σ list) with
  | none => exact .stop
  | some cs =>
    rw [keptByAll_sound h hR s o hc]
    cases cs with
    | nil => exact .value (v := .enum _) hR { hh with returning := rfl }
    | cons c cs => exact .value (v := .enum _) hR { hh with returning := rfl, causes := rfl, current := rfl }

end

end Facts
