import Facts.Pages.DomHost
import Facts.Pages.HtmlSteps

/-!
# The host of a page from its HTML text, with unknowns

The host of this page does with unknowns what it does with any values in their place (`host_goes`). Most of it is lean-web's, and has that theorem already (`Facts.PageUnder.goes`). Here is the same
for what the page does itself: one choice says what happens next, a click or something that lean-web offers, and while the page waits it counts its work and its time anew and lets go of the timers
that were cleared (`Html.own`).
-/

namespace Facts.Html

open Ecma Ecma.Machine
open Dom (follows forget forget_under theDocument written elementsOf clicked)

section
variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## What the page counts -/

theorem before_map (source : Ecma.Name) (n : Nat) (ts : List (Web.Task M)) : before source n (ts.map F.task) = before source n ts := by
  unfold before
  rw [List.filter_map, List.length_map]; rfl

theorem longest_page (s : Web.State M) (o : Outside) : longest (F.page s o) = longest s := by
  unfold longest
  simp only [Filling.page, List.foldl_map]
  rfl

theorem waitingAnew_map (now clock : Nat) (ps : List (Web.Parallel M)) (w : Web.Waiting) : waitingAnew now clock (ps.map F.parallel) w = waitingAnew now clock ps w := by
  unfold waitingAnew
  split
  · rw [List.zipIdx_map, List.find?_map, Option.map_map]; rfl
  · rfl
  · rfl

theorem settled_alike {O : Outside → Outside → Prop} {s t : Web.State M} (hh : PageFilled F O s t) : PageFilled F O (settled s) (settled t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  have hp := longest_page (F := F) s o
  have tasks : (F.page s o).tasks = s.tasks.map F.task := rfl
  have parallel : (F.page s o).parallel = s.parallel.map F.parallel := rfl
  have mail : (F.page s o).mail = s.mail.map F.letter := rfl
  refine { hh with tasks := ?_, mail := ?_, parallel := ?_, clock := ?_, made := ?_ }
  · simp only [settled, tasks, List.map_map, Function.comp_def, before_map]; rfl
  · simp only [settled, mail, List.map_map, Function.comp_def]; rfl
  · simp only [settled, hp, tasks, parallel, List.zipIdx_map, List.length_map, List.map_map, Function.comp_def, waitingAnew_map, before_map]; rfl
  · simp only [settled, hp]
  · simp only [settled, tasks, parallel, List.length_map]

/-! ## Timers that were cleared -/

/-- Whether a value can be told from the Record at an address: none of its unknowns may be one. -/
def knownIn (K : Knowledge M.toSorts) : Value M → Bool
  | .closure _ captured => captured.all fun v => !K.isHidden v
  | v => !K.isHidden v

theorem isRecord_val (alone : ∀ r, F.shared r = false) (key : Ref) {v : Value M} (hv : F.hides v = false) : isRecord (F.addr key) (F.val v) = isRecord key v := by
  cases v with
  | record r =>
    show Nat.beq (F.addr r) (F.addr key) = Nat.beq r key
    cases h : Nat.beq r key with
    | true => rw [Nat.eq_of_beq_eq_true h]; exact Nat.beq_refl _
    | false =>
      cases h' : Nat.beq (F.addr r) (F.addr key) with
      | false => rfl
      | true =>
        rcases F.addr_inj (Nat.eq_of_beq_eq_true h') with e | ⟨e, -⟩
        · rw [e, Nat.beq_refl] at h; cases h
        · rw [alone r] at e; cases e
  | sym r =>
    obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
    rw [e]
    cases w <;> first
      | (cases hw; done)
      | rfl
  | real x => by_real hv
  | _ => rfl

theorem isOfTheTimer_val (hF : F.Knows K) (alone : ∀ r, F.shared r = false) (key : Ref) {p : Web.Parallel M} (hp : knownIn K p.item = true) :
    isOfTheTimer (F.addr key) (F.parallel p) = isOfTheTimer key p := by
  obtain ⟨⟨item, cause⟩, id, since, source, waiting⟩ := p
  cases waiting with
  | timer ordering start milliseconds =>
    cases item with
    | closure a captured =>
      have hp : ∀ v ∈ captured, K.isHidden v = false := fun v hv => by simpa using List.all_eq_true.1 hp v hv
      have same : (captured.map F.val).any (isRecord (F.addr key)) = captured.any (isRecord key) := by
        rw [List.any_map]
        exact Bool.eq_iff_iff.2 (by
          simp only [List.any_eq_true, Function.comp]
          exact exists_congr fun v => and_congr_right fun hv => by rw [isRecord_val alone key (hF.hides (hp v hv))])
      show (decide (ordering = _) && (F.vals captured).any _) = _
      rw [F.vals_eq, same]; rfl
    | sym r =>
      obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
      show isOfTheTimer (F.addr key) { item := F.val (.sym r), cause, id, since, source, waiting := .timer ordering start milliseconds } = false
      rw [e]
      cases w <;> first
        | (cases hw; done)
        | rfl
    | real x =>
      have hp : F.hides (.real x : Value M) = false := hF.hides (by simpa [knownIn] using hp)
      show isOfTheTimer (F.addr key) { item := F.val (.real x), cause, id, since, source, waiting := .timer ordering start milliseconds } = false
      by_real hp
    | _ => rfl
  | _ => rfl

/-- `Html.LetGoOf` for a run with unknowns. -/
def letGoOfKnown (K : Knowledge M.toSorts) (key : Ref) : Host.Op M (Web.State M) := fun step σ s => match K.fixesNone && s.parallel.all fun p => knownIn K p.item with
  | true => letGoOf key step σ s
  | false => .stop (.unsupported n%"#unknown")

/-! ## What happens next -/

/-- `Html.WhatHappens` for a run with unknowns. -/
def whatHappensKnown (K : Knowledge M.toSorts) : Host.Op M (Web.State M) := fun step σ s => match K.waitsForMore s with
  | true => .stop (.unsupported n%"#unknown")
  | false => whatHappens step σ s

/-- What the page does itself, for a run with unknowns. -/
def ownKnown (K : Knowledge M.toSorts) (alg : AlgId) (args : List (Value M)) : Option (Host.Op M (Web.State M)) := match args with
  | [] => Web.named alg [(n%"Html.WhatHappens", whatHappensKnown K), (n%"Html.CountAnew", fun _ σ s => .value (.enum n%"unused") σ (settled s))]
  | [.record key] => Web.named alg [(n%"Html.LetGoOf", letGoOfKnown K key)]
  | _ => none

variable (M) in
/-- The host of this page for a run with unknowns. Where it would have to ask for anything but what happens next, it is refused: for the time, or for a random number. -/
@[reducible] def unknownHost (S : Web.Bindings.Source) (K : Knowledge M.toSorts) (agent : Ref) : HostOps M where
  State := Web.State M
  Choice := Host.Choice
  op alg args step σ s := match isOwn alg with
    | true => match ownKnown K alg args with
      | some f => answerInside forget (f step σ s)
      | none => .stop (.unsupported n%"#unknown")
    | false => Dom.withoutChoice alg (answerInside forget ((K.page M (K.bindings S agent)).op alg args step σ s))

/-! ## The host does what the page's does -/

theorem filter_map_of {α β : Type} (f : α → β) (p : β → Bool) : ∀ xs : List α, (xs.map f).filter p = (xs.filter fun x => p (f x)).map f
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filter_cons, filter_map_of f p xs]
    cases p (f x) <;> rfl

theorem letGoOf_alike {to : Host.Choice → Host.Choice → Prop} {O : Outside → Outside → Prop} {s t : Web.State M} (nb : F.both = false) (hF : F.Knows K) (hR : R σ τ) (hh : PageFilled F O s t) (key : Ref) (k k' : Nat) :
    AnswersAlike to F R (PageFilled F O) (letGoOfKnown K key k σ s) (letGoOf (F.addr key) k' τ t) := by
  unfold letGoOfKnown
  split
  case h_2 => exact .stop
  next hk =>
  rw [Bool.and_eq_true, List.all_eq_true] at hk
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  have same : ∀ p ∈ s.parallel, isOfTheTimer (F.addr key) (F.parallel p) = isOfTheTimer key p := fun p hp => isOfTheTimer_val hF (hF.allAlone hk.1) key (hk.2 p hp)
  have parallel : (F.page s o).parallel = s.parallel.map F.parallel := rfl
  unfold letGoOf
  have any : (F.page s o).parallel.any (isOfTheTimer (F.addr key)) = s.parallel.any (isOfTheTimer key) := by
    rw [parallel, List.any_map]
    exact Bool.eq_iff_iff.2 (by simp only [List.any_eq_true, Function.comp]; exact exists_congr fun p => and_congr_right fun hp => by rw [same p hp])
  rw [any]
  refine .value (v := .bool _) hR { hh with parallel := ?_ }
  show (F.page s o).parallel.filter _ = _
  rw [parallel, filter_map_of]
  exact congrArg (List.map F.parallel) (List.filter_congr fun p hp => by rw [same p hp])

theorem isOver_eq {O : Outside → Outside → Prop} {s t : Web.State M} (hh : PageFilled F O s t) : isOver t = isOver s := by
  unfold isOver
  rw [hh.microtasks, hh.registered, hh.turn, List.isEmpty_map]

/-- The same can happen next in both runs, and each of it does the same. -/
theorem whatHappens_alike (nb : F.both = false) (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {O : Outside → Outside → Prop} {s t : Web.State M} (hh : PageFilled F O s t)
    (he : ∀ ch, ch ∈ Web.State.happening t.events ↔ ch ∈ Web.State.happening s.events) (hv : t.server = s.server)
    (hO : ∀ ev, O { outside s with events := Web.spend ev s.events } { outside t with events := Web.spend ev t.events }) (k k' : Nat) :
    AnswersAlike Eq F R (PageFilled F O) (whatHappensKnown K k σ s) (whatHappens k' τ t) := by
  unfold whatHappensKnown
  split
  · exact .stop
  next seen =>
  obtain ⟨seen, alone⟩ := goesOn_spec hF seen
  unfold whatHappens
  rw [isOver_eq hh, Dom.theDocument_eq hh]
  split
  · next ps hq hp =>
    obtain ⟨d, hd, hp⟩ := Option.bind_eq_some_iff.1 hp
    rw [hq, hd]
    simp only [Option.map_some, Option.bind_some, Dom.written_sound h hR hp]
    refine .choose fun ch x hx => ?_
    subst hx
    rw [Dom.elementsOf_filled, Dom.clicked_filled]
    cases clicked (elementsOf ps) ch with
    | some o => exact .inr ⟨.obj o, σ, τ, s, t, rfl, rfl, hR, hh⟩
    | none =>
      obtain ⟨o, rfl, hh⟩ := hh.to_page
      have hc : decide (ch ∈ (F.page s o).offers) = decide (ch ∈ s.offers) := decide_eq_decide.2 (offers_page he hv alone ch)
      simp only [Option.map_none, hc]
      cases decide (ch ∈ s.offers) with
      | false => exact .inl ⟨rfl, rfl⟩
      | true =>
        obtain ⟨τ', t', e, hR', hh'⟩ := happen_alike h hR hh hO seen ch
        exact .inr ⟨_, _, _, _, _, rfl, congrArg some e, hR', hh'⟩
  · exact .stop
  · exact .stop

theorem ownKnown_goes (nb : F.both = false) (h : Fills M F R) (hF : F.Knows K) {O : Nat → Nat → Outside → Outside → Prop} (hO : Outsides O) {alg : AlgId} {args : List (Value M)} {f : Host.Op M (Web.State M)}
    (hf : ownKnown K alg args = some f) {s t : Web.State M} {k k' : Nat} (hR : R σ τ) (hh : PageFilled F (O k k') s t) :
    ∃ g, own alg (args.map F.val) = some g ∧ AnswersAlike Eq F R (PageFilled F (O (k + 1) (k' + 1))) (f (k + 1) σ s) (g (k' + 1) τ t) := by
  have next : PageFilled F (O (k + 1) (k' + 1)) s t := hO.lasts_page 0 hh
  unfold ownKnown at hf
  split at hf
  · have hm := named_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, whatHappens_alike nb h hF hR next (hO.happening hh.outside) (hO.server hh.outside) (fun ev => hO.lasts 0 (hO.spend ev hh.outside)) (k + 1) (k' + 1)⟩
    · exact ⟨_, rfl, .value (v := .enum _) hR (settled_alike next)⟩
  · next key =>
    have hm := named_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨_, rfl, letGoOf_alike nb hF hR next key (k + 1) (k' + 1)⟩
  · cases hf

/-- What the page's own operations say of what it keeps goes on beside where its agent is. -/
theorem beside_agent {to : Host.Choice → Host.Choice → Prop} {O : (Ref → Option (LanguageValue M.toSorts)) → Nat → Nat → Outside → Outside → Prop} {agent agent' : Ref} {k k' : Nat}
    (ha : F.addr agent = agent') {x y : HostAnswer M (Web.State M) Host.Choice} (h : AnswersAlike to F R (PageFilled F (O F.unknown k k')) x y) :
    AnswersAlike to F R (PageUnder agent agent' O F k k') x y := by
  cases h with
  | value hR hh => exact .value hR ⟨ha, hh⟩
  | call hR hh => exact .call hR ⟨ha, hh⟩
  | stop hy => exact .stop hy
  | choose he =>
    refine .choose fun ch x hx => ?_
    rcases he ch x hx with h | ⟨v, σ, τ, s, t, h₁, h₂, hR, hh⟩
    · exact .inl h
    · exact .inr ⟨v, σ, τ, s, t, h₁, h₂, hR, ⟨ha, hh⟩⟩

/-- spec 025 FR2: the page's host does what the other one does, with values in the place of the unknowns, whatever it had logged before. Where the other one refuses something, nothing is said
of it. -/
theorem host_goes (nb : F.both = false) (h : Fills M F R) (hF : F.Knows K) (S : Web.Bindings.Source) (es : List Entry) (agent agent' : Ref) :
    HostGoes (unknownHost M S K agent) (hostOps M S agent') (fun _ _ => Eq) F R (PageUnder agent agent' (fun _ => Dom.Follows es) F) := by
  intro a args σ τ s t k k' hR hh
  simp only [unknownHost, hostOps]
  cases isOwn a with
  | true =>
    cases hk : ownKnown K a args with
    | some f =>
      obtain ⟨g, hg, hfg⟩ := ownKnown_goes nb h hF (follows es) hk hR hh.page
      rw [hg]
      exact (beside_agent (O := fun _ => Dom.Follows es) hh.agent hfg).inside forget_under
    | none => exact .stop
  | false =>
    exact Dom.withoutChoice_alike nb a ((PageUnder.goes (fun _ => follows es) nb h hF S (more := Web.Bindings.bindings S agent') (assembly := fun _ _ => none) (fun hg => hg)
      (fun _ _ _ => rfl) k k' hR hh).inside forget_under)

/-! ## All that can happen -/

/-- All that can happen where an operation waits. -/
def events (alg : AlgId) (σ : M.Store) (s : Web.State M) : List Host.Choice := match Nat.beq alg n%"Html.WhatHappens", (theDocument s).bind (written σ) with
  | true, some ps => Dom.allClicks (elementsOf ps) ++ s.offers
  | _, _ => []

theorem no_other {S : Web.Bindings.Source} {agent : Ref} {a : AlgId} {args : List (Value M)} {k : Nat} {s : Web.State M}
    {f : Host.Choice → Option (Value M × M.Store × Web.State M)} (hf : (unknownHost M S K agent).op a args k σ s = .choose f) (ch : Host.Choice) (hc : ch ∉ events a σ s) :
    f ch = none := by
  simp only [unknownHost] at hf
  cases ho : isOwn a with
  | false =>
    rw [ho] at hf
    simp only at hf
    unfold Dom.withoutChoice at hf
    split at hf
    · cases hf
    · next h => exact absurd hf (h f)
  | true =>
    rw [ho] at hf
    simp only at hf
    split at hf
    case h_2 => cases hf
    next g hg =>
    unfold ownKnown at hg
    split at hg
    · have hm := named_mem hg
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · unfold whatHappensKnown at hf
        split at hf
        · cases hf
        unfold whatHappens at hf
        split at hf
        · next ps _ hp =>
          unfold events at hc
          rw [hp] at hc
          simp only [List.mem_append, not_or] at hc
          cases hf
          simp only [Dom.clicked_none hc.1, decide_eq_false hc.2, Option.map_none]
        · cases hf
        · cases hf
      · cases hf
    · have hm := named_mem hg
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      obtain ⟨rfl, rfl⟩ := hm
      unfold letGoOfKnown at hf
      split at hf <;> cases hf
    · cases hg

/-! ## From one state to the next -/

section
variable [DecidableEq (Value M)]

/-- Whether a piece of work is another one with its unknowns filled in. -/
def isTask (T : Filling M.toSorts) (t u : Web.Task M) : Bool := decide (u.item = T.val t.item) && Nat.beq u.cause t.cause && Nat.beq u.source t.source && Nat.beq u.made t.made

def isLetter (T : Filling M.toSorts) (l m : Web.Letter M) : Bool :=
  decide (m.item = T.val l.item) && Nat.beq m.cause l.cause && decide (m.box = T.mailbox l.box) && Nat.beq m.made l.made

def isParallel (T : Filling M.toSorts) (p q : Web.Parallel M) : Bool :=
  decide (q.item = T.val p.item) && Nat.beq q.cause p.cause && Nat.beq q.source p.source && Nat.beq q.id p.id && Nat.beq q.since p.since && decide (q.waiting = p.waiting)

def allAre {α : Type} (is : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => is a b && allAre is as bs
  | _, _ => false

theorem allAre_map {α : Type} {is : α → α → Bool} {f : α → α} (h : ∀ a b, is a b = true → b = f a) : ∀ {as bs : List α}, allAre is as bs = true → bs = as.map f
  | [], [], _ => rfl
  | a :: as, b :: bs, e => by
    simp only [allAre, Bool.and_eq_true] at e
    rw [h a b e.1, allAre_map h e.2]; rfl
  | [], _ :: _, e | _ :: _, [], e => by cases e

theorem isTask_spec {T : Filling M.toSorts} {t u : Web.Task M} (h : isTask T t u = true) : u = T.task t := by
  obtain ⟨⟨item, cause⟩, source, made⟩ := u
  simp only [isTask, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

theorem isLetter_spec {T : Filling M.toSorts} {l m : Web.Letter M} (h : isLetter T l m = true) : m = T.letter l := by
  obtain ⟨⟨item, cause⟩, box, made⟩ := m
  simp only [isLetter, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

theorem isParallel_spec {T : Filling M.toSorts} {p q : Web.Parallel M} (h : isParallel T p q = true) : q = T.parallel p := by
  obtain ⟨⟨item, cause⟩, id, since, source, waiting⟩ := q
  simp only [isParallel, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

/-- Whether a host that waits keeps the same as another one, with its addresses elsewhere and its unknowns filled in. -/
def isSame (T : Filling M.toSorts) (s t : Web.State M) : Bool :=
  isOver s && isOver t && decide (t.ledger.causes = s.ledger.causes) && decide (t.ledger.current = s.ledger.current) && decide (t.clock = s.clock) && decide (t.made = s.made) &&
    decide (t.returning = s.returning) && decide (t.resume = s.resume) && decide (t.documents = s.documents.map T.addr) && Dom.isUnused s.assembly && Dom.isUnused t.assembly &&
    allAre (isTask T) s.tasks t.tasks && allAre (isParallel T) s.parallel t.parallel && allAre (isLetter T) s.mail t.mail

theorem isSame_sound {T : Filling M.toSorts} {s t : Web.State M} (h : isSame T s t = true) : PageFilled T (fun _ _ => True) s t := by
  simp only [isSame, isOver, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨⟨k₁, k₂⟩, k₃⟩⟩, hc⟩, hr⟩, hk⟩, hm⟩, hb⟩, he⟩, hd⟩, ha⟩, hz⟩, ht⟩, hp⟩, hl⟩ := h
  exact ⟨trivial, hc, hr, allAre_map (fun _ _ => isTask_spec) ht, allAre_map (fun _ _ => isLetter_spec) hl, by rw [h₁, k₁]; rfl, allAre_map (fun _ _ => isParallel_spec) hp, hk, hm, by rw [h₃, k₃], hb, he, hd, by rw [h₂, k₂],
    by rw [Dom.isUnused_spec ha, Dom.isUnused_spec hz]; rfl⟩

variable {es : List Entry} {agent agent₀ agent' : Ref} {k k' : Nat} {s b t : Web.State M} {T G : Filling M.toSorts}

/-- After an event the page is in the next state, and its log goes on. -/
theorem next_sound (hs : isSame T b s = true) (hq : Dom.isSilent b = true) (ha : Dom.isAlone b = true) (hT : T.addr agent₀ = agent)
    (hh : PageUnder agent agent' (fun _ => Dom.Follows es) G k k' s t) :
    PageUnder agent₀ agent' (fun _ => Dom.Follows (es ++ ((Dom.logOf s).map Said.known).map (Said.entry G.unknown))) (G.comp T) 0 k' b t := by
  obtain ⟨fs, h₁, h₂⟩ := hh.page.outside.logged
  refine ⟨(congrArg G.addr hT).trans hh.agent, (isSame_sound hs).comp hh.page ⟨⟨[], Dom.isSilent_spec hq 0, ?_⟩, Dom.isAlone_spec ha, hh.page.outside.two⟩⟩
  rw [Dom.known_entries, Dom.logOf_eq h₁, List.append_nil]
  exact h₂

theorem first_sound (hs : isSame T b t = true) (hq : Dom.isSilent b = true) (ha : Dom.isAlone b = true) (ha' : Dom.isAlone t = true) (hT : T.addr agent = agent')
    (hl : Logged t.ledger k es) : PageUnder agent agent' (fun _ => Dom.Follows es) T 0 k b t :=
  ⟨hT, { isSame_sound hs with
    outside := ⟨⟨[], Dom.isSilent_spec hq 0, by rw [List.append_nil]; exact hl.of_entries rfl rfl⟩, Dom.isAlone_spec ha, Dom.isAlone_spec ha'⟩ }⟩

end

end

/-! ## The page as a `Watch` -/

/-- None of the operations that the page does itself logs something, and what happens where it waits is no entry of its own. -/
theorem own_logs {M : Model} {alg : AlgId} {args : List (Value M)} {f : Host.Op M (Web.State M)} (h : Html.own alg args = some f) : Web.LogsOne f := by
  unfold Html.own at h
  split at h
  · refine Web.logs_named h ⟨?_, ?_, trivial⟩
    · intro k σ s s' h
      unfold whatHappens at h
      split at h
      · obtain ⟨ch, v, σ', h⟩ := h
        dsimp only at h
        split at h
        · cases h; exact .none rfl rfl
        · split at h
          · have := Web.logs_happen k σ s ch
            rwa [Option.some.inj h] at this
          · cases h
      · exact False.elim h
      · exact False.elim h
    · intro k σ s s' h; cases h; exact .none rfl rfl
  · refine Web.logs_named h ⟨?_, trivial⟩
    intro k σ s s' h; cases h; exact .none rfl rfl
  · cases h

/-- spec 010 FR3: a page from its HTML text only adds to its log. -/
theorem logs_only {p : EcmaEngine.Profile} (m : Made p) : LogsOnly (scriptRun m) fun s : Web.State (Page.M p) => s.ledger where
  shows hl := congrArg Shown.log (hl.shown _)
  each alg args k σ s s' hl := by
    dsimp only [scriptRun, Html.H, hostOps] at hl
    split at hl
    · split at hl
      · next f hf =>
        obtain ⟨t, ht, rfl⟩ := Facts.leads_inside hl
        exact (own_logs hf k σ s t ht).with_same rfl rfl
      · exact False.elim hl
    · obtain ⟨t, ht, rfl⟩ := Facts.leads_inside hl
      exact (Web.logs_one _ _ alg args k σ s t ht).with_same rfl rfl

/-- spec 010 FR2: the page in the engine of a browser, which is made once. What one sees is its document, and the errors that nothing caught. -/
def watch (p : EcmaEngine.Profile) (hp : p ∈ Page.browsers) (m : Made p) (hm : m.program = program p) : Watch p where
  page := scriptRun m
  Kept := Web.State (Page.M p)
  Event := Host.Choice
  op K agent := (unknownHost (Page.M p) m.source K agent).op
  inside K agent n s := Knowledge.insidePage (M := Page.M p) K agent n s
  said s := (Dom.logOf s).map .known
  Beside es agent F := PageUnder (M := Page.M p) agent (Dom.agentOf p m.program) (fun _ => Dom.Follows es) F
  isEvent _ ch x := ch = x
  events a _ σ s := events (M := Page.M p) a σ s
  Sight := List Dom.Bit
  sight _ σ s := ((theDocument s).bind (written (M := Page.M p) σ)).bind Dom.sightOf
  text u bits := Dom.textOf (M := Page.M p) u bits
  fits T b w := isSame (M := Page.M p) T b w && Dom.isSilent b && Dom.isAlone b
  begins agent T b t k := match isSame (M := Page.M p) T b t && Dom.isSilent b && Dom.isAlone b && Dom.isAlone t && decide (T.addr agent = Dom.agentOf p m.program) with
    | true => logged? t.ledger k
    | false => none
  right := by
    have steps := has_steps p
    rw [← hm] at steps
    exact Summary.all_right steps (Click.has_room p hp) (Click.has_bits p hp)
  lasts es _ _ := PageUnder.lasts (M := Page.M p) fun _ => follows es
  agrees hA _ hi h := by
    simp only [Knowledge.insidePage, Bool.and_eq_true, Nat.blt_eq] at hi
    exact ⟨(hA.addr _ hi.1).symm.trans h.agent, h.page.agree hA hi.2⟩
  goes hF nb es agent := host_goes nb (Exact.fills p _ _) hF m.source es agent _
  total ch := ⟨ch, fun _ => rfl⟩
  no_other h := no_other (M := Page.M p) h
  shown _ := fun hR hh hs hx => by
    obtain ⟨ps, hp, hb⟩ := Option.bind_eq_some_iff.1 hx
    exact Dom.shown_sound (M := Page.M p) (Exact.fills p _ _) hR hh (List.map_eq_nil_iff.1 hs) hp hb
  fits_sound hf := fun hT hh => by
    simp only [Bool.and_eq_true] at hf
    exact next_sound (M := Page.M p) hf.1.1 hf.1.2 hf.2 hT hh
  begins_sound h := by
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact first_sound (M := Page.M p) hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2 (logged?_spec h)
    · cases h
  ledger t := t.ledger
  only := logs_only m
  logged h hs := by
    obtain ⟨fs, h₁, h₂⟩ := h.page.outside.logged
    obtain rfl : fs = [] := (Dom.logOf_eq h₁).symm.trans (List.map_eq_nil_iff.1 hs)
    rw [List.append_nil] at h₂
    exact h₂.of_entries rfl rfl

end Facts.Html
