import EcmaEngine.Returns
import Facts.Cases
import Facts.Follow
import Facts.Given
import Facts.Table
import Facts.Zones
import Facts.Pages.Logged
import Facts.Pages.Page
import Facts.Pages.Adding
import Facts.Pages.Together

/-!
# Pages that wait for their visitor

A page that waits again and again never ends. So a certificate for two scripts lists states of the page: small copies of what either script has in memory while the page waits. A
state can have unknowns in it: "the count is some Number" is one state, and it stands for the page after any number of clicks. For each event that can happen in a state, a tree
of cases says to which state of the list it leads (`Facts.Cases`): one where the count is more than 10, and one where it isn't. `Watch.verify` runs both scripts once for each
leaf. On the way both have to log the same, and while they wait one has to see the same, whatever the unknowns are. Then the two scripts show the same, however many events there
are (`Watch.verify_sound`). Who made the certificate doesn't matter (spec 030 FR13).

Nearly all cells of a state are those of the realm, and hardly any of them is ever changed. They are the *ground*, which is checked once for a page (`Exact.Ground`). Of a state only
what is different from the ground is looked at, so a check takes as long as what the scripts do, and not as long as there are cells.

What a page brings for that is a `Watch`.
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine

/-- What the unknowns are. -/
abbrev Unknowns := Ref → Option (LanguageValue sorts)

/-- The values of some unknowns. -/
abbrev Values := List (Val sorts)

instance (p : EcmaEngine.Profile) : DecidableEq (Value (Page.M p)) := inferInstanceAs (DecidableEq (Val sorts))

/-! ## What a page brings -/

/-- A page that waits for its visitor again and again, and what it takes to run it with unknowns: a host for such a run, which does what the page's own host does with any values in
the place of the unknowns. -/
structure Watch (p : EcmaEngine.Profile) where
  page : ScriptRun (Page.M p)
  /-- What the host of a run with unknowns keeps, -/
  Kept : Type
  /-- what can happen there, as far as it is known, -/
  Event : Type
  [decideEvent : DecidableEq Event]
  /-- and what it does, when the page's agent is at `agent`. -/
  op : Knowledge sorts → (agent : Ref) → AlgId → List (Val sorts) → Nat → EcmaEngine.Store → Kept → HostAnswer (Page.M p) Kept Event
  /-- Whether the addresses that it keeps are below a number. -/
  inside : Knowledge sorts → (agent : Ref) → Nat → Kept → Bool
  /-- What it has logged. -/
  said : Kept → List (Said sorts)
  /-- The page has logged these entries, and then what the run with unknowns has. What both hosts keep goes together under a filling, after so many steps of each run. -/
  Beside : List Entry → (agent : Ref) → Filling sorts → Nat → Nat → Kept → page.H.State → Prop
  /-- Which event a choice of the page is, when the unknowns are these. -/
  isEvent : Unknowns → page.H.Choice → Event → Prop
  /-- All that can happen where an operation waits. -/
  events : AlgId → List (Val sorts) → EcmaEngine.Store → Kept → List Event
  /-- What one sees while the page waits, besides the log, as far as it is known, -/
  Sight : Type
  [decideSight : DecidableEq Sight]
  sight : Knowledge sorts → EcmaEngine.Store → Kept → Option Sight
  /-- and its text, when the unknowns are these. -/
  text : Unknowns → Sight → String
  /-- Whether the host keeps after an event what it keeps in a state, where a filling says what the unknowns of the state are and where its cells are. -/
  fits : Filling sorts → (state after : Kept) → Bool
  /-- What the page has logged when it waits for the first time, if its host keeps then what it keeps in a state. -/
  begins : (agent : Ref) → Filling sorts → (state : Kept) → page.H.State → (steps : Nat) → Option (List Entry)
  /-- The page has the steps of the standard that the summaries speak of. -/
  right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right page.P
  lasts : ∀ es agent F, Lasts (Beside es agent F)
  /-- Another filling that says the same of what is kept and of what was logged does as well. -/
  agrees : ∀ {K es agent F G n k k' s t}, Agree K n F G → F.unknown = G.unknown ∨ said s = [] → inside K agent n s = true → Beside es agent F k k' s t → Beside es agent G k k' s t
  /-- The page's host does what the other one does. Nobody asks that it stops where the other one refuses something. -/
  goes : ∀ {K F}, Filling.Knows (M := Page.M p) F K → F.both = false → ∀ es agent, HostGoes (M := Page.M p) { State := Kept, Choice := Event, op := op K agent } page.H
    (fun _ _ => isEvent F.unknown) F (Exact.Filled F) (Beside es agent F)
  /-- Each choice of the page is an event. What an event brings with it, such as a text that somebody types, would have to be an unknown here. -/
  total : ∀ ch, ∃ x, ∀ u, isEvent u ch x
  no_other : ∀ {K agent a args k σ s f}, op K agent a args k σ s = .choose f → ∀ x, x ∉ events a args σ s → f x = none
  shown : ∀ {K F}, Filling.Knows (M := Page.M p) F K → ∀ {es agent k σ s x} {c : Config (Page.M p) page.H}, Exact.Filled F σ c.store → Beside es agent F k c.steps s c.host →
    said s = [] → sight K σ s = some x → Facts.shown (page.observe c) = view es (text F.unknown x)
  fits_sound : ∀ {T b w}, fits T b w = true → ∀ {es agent agent' G k k' t}, T.addr agent' = agent → Beside es agent G k k' w t →
    Beside (es ++ (said w).map (Said.entry (M := Page.M p) G.unknown)) agent' (G.comp T) 0 k' b t
  begins_sound : ∀ {agent T b t k es}, begins agent T b t k = some es → Beside es agent T 0 k b t
  /-- What the page's host has logged. -/
  ledger : page.H.State → Host.Ledger
  /-- The page shows that, and only adds to it. -/
  only : LogsOnly page ledger
  /-- Where a run with unknowns has logged nothing, the page has logged what it had before. -/
  logged : ∀ {es agent F k k' s t}, Beside es agent F k k' s t → said s = [] → Logged (ledger t) k' es

namespace Watch

variable {p : EcmaEngine.Profile} (W : Watch p)

instance : DecidableEq W.Event := W.decideEvent
instance : DecidableEq W.Sight := W.decideSight

/-- What the page runs. -/
abbrev Conf := Config (Page.M p) W.page.H

/-- The host of a run with unknowns. -/
@[reducible] def host (K : Knowledge sorts) (agent : Ref) : HostOps (Page.M p) := { State := W.Kept, Choice := W.Event, op := W.op K agent }

/-- What is run in place of the page, with unknowns. -/
abbrev Small (K : Knowledge sorts) (agent : Ref) := Config (Page.M p) (W.host K agent)

/-! ## States -/

/-- A state of a page that waits. -/
structure State where
  frames : List (Frame sorts)
  context : List Ref
  agent : Ref
  store : EcmaEngine.Store
  host : W.Kept

variable {W}

/-- A state as what is run with unknowns. -/
def State.small (a : W.State) (K : Knowledge sorts) : W.Small K a.agent := ⟨a.frames, a.context, a.agent, a.store, a.host, 0⟩

/-- Whether all addresses in a state are those of cells that it has. It looks at a cell of the ground only where the state has another one. -/
def State.closed (ground : Exact.Ground) (a : W.State) (K : Knowledge sorts) : Bool :=
  Exact.withinFrom (answers := Intl.Zones.answers p) K (W.inside K a.agent) ground.store (a.small K)

theorem State.closed_within {ground : Exact.Ground} {a : W.State} {K : Knowledge sorts} (h : a.closed ground K = true) :
    Exact.within (answers := Intl.Zones.answers p) K (W.inside K a.agent) (a.small K) = true := Exact.withinFrom_sound (ground.within K) (.refl K) h

theorem State.closed_size {ground : Exact.Ground} {a : W.State} {K : Knowledge sorts} (h : a.closed ground K = true) : ground.store.size ≤ a.store.size := by
  simp only [State.closed, Exact.withinFrom, Bool.and_eq_true] at h
  exact Exact.withinSince_size h.1.1.1.1

variable (p) in
/-- What is known in a state: the shapes of its unknowns, and which of them are computed of others. -/
def knownIn (us : Given sorts) : Knowledge sorts := Given.known (M := Page.M p) us

variable (p) in
/-- Whether the unknowns of a state make sense, and none of them is a cell of the ground. -/
def above (ground : Exact.Ground) (us : Given sorts) : Bool := Given.fits (M := Page.M p) us ground.store.size

theorem above_spec {ground : Exact.Ground} {us : Given sorts} (h : above p ground us = true) (xs : Values) (r : Nat) (hr : r < ground.store.size) : us.symbols xs r = none :=
  Given.symbols_none (Given.spots_above (M := Page.M p) h hr)

/-- The page `c` is in the state `a`, where the filling says what its unknowns are and where its cells are. It has logged `es` until now. -/
structure Is (es : List Entry) (F : Filling sorts) (a : W.State) (c : W.Conf) : Prop where
  both : F.both = false
  /-- The state says of every name which property or binding there is. -/
  says : ∀ r s, F.unsaid r s = false
  /-- And of every field what is in it. -/
  tells : ∀ r, F.secret r = false
  /-- No two cells of it are one in the page, and each may change. -/
  free : ∀ r, F.fixed r = false
  frames : c.frames = a.frames.map F.frame
  context : c.context = a.context.map F.addr
  agent : c.agent = F.addr a.agent
  store : Exact.Filled F a.store c.store
  host : W.Beside es a.agent F 0 c.steps a.host c.host

theorem Is.under {es : List Entry} {F : Filling sorts} {a : W.State} {c : W.Conf} (h : Is es F a c) (K : Knowledge sorts) :
    Under (M := Page.M p) (H := W.host K a.agent) (H' := W.page.H) F (Exact.Filled F) (W.Beside es a.agent F) (a.small K) c :=
  ⟨h.frames, h.context, h.agent, h.store, h.host⟩

/-- The same state under a filling that says the same of it. -/
theorem Is.agree {ground : Exact.Ground} {K : Knowledge sorts} {es : List Entry} {F G : Filling sorts} {a : W.State} {c : W.Conf} (h : Is es F a c)
    (ha : a.closed ground K = true) (hs : W.said a.host = []) (hA : Agree K a.store.size F G) (he : F.addr = G.addr) (nb : G.both = false)
    (says : ∀ r s, G.unsaid r s = false) (tells : ∀ r, G.secret r = false) (free : ∀ r, G.fixed r = false) : Is es G a c := by
  have ha := State.closed_within ha
  simp only [Exact.within, Bool.and_eq_true] at ha
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := ha
  exact {
    both := nb
    says := says
    tells := tells
    free := free
    frames := h.frames.trans (hA.frames h₂)
    context := h.context.trans (Exact.context_agree hA h₃)
    agent := h.agent.trans (hA.addr _ (by simpa only [State.small, Nat.blt_eq] using h₄))
    store := h.store.agree hA he (fun r hr => by rw [G.shared_of_fixed (free r)] at hr; cases hr) (fun _ => free _) h₁
    host := W.agrees hA (.inr hs) h₅ h.host }

/-- The page `c` is in the state `a`, where its unknowns `us` are `xs`. It has logged `es` until now. -/
def Placed (us : Given sorts) (es : List Entry) (xs : Values) (a : W.State) (c : W.Conf) : Prop :=
  ∃ F : Filling sorts, us.Are xs F ∧ Filling.Knows (M := Page.M p) F (knownIn p us) ∧ Is es F a c

/-! ## What happens in a state -/

/-- Whether the page waits in a state, and nothing can happen there but these events. -/
def covers (K : Knowledge sorts) (a : W.State) (xs : List W.Event) : Bool :=
  match Knowledge.step (M := Page.M p) K W.page.P (W.host K a.agent) (a.small K), Knowledge.calls (M := Page.M p) K W.page.P (a.small K) with
  | .needs _ _, some (alg, args, σ) => (W.events alg args σ a.host).all fun x => decide (x ∈ xs)
  | _, _ => false

/-- How far a run goes: until the page waits for the next time, if that is within so many steps, or so many steps, if the page doesn't wait until then. -/
inductive Far where
  | toWait (budget : Nat)
  | steps (n : Nat)
deriving DecidableEq, Repr

/-- A run with unknowns as far as that. -/
def goOn (ground : Exact.Ground) (K : Knowledge sorts) {agent : Ref} (far : Far) (c : W.Small K agent) : Option (W.Small K agent) :=
  let run := Exact.follow (answers := Intl.Zones.answers p) K (Knowledge.call (M := Page.M p) K Summary.all W.page.P) W.page.P (W.inside K agent)
  match far with
  | .toWait budget => run true budget ground.store c
  | .steps n => run false n ground.store c

/-- Where an event leads, with what follows. -/
def after (ground : Exact.Ground) (far : Far) (K : Knowledge sorts) (a : W.State) (x : W.Event) : Option (W.Small K a.agent) :=
  match Knowledge.step (M := Page.M p) K W.page.P (W.host K a.agent) (a.small K) with
  | .needs _ f => match f x with
    | some c => goOn ground K far c
    | none => none
  | _ => none

/-- Where a run comes to from a state on the way, which waits for nothing: with one step at least. -/
def onward (ground : Exact.Ground) (far : Far) (K : Knowledge sorts) (a : W.State) : Option (W.Small K a.agent) :=
  match Knowledge.step (M := Page.M p) K W.page.P (W.host K a.agent) (a.small K) with
  | .next _ => match far with
    | .toWait _ => goOn ground K far (a.small K)
    | .steps n => match n with
      | 0 => none
      | n + 1 => goOn ground K (.steps (n + 1)) (a.small K)
  | _ => none

section
variable {K : Knowledge sorts} {F : Filling sorts} {es : List Entry} {a : W.State} {c : W.Conf} (h : Is es F a c) (hF : Filling.Knows (M := Page.M p) F K)
include h hF

/-- What waits in a run with unknowns waits on the page, and goes on alike with each choice. -/
theorem Is.waits {x : W.Small K a.agent} {f : W.Event → Option (W.Small K a.agent)}
    (hn : Knowledge.step (M := Page.M p) K W.page.P (W.host K a.agent) (a.small K) = .needs x f) :
    ∃ f', step W.page.P W.page.H c = .needs c f' ∧ ∀ ch y, W.isEvent F.unknown ch y → (f y = none ∧ f' ch = none) ∨
      ∃ c₁ d₁, f y = some c₁ ∧ f' ch = some d₁ ∧ Under (M := Page.M p) (H := W.host K a.agent) (H' := W.page.H) F (Exact.Filled F) (W.Beside es a.agent F) c₁ d₁ :=
  Exact.waits_under (answers := Intl.Zones.answers p) (to := fun F _ _ => W.isEvent F.unknown) (HR := W.Beside es a.agent) hF h.both (W.goes hF h.both es a.agent) (W.lasts es a.agent F) hn
    (h.under K)

/-- spec 030 FR13: no other event can happen on the page. -/
theorem Is.covered {xs : List W.Event} (hc : covers K a xs = true) :
    ∃ f', step W.page.P W.page.H c = .needs c f' ∧ ∀ ch y, W.isEvent F.unknown ch y → y ∉ xs → f' ch = none := by
  unfold covers at hc
  split at hc
  case h_2 => cases hc
  next x f alg args σ hn hcalls =>
  obtain ⟨f', hf', each⟩ := h.waits hF hn
  refine ⟨f', hf', fun ch y hy hne => ?_⟩
  obtain ⟨alg', args', σ', g, hcalls', hg, hfg⟩ := needs_calls (M := Page.M p) hn
  obtain ⟨rfl, rfl, rfl⟩ : alg' = alg ∧ args' = args ∧ σ' = σ := by
    have := hcalls'.symm.trans hcalls
    cases this; exact ⟨rfl, rfl, rfl⟩
  have none_ : f y = none := hfg y (W.no_other hg y fun hm => hne (of_decide_eq_true (List.all_eq_true.1 hc y hm)))
  rcases each ch y hy with ⟨-, h⟩ | ⟨_, _, h, -⟩
  · exact h
  · rw [none_] at h; cases h

omit h in
/-- Where a run with unknowns comes to, every page comes to that has values in their place. It has taken a step on the way if the other one doesn't wait where it begins, and has steps to take. -/
theorem goes_on (hK : Knowledge.Closed (M := Page.M p) K) (nb : F.both = false) {ground : Exact.Ground} {far : Far} {c₁ w : W.Small K a.agent} {d : W.Conf} (ha : goOn ground K far c₁ = some w)
    (hu : Under (M := Page.M p) (H := W.host K a.agent) (H' := W.page.H) F (Exact.Filled F) (W.Beside es a.agent F) c₁ d) :
    ∃ j w' G, ComesIn W.page.P W.page.H j d w' ∧ F.Moved G ∧ Filling.Knows (M := Page.M p) G K ∧
      Under (M := Page.M p) (H := W.host K a.agent) (H' := W.page.H) G (Exact.Filled G) (W.Beside es a.agent G) w w' ∧
      (0 < j ∨ far = .steps 0 ∨ ∃ x f, Knowledge.step (M := Page.M p) K W.page.P (W.host K a.agent) c₁ = .needs x f) := by
  have all {toWait : Bool} {n : Nat} (ha : Exact.follow (answers := Intl.Zones.answers p) K (Knowledge.call (M := Page.M p) K Summary.all W.page.P) W.page.P (W.inside K a.agent) toWait n
      ground.store c₁ = some w) := Exact.follow_marks (Is := Exact.nothingBeside) (answers := Intl.Zones.answers p) (to := fun F _ _ => W.isEvent F.unknown) (HR := W.Beside es a.agent) (.refl _)
    (Exact.call_skips (answers := Intl.Zones.answers p) (H := W.host K a.agent) (H' := W.page.H) (host := W.inside K a.agent) (HR := W.Beside es a.agent) W.right (W.lasts es a.agent)
      (fun hA hu hi h => W.agrees hA (.inl hu) hi h) hK) (W.lasts es a.agent) hK 
    (fun F hF nb => @Exact.HostGoes.beside p (Intl.Zones.answers p) (W.host K a.agent) W.page.H (fun F _ _ => W.isEvent F.unknown) (W.Beside es a.agent) F (W.goes hF nb es a.agent)) ha (ground.within K) hF nb { hu with store := Exact.nothing_beside.2 hu.store }
  cases far with
  | toWait budget =>
    cases budget with
    | zero => cases ha
    | succ budget =>
      obtain ⟨j, w', G, hw', hG, hGK, hu', -, hj⟩ := all ha
      exact ⟨j, w', G, hw', hG, hGK, { hu' with store := Exact.nothing_beside.1 hu'.store }, hj.imp id fun hj => .inr (hj.resolve_left nofun)⟩
  | steps n =>
    obtain ⟨j, w', G, hw', hG, hGK, hu', -, hj⟩ := all ha
    exact ⟨j, w', G, hw', hG, hGK, { hu' with store := Exact.nothing_beside.1 hu'.store }, hj.imp id fun hj => hj.imp (fun e => by rw [e]) id⟩

/-- An event leads any page in the state `a` to a page that is what the run with unknowns gives, with values in their place. -/
theorem Is.goes (hK : Knowledge.Closed (M := Page.M p) K) {ground : Exact.Ground} {far : Far} {x : W.Event} {w : W.Small K a.agent} (ha : after ground far K a x = some w)
    {ch : W.page.H.Choice} (hx : W.isEvent F.unknown ch x) :
    ∃ f c' w' G, step W.page.P W.page.H c = .needs c f ∧ f ch = some c' ∧ Comes W.page.P W.page.H c' w' ∧ (F.Moved G ∧ (∀ r s, G.unsaid r s = false) ∧ (∀ r, G.secret r = false) ∧ ∀ r, G.fixed r = false) ∧
      Filling.Knows (M := Page.M p) G K ∧
      Under (M := Page.M p) (H := W.host K a.agent) (H' := W.page.H) G (Exact.Filled G) (W.Beside es a.agent G) w w' := by
  have says := h.says
  have tells := h.tells
  have free := h.free
  have nb := h.both
  unfold after at ha
  split at ha
  case h_2 => cases ha
  next y f hn =>
  split at ha
  case h_2 => cases ha
  next c₁ hc₁ =>
  obtain ⟨f', hf', each⟩ := h.waits hF hn
  rcases each ch x hx with ⟨h, -⟩ | ⟨c₂, d, h, hd, hu⟩
  · rw [hc₁] at h; cases h
  · rw [hc₁] at h; cases h
    obtain ⟨_, w', G, hw', hG, hGK, hu', -⟩ := goes_on (a := a) hF hK nb ha hu
    exact ⟨f', d, w', G, hf', hd, hw'.comes, ⟨hG, fun r s => by rw [hG.unsaid]; exact says r s, fun r => by rw [hG.secret]; exact tells r, fun r => (hG.fixed r).trans (free r)⟩, hGK, hu'⟩

/-- A state on the way leads any page that is in it to a page that is what the run with unknowns gives, after a step at least. -/
theorem Is.goesOn (hK : Knowledge.Closed (M := Page.M p) K) {ground : Exact.Ground} {far : Far} {w : W.Small K a.agent} (ha : onward ground far K a = some w) :
    ∃ n w' G, ComesIn W.page.P W.page.H (n + 1) c w' ∧ (F.Moved G ∧ (∀ r s, G.unsaid r s = false) ∧ (∀ r, G.secret r = false) ∧ ∀ r, G.fixed r = false) ∧
      Filling.Knows (M := Page.M p) G K ∧
      Under (M := Page.M p) (H := W.host K a.agent) (H' := W.page.H) G (Exact.Filled G) (W.Beside es a.agent G) w w' := by
  unfold onward at ha
  split at ha
  case h_2 => cases ha
  next hn =>
  have go {far : Far} (ne : far ≠ .steps 0) (ha : goOn ground K far (a.small K) = some w) :
      ∃ n w' G, ComesIn W.page.P W.page.H (n + 1) c w' ∧ (F.Moved G ∧ (∀ r s, G.unsaid r s = false) ∧ (∀ r, G.secret r = false) ∧ ∀ r, G.fixed r = false) ∧
        Filling.Knows (M := Page.M p) G K ∧
        Under (M := Page.M p) (H := W.host K a.agent) (H' := W.page.H) G (Exact.Filled G) (W.Beside es a.agent G) w w' := by
    obtain ⟨j, w', G, hw', hG, hGK, hu', hj⟩ := goes_on (a := a) hF hK h.both ha (h.under K)
    have pos : 0 < j := by
      rcases hj with hj | hj | ⟨_, _, hj⟩
      · exact hj
      · exact absurd hj ne
      · rw [hn] at hj; cases hj
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact ⟨n, w', G, hw', ⟨hG, fun r s => by rw [hG.unsaid]; exact h.says r s, fun r => by rw [hG.secret]; exact h.tells r, fun r => (hG.fixed r).trans (h.free r)⟩, hGK, hu'⟩
  cases far with
  | toWait budget => exact go (by intro e; cases e) ha
  | steps n =>
    cases n with
    | zero => cases ha
    | succ n => exact go (by intro e; cases e) ha

end

/-! ## The next state -/

/-- Whether an event led to the state `b`, with its own cells where the table says and `ys` for its unknowns. The cells of the ground are where they were. -/
def lands (ground : Exact.Ground) {K : Knowledge sorts} {agent : Ref} (t : Exact.Table) (us : Given sorts) (ys : Values) (b : W.State) (w : W.Small K agent) : Bool :=
  let τ : EcmaEngine.Store := w.store
  let frames : List (Frame sorts) := w.frames
  if h : t.goesBack (τ.size - ground.itself.store.size) = true then
    let F := ground.itself.fill t τ.size h (us.symbols ys) (us.marks ys)
    decide (b.store.size = ground.store.size + t.to.size) && ground.itself.fits F b.store τ && decide (frames = b.frames.map F.frame) &&
      decide (w.context = b.context.map F.addr) && decide (w.agent = F.addr b.agent) && decide (F.addr b.agent = agent) && W.fits F b.host w.host &&
      Given.arrives (M := Page.M p) us K F && (List.range t.to.size).all fun i => (K.shape (F.addr (ground.store.size + i))).isNone
  else false

/-- What a state says of its unknowns is what both of two runs say that come to it, when they say the same of the unknowns on the way. -/
theorem lands_same {ground : Exact.Ground} {K : Knowledge sorts} {agent : Ref} {t : Exact.Table} {us : Given sorts} {ys : Values} {b : W.State} {w : W.Small K agent}
    (h : lands ground t us ys b w = true) {G G' : Filling sorts} (hG : Filling.Knows (M := Page.M p) G K) (hu : G.unknown = G'.unknown)
    (hm : ∀ r, (K.marks r).isKnown = true → G.marks r = G'.marks r) {H : Filling sorts} (hH : us.Are (ys.map G'.val) H) : us.Are (ys.map G.val) H := by
  unfold lands at h
  simp only at h
  split at h
  case isFalse => cases h
  next hback =>
  simp only [Bool.and_eq_true] at h
  exact Given.Are.swap (M := Page.M p) hG (F := ground.itself.fill t _ hback (us.symbols ys) (us.marks ys)) ⟨rfl, fun _ _ _ => rfl⟩ h.1.2 hu hm hH

theorem lands_sound {ground : Exact.Ground} {K : Knowledge sorts} {agent : Ref} {t : Exact.Table} {us : Given sorts} {ys : Values} {b : W.State} {w : W.Small K agent}
    (h : lands ground t us ys b w = true) (hb : b.closed ground (knownIn p us) = true) (ha : above p ground us = true) (hs : W.said b.host = []) {G : Filling sorts}
    (hG : Filling.Knows (M := Page.M p) G K) (hground : ∀ r : Nat, r < ground.store.size → G.unknown r = none) (says : ∀ r s, G.unsaid r s = false)
    (tells : ∀ r, G.secret r = false) (free : ∀ r, G.fixed r = false) {es : List Entry} {w' : W.Conf}
    (hu : Under (M := Page.M p) (H := W.host K agent) (H' := W.page.H) G (Exact.Filled G) (W.Beside es agent G) w w') :
    Placed us (es ++ (W.said w.host).map (Said.entry (M := Page.M p) G.unknown)) (ys.map G.val) b w' := by
  unfold lands at h
  simp only at h
  split at h
  case isFalse => cases h
  next hback =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsize, hf⟩, hr⟩, hx⟩, hagent⟩, ha'⟩, hhost⟩, hv⟩, hno⟩ := h
  generalize hF : ground.itself.fill t _ hback (us.symbols ys) (us.marks ys) = F at hf hr hx hagent ha' hhost hv hno
  have filled : Exact.Filled F b.store w.store := by subst hF; exact Exact.Ground.Place.fits_sound (above_spec ha ys) hsize hback hf
  have still (r : Nat) (h : r < ground.store.size) : F.addr r = r := by rw [← hF]; exact ground.itself.addr_ground t _ h
  have none_ : ∀ r, (G.comp F).fixed r = false := fun r => by rw [Filling.comp_fixed, free, ← hF]; rfl
  have says' : ∀ r s, (G.comp F).unsaid r s = false := fun r s => by rw [← hF]; exact says _ s
  have tells' : ∀ r, (G.comp F).secret r = false := fun r => by rw [← hF]; exact tells _
  -- the same addresses, and for the unknowns of the state what they are
  obtain ⟨hN, are, knows⟩ := Given.comes (M := Page.M p) ha hG (vs := ys) (F := F) (by rw [← hF]; exact ⟨rfl, fun _ _ _ => rfl⟩) hv says' none_ tells'
  let N : Filling sorts := (G.comp F).having us (ys.map G.val)
  have hN : ∀ r, N.unknown r = (F.unknown r).map G.lang := hN
  have knows : Filling.Knows (M := Page.M p) N (knownIn p us) := knows
  have same (r : Nat) (hr' : ((knownIn p us).shape r).isSome = true ∨ r < b.store.size) : (G.comp F).val (.sym r) = N.val (.sym r) := by
    cases hr : F.unknown r with
    | some v =>
      have h₁ : (G.comp F).unknown r = some (G.lang v) := by simp only [Filling.comp, hr]
      have h₂ : N.unknown r = some (G.lang v) := by rw [hN, hr]; rfl
      rw [(G.comp F).val_sym_unknown h₁, N.val_sym_unknown h₂]
    | none =>
      have h₂ : N.unknown r = none := by rw [hN, hr]; rfl
      rcases hr' with h | h
      · exact absurd h₂ (knows.unknown_ne r h)
      · have h₁ : (G.comp F).unknown r = none := by
          simp only [Filling.comp, hr]
          by_cases hr : r < ground.store.size
          · rw [still r hr]; exact hground r hr
          · have := List.all_eq_true.1 hno (r - ground.store.size) (List.mem_range.2 (by omega))
            rw [show ground.store.size + (r - ground.store.size) = r by omega] at this
            exact hG.known _ (Option.isNone_iff_eq_none.1 this)
        rw [(G.comp F).val_sym h₁, N.val_sym h₂]; rfl
  have is : Is (es ++ (W.said w.host).map (Said.entry (M := Page.M p) G.unknown)) (G.comp F) b w' := {
    both := by rw [← hF]; rfl
    says := says'
    tells := tells'
    free := none_
    frames := (hu.frames.trans (congrArg (List.map G.frame) hr)).trans ((List.map_map ..).trans (List.map_congr_left fun f _ => (Filling.comp_frame G F f).symm))
    context := (hu.context.trans (congrArg (List.map G.addr) hx)).trans (List.map_map ..)
    agent := hu.agent.trans (congrArg G.addr hagent)
    store := filled.comp hu.store
    host := W.fits_sound hhost ha' hu.host }
  exact ⟨N, are, knows, is.agree hb hs ⟨fun _ _ => rfl, same, fun _ _ => rfl, fun r s h => (by rw [is.says] at h; cases h), fun r h => (by rw [is.tells] at h; cases h)⟩ rfl rfl
    says' tells' none_⟩

/-! ## The states of two scripts -/

/-- Where an event leads in one case: the next state, how far either script runs until then, where the cells of both are, and what its unknowns are. -/
structure Turn where
  farOne : Far
  farTwo : Far
  next : Nat
  tableOne : Exact.Table
  tableTwo : Exact.Table
  values : Values

variable (W) in
/-- What comes next in a state. Either the page waits there, with either script, and `events` is all that can happen, each with its cases. Or both scripts are on their way, such as at the
beginning of a round of a loop, and run on, with the cases of that. -/
inductive Next where
  | waits (events : List (W.Event × Cases sorts Turn))
  | runs (cases : Cases sorts Turn)

variable (W) in
/-- A state of the page with each of two scripts. `unknowns` are the values that are not known there, the same for both. -/
structure Place where
  unknowns : Given sorts
  one : W.State
  two : W.State
  next : Next W

/-- Whether the terms are new to a state: their numbers are none of its unknowns', and no cell of it is there. -/
def newTo (us : Given sorts) (ts : List (Term sorts)) (a : W.State) : Bool := ts.all fun t => us.spots.all (fun u => !Nat.beq u.1 t.ref) && Nat.ble a.store.size t.ref

/-- Two things, found at the same time. -/
def sideBySide {α β : Type} (f : Unit → α) (g : Unit → β) : α × β :=
  let second := Task.spawn g
  (f (), second.get)

/-- Where a state leads: with an event where the page waits, and with none on the way. -/
def leads (ground : Exact.Ground) (far : Far) (K : Knowledge sorts) (a : W.State) : Option W.Event → Option (W.Small K a.agent)
  | some x => after ground far K a x
  | none => onward ground far K a

/-- Whether both scripts come from `a` and `b` to the next state in one case, and both log the same on the way. -/
def arrives (ground : Exact.Ground) (places : Array W.Place) (a b : W.State) (x : Option W.Event) (K : Knowledge sorts) (t : Turn) : Bool :=
  match places[t.next]?, sideBySide (fun _ => leads ground t.farOne K a x) fun _ => leads ground t.farTwo K b x with
  | some y, (some w, some v) =>
    decide (W.said w.host = W.said v.host) && lands ground t.tableOne y.unknowns t.values y.one w && lands ground t.tableTwo y.unknowns t.values y.two v
  | _, _ => false

theorem arrives_spec {ground : Exact.Ground} {places : Array W.Place} {a b : W.State} {x : Option W.Event} {K : Knowledge sorts} {t : Turn}
    (h : arrives ground places a b x K t = true) :
    ∃ y w v, places[t.next]? = some y ∧ leads ground t.farOne K a x = some w ∧ leads ground t.farTwo K b x = some v ∧ W.said w.host = W.said v.host ∧
      lands ground t.tableOne y.unknowns t.values y.one w = true ∧ lands ground t.tableTwo y.unknowns t.values y.two v = true := by
  unfold arrives at h
  split at h
  case h_2 => cases h
  next y w v hy hwv =>
  have hw : leads ground t.farOne K a x = some w := congrArg Prod.fst hwv
  have hv : leads ground t.farTwo K b x = some v := congrArg Prod.snd hwv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨y, w, v, hy, hw, hv, h.1.1, h.1.2, h.2⟩

/-- Whether something is so for all of a list, asked of each at the same time. -/
def allAtOnce {α : Type} (f : α → Bool) (xs : List α) : Bool := ((xs.map fun x => Task.spawn fun _ => f x).map Task.get).all id

theorem allAtOnce_eq {α : Type} (f : α → Bool) (xs : List α) : allAtOnce f xs = xs.all f := by
  unfold allAtOnce
  rw [List.map_map, List.all_map]
  rfl

/-- Whether both scripts come to a state of the list in each case. -/
def eachArrives (ground : Exact.Ground) (places : Array W.Place) (x : W.Place) (e : Option W.Event) (cases : Cases sorts Turn) : Bool :=
  newTo x.unknowns cases.terms x.one && newTo x.unknowns cases.terms x.two && cases.check (M := Page.M p) (arrives ground places x.one x.two e) (knownIn p x.unknowns)

/-- Whether both copies of a state are whole, and all that can come next leads to a state of the list. Where the page waits, one has to see the same in both, and nothing else can happen. -/
def turns (ground : Exact.Ground) (places : Array W.Place) (x : W.Place) : Bool :=
  let K := knownIn p x.unknowns
  above p ground x.unknowns && x.one.closed ground K && x.two.closed ground K && (W.said x.one.host).isEmpty && (W.said x.two.host).isEmpty && match x.next with
  | .waits events =>
    let happening := events.map (·.1)
    (match W.sight K x.one.store x.one.host, W.sight K x.two.store x.two.host with | some s, some t => decide (s = t) | _, _ => false) &&
      covers K x.one happening && covers K x.two happening && allAtOnce (fun (e, cases) => eachArrives ground places x (some e) cases) events
  | .runs cases => eachArrives ground places x none cases

/-- The values of the terms come beside what a state has. -/
theorem goTo_agree {ground : Exact.Ground} {us : Given sorts} (ha : above p ground us = true) {cs : Cases sorts Turn} {a : W.State} (hn : newTo us cs.terms a = true) (F : Filling sorts)
    (K : Knowledge sorts) : Agree (knownIn p us) a.store.size F (cs.goTo (M := Page.M p) F K).filling where
  addr r _ := congrFun (Cases.goTo_addr (M := Page.M p) cs F K).symm r
  sym r hr := by
    have hu : (cs.goTo (M := Page.M p) F K).filling.unknown r = F.unknown r := Cases.goTo_unknown (M := Page.M p) cs F K fun t ht e => by
      have h := List.all_eq_true.1 hn t ht
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      rcases hr with hr | hr
      · obtain ⟨u, hm, h₁, -⟩ := ((Given.known_lists (M := Page.M p) ha).shape r).1 hr
        have h₂ := List.all_eq_true.1 h.1 u hm
        rw [h₁, e] at h₂
        simp at h₂
      · have h₂ : (a.store.size : Nat) ≤ t.ref := h.2
        have h₃ : (r : Nat) = t.ref := e
        exact absurd hr (Nat.not_lt.2 (h₃ ▸ h₂))
    have ha : (cs.goTo (M := Page.M p) F K).filling.addr r = F.addr r := congrFun (Cases.goTo_addr (M := Page.M p) cs F K) r
    cases h : F.unknown r with
    | some w => exact (F.val_sym_unknown h).trans (Filling.val_sym_unknown _ (hu.trans h)).symm
    | none => exact (F.val_sym h).trans ((congrArg Val.sym ha.symm).trans (Filling.val_sym _ (hu.trans h)).symm)
  marks r hr := (Cases.goTo_marks (M := Page.M p) cs F K fun t ht e => by
    have h := List.all_eq_true.1 hn t ht
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    cases hk : (knownIn p us).marks r with
    | unused => rw [hk] at hr; cases hr
    | anything =>
      rw [hk] at hr
      have hr : (r : Nat) < a.store.size := Nat.blt_eq.mp hr
      exact absurd hr (Nat.not_lt.2 (e ▸ h.2))
    | integer l m =>
      obtain ⟨u, hm, h₁, -⟩ := (Given.known_lists (M := Page.M p) ha).marks r (show ((knownIn p us).marks r).isKnown = true by rw [hk]; rfl)
      have h₂ := List.all_eq_true.1 h.1 u hm
      rw [h₁, e] at h₂
      simp at h₂).symm
  unsaid r s h := by rw [Cases.goTo_unsaid (M := Page.M p) cs F K]; exact h
  secret r h := by rw [Cases.goTo_secret (M := Page.M p) cs F K]; exact h

/-- No term is a cell of the ground. -/
theorem goTo_ground {ground : Exact.Ground} {us : Given sorts} {cs : Cases sorts Turn} {a : W.State} {F : Filling sorts} {K : Knowledge sorts}
    (hn : newTo us cs.terms a = true) (hs : ground.store.size ≤ a.store.size) (hF : ∀ r : Nat, r < ground.store.size → F.unknown r = none) (r : Nat) (hr : r < ground.store.size) :
    (cs.goTo (M := Page.M p) F K).filling.unknown r = none :=
  (Cases.goTo_unknown (M := Page.M p) cs F K fun t ht e => by
    have h := List.all_eq_true.1 hn t ht
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    have h₁ : (a.store.size : Nat) ≤ t.ref := h.2
    have h₂ : (r : Nat) = t.ref := e
    omega).trans (hF r hr)

/-- Two pages in the same state of a list, with the same values for its unknowns, which have logged the same. -/
def Both (places : Array W.Place) (c d : W.Conf) : Prop :=
  ∃ (i : Nat) (x : W.Place) (es : List Entry) (xs : Values), places[i]? = some x ∧ Placed x.unknowns es xs x.one c ∧ Placed x.unknowns es xs x.two d

section
variable {ground : Exact.Ground} {places : Array W.Place}

/-- What a state of the list has to be for the check. -/
theorem turns_whole {x : W.Place} (hx : turns ground places x = true) : above p ground x.unknowns = true ∧ x.one.closed ground (knownIn p x.unknowns) = true ∧
    x.two.closed ground (knownIn p x.unknowns) = true ∧ W.said x.one.host = [] ∧ W.said x.two.host = [] := by
  simp only [turns, Bool.and_eq_true, List.isEmpty_iff] at hx
  exact ⟨hx.1.1.1.1.1, hx.1.1.1.1.2, hx.1.1.1.2, hx.1.1.2, hx.1.2⟩

/-- Where both scripts come from a state to the next one, two pages in this state come to the next one, too, wherever the values of their unknowns lead. `go₁` and `go₂` say of each script
where a page comes to when a run with unknowns does, and `To` how it gets there. -/
theorem eachArrives_sound (h : ∀ (i : Nat) (x : W.Place), places[i]? = some x → turns ground places x = true) {x : W.Place} (hx : turns ground places x = true) {o : Option W.Event}
    {cases : Cases sorts Turn} (here : eachArrives ground places x o cases = true) {es : List Entry} {xs : Values} {c d : W.Conf}
    {F₁ F₂ : Filling sorts} (hF₁ : x.unknowns.Are xs F₁) (knows₁ : Filling.Knows (M := Page.M p) F₁ (knownIn p x.unknowns)) (is₁ : Is es F₁ x.one c)
    (hF₂ : x.unknowns.Are xs F₂) (knows₂ : Filling.Knows (M := Page.M p) F₂ (knownIn p x.unknowns)) (is₂ : Is es F₂ x.two d)
    {To₁ To₂ : W.Conf → Prop}
    (go₁ : ∀ {K : Knowledge sorts} {F : Filling sorts} {far : Far} {w : W.Small K x.one.agent}, Is es F x.one c → Filling.Knows (M := Page.M p) F K → Knowledge.Closed (M := Page.M p) K →
      leads ground far K x.one o = some w →
      ∃ w' G, To₁ w' ∧ (F.Moved G ∧ (∀ r s, G.unsaid r s = false) ∧ (∀ r, G.secret r = false) ∧ ∀ r, G.fixed r = false) ∧ Filling.Knows (M := Page.M p) G K ∧
        Under (M := Page.M p) (H := W.host K x.one.agent) (H' := W.page.H) G (Exact.Filled G) (W.Beside es x.one.agent G) w w')
    (go₂ : ∀ {K : Knowledge sorts} {F : Filling sorts} {far : Far} {w : W.Small K x.two.agent}, Is es F x.two d → Filling.Knows (M := Page.M p) F K → Knowledge.Closed (M := Page.M p) K →
      leads ground far K x.two o = some w →
      ∃ w' G, To₂ w' ∧ (F.Moved G ∧ (∀ r s, G.unsaid r s = false) ∧ (∀ r, G.secret r = false) ∧ ∀ r, G.fixed r = false) ∧ Filling.Knows (M := Page.M p) G K ∧
        Under (M := Page.M p) (H := W.host K x.two.agent) (H' := W.page.H) G (Exact.Filled G) (W.Beside es x.two.agent G) w w') :
    ∃ w v, To₁ w ∧ To₂ v ∧ Both places w v := by
  obtain ⟨above_, closed₁, closed₂, silent₁, silent₂⟩ := turns_whole hx
  have free : Knowledge.Closed (M := Page.M p) (knownIn p x.unknowns) := (Given.known_lists (M := Page.M p) above_).closed
  obtain ⟨hu, hm⟩ := Given.Are.same (M := Page.M p) above_ hF₁ hF₂
  simp only [eachArrives, Bool.and_eq_true] at here
  obtain ⟨⟨new₁, new₂⟩, hcheck⟩ := here
  -- the values of the unknowns lead both to the same leaf
  obtain ⟨k₁, closed, hleaf⟩ := Cases.goTo_sound (M := Page.M p) knows₁ is₁.both free hcheck
  obtain ⟨k₂, -, -⟩ := Cases.goTo_sound (M := Page.M p) knows₂ is₂.both free hcheck
  obtain ⟨-, hknown, hunknown, hmarks⟩ := Cases.goTo_alike (M := Page.M p) knows₁ is₁.both free hcheck hu hm
  have ground₁ := goTo_ground (K := knownIn p x.unknowns) new₁ (State.closed_size closed₁) (hF₁.symbols ▸ above_spec above_ xs)
  have ground₂ := goTo_ground (K := knownIn p x.unknowns) new₂ (State.closed_size closed₂) (hF₂.symbols ▸ above_spec above_ xs)
  rw [← hknown] at k₂
  have at₁ := is₁.agree closed₁ silent₁ (goTo_agree above_ new₁ F₁ (knownIn p x.unknowns)) (Cases.goTo_addr (M := Page.M p) cases F₁ _).symm
    (Cases.goTo_both (M := Page.M p) cases F₁ _ is₁.both) (fun r s => (congrFun (congrFun (Cases.goTo_unsaid (M := Page.M p) cases F₁ _) r) s).trans (is₁.says r s))
    (fun r => (congrFun (Cases.goTo_secret (M := Page.M p) cases F₁ _) r).trans (is₁.tells r)) fun r => (congrFun (Cases.goTo_fixed (M := Page.M p) cases F₁ _) r).trans (is₁.free r)
  have at₂ := is₂.agree closed₂ silent₂ (goTo_agree above_ new₂ F₂ (knownIn p x.unknowns)) (Cases.goTo_addr (M := Page.M p) cases F₂ _).symm
    (Cases.goTo_both (M := Page.M p) cases F₂ _ is₂.both) (fun r s => (congrFun (congrFun (Cases.goTo_unsaid (M := Page.M p) cases F₂ _) r) s).trans (is₂.says r s))
    (fun r => (congrFun (Cases.goTo_secret (M := Page.M p) cases F₂ _) r).trans (is₂.tells r)) fun r => (congrFun (Cases.goTo_fixed (M := Page.M p) cases F₂ _) r).trans (is₂.free r)
  generalize (cases.goTo (M := Page.M p) F₁ (knownIn p x.unknowns)).known = K at k₁ k₂ closed hleaf hmarks
  generalize (cases.goTo (M := Page.M p) F₁ (knownIn p x.unknowns)).leaf = turn at hleaf
  obtain ⟨y, w₁, v₁, hy, hw₁, hv₁, said, lands₁, lands₂⟩ := arrives_spec hleaf
  obtain ⟨w', G₁, to₁, ⟨hG₁, says₁, tells₁, free₁⟩, hGK₁, under₁⟩ := go₁ at₁ k₁ closed hw₁
  obtain ⟨v', G₂, to₂, ⟨hG₂, says₂, tells₂, free₂⟩, hGK₂, under₂⟩ := go₂ at₂ k₂ closed hv₁
  obtain ⟨above', closed₁', closed₂', silent₁', silent₂'⟩ := turns_whole (h _ _ hy)
  have hG : G₁.unknown = G₂.unknown := hG₁.unknown.trans (hunknown.trans hG₂.unknown.symm)
  have hGm (r : Nat) (hr : (K.marks r).isKnown = true) : G₁.marks r = G₂.marks r := by rw [hG₁.marks, hG₂.marks]; exact hmarks r hr
  obtain ⟨H, are, knows, is⟩ := lands_sound lands₂ closed₂' above' silent₂' hGK₂ (hG₂.unknown ▸ ground₂) says₂ tells₂ free₂ under₂
  rw [← said, ← hG] at is
  exact ⟨w', v', to₁, to₂, _, y, _, _, hy, lands_sound lands₁ closed₁' above' silent₁' hGK₁ (hG₁.unknown ▸ ground₁) says₁ tells₁ free₁ under₁, H, lands_same lands₁ hGK₁ hG hGm are, knows, is⟩

/-- spec 030 FR13, spec 028 DEC-4: two pages that are in the same state have logged the same. Where the page waits, both show the same, and each event leads both to the same state, or can
happen in neither. On the way, both come to the same state again. -/
theorem turns_sound (h : ∀ (i : Nat) (x : W.Place), places[i]? = some x → turns ground places x = true) : W.page.Rounds (Both places) := by
  rintro c d ⟨i, x, es, xs, hi, ⟨F₁, hF₁, knows₁, is₁⟩, ⟨F₂, hF₂, knows₂, is₂⟩⟩
  have hx := h i x hi
  obtain ⟨above_, closed₁, closed₂, silent₁, silent₂⟩ := turns_whole hx
  have next := hx
  simp only [turns, Bool.and_eq_true] at next
  replace next := next.2
  refine ⟨(W.only.shows (W.logged is₁.host silent₁)).trans (W.only.shows (W.logged is₂.host silent₂)).symm, ?_⟩
  split at next
  · next events _ =>
    simp only [Bool.and_eq_true, allAtOnce_eq] at next
    obtain ⟨⟨⟨seen, covers₁⟩, covers₂⟩, each⟩ := next
    have hu := hF₁.symbols.trans hF₂.symbols.symm
    obtain ⟨f, hf, no₁⟩ := is₁.covered knows₁ covers₁
    obtain ⟨g, hg, no₂⟩ := is₂.covered knows₂ covers₂
    refine .inl ⟨f, g, hf, hg, ?_, fun ch => ?_⟩
    · split at seen
      · next s t hs ht =>
        obtain rfl := of_decide_eq_true seen
        rw [W.shown knows₁ is₁.store is₁.host silent₁ hs, W.shown knows₂ is₂.store is₂.host silent₂ ht, hu]
      · cases seen
    · obtain ⟨e, he⟩ := W.total ch
      by_cases hm : e ∈ events.map (·.1)
      · obtain ⟨⟨e, cases⟩, listed, rfl⟩ := List.mem_map.1 hm
        obtain ⟨w, v, ⟨c', hc', hw⟩, ⟨d', hd', hv⟩, both⟩ := eachArrives_sound h hx (List.all_eq_true.1 each _ listed) hF₁ knows₁ is₁ hF₂ knows₂ is₂
          (To₁ := fun w => ∃ c', f ch = some c' ∧ Comes W.page.P W.page.H c' w) (To₂ := fun v => ∃ d', g ch = some d' ∧ Comes W.page.P W.page.H d' v)
          (fun is hK closed hw => by
            obtain ⟨f', c', w', G, hf', hc', hcw, hG, hGK, under⟩ := is.goes hK closed hw (he _)
            obtain rfl : f = f' := by rw [hf] at hf'; cases hf'; rfl
            exact ⟨w', G, ⟨c', hc', hcw⟩, hG, hGK, under⟩)
          (fun is hK closed hw => by
            obtain ⟨g', d', v', G, hg', hd', hdv, hG, hGK, under⟩ := is.goes hK closed hw (he _)
            obtain rfl : g = g' := by rw [hg] at hg'; cases hg'; rfl
            exact ⟨v', G, ⟨d', hd', hdv⟩, hG, hGK, under⟩)
        exact .inr ⟨c', d', w, v, hc', hd', hw, hv, both⟩
      · exact .inl ⟨no₁ ch e (he _) hm, no₂ ch e (he _) hm⟩
  · next cases _ =>
    obtain ⟨w, v, ⟨n, hw⟩, ⟨m, hv⟩, both⟩ := eachArrives_sound h hx next hF₁ knows₁ is₁ hF₂ knows₂ is₂ (To₁ := fun w => ∃ n, ComesIn W.page.P W.page.H (n + 1) c w)
      (To₂ := fun v => ∃ m, ComesIn W.page.P W.page.H (m + 1) d v)
      (fun is hK closed hw => by obtain ⟨n, w', G, hw', hG, hGK, under⟩ := is.goesOn hK closed hw; exact ⟨w', G, ⟨n, hw'⟩, hG, hGK, under⟩)
      (fun is hK closed hw => by obtain ⟨n, w', G, hw', hG, hGK, under⟩ := is.goesOn hK closed hw; exact ⟨w', G, ⟨n, hw'⟩, hG, hGK, under⟩)
    exact .inr ⟨n, m, w, v, hw, hv, both⟩

end

/-! ## The first state -/

/-- What the page has logged, if it waits in the state `a` with `xs` for its unknowns. The cells of the ground are where `P` says, and its other cells where the table says. -/
def starts {ground : Exact.Ground} (P : ground.Place) (t : Exact.Table) (us : Given sorts) (xs : Values) (a : W.State) (c : W.Conf) : Option (List Entry) :=
  let τ : EcmaEngine.Store := c.store
  let frames : List (Frame sorts) := c.frames
  if h : t.goesBack (τ.size - P.store.size) = true then
    let F := P.fill t τ.size h (us.symbols xs) (us.marks xs)
    match above p ground us && decide (a.store.size = ground.store.size + t.to.size) && P.fits F a.store τ && decide (frames = a.frames.map F.frame) &&
        decide (c.context = a.context.map F.addr) && decide (c.agent = F.addr a.agent) && Given.arrives (M := Page.M p) us Knowledge.nothing F with
    | true => W.begins a.agent F a.host c.host c.steps
    | false => none
  else none

theorem starts_sound {ground : Exact.Ground} {P : ground.Place} {t : Exact.Table} {us : Given sorts} {xs : Values} {a : W.State} {c : W.Conf} {es : List Entry}
    (h : starts P t us xs a c = some es) : Placed us es xs a c := by
  unfold starts at h
  simp only at h
  split at h
  case isFalse => cases h
  next hb =>
  split at h
  case h_2 => cases h
  next hc =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hu, hs⟩, hf⟩, hr⟩, hx⟩, ha⟩, hv⟩ := hc
  exact ⟨P.fill t _ hb (us.symbols xs) (us.marks xs), ⟨rfl, fun _ _ _ => rfl⟩, (Given.arrives_here (M := Page.M p) hv).knows hu (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl),
    { both := rfl, says := fun _ _ => rfl, tells := fun _ => rfl, free := fun _ => rfl, frames := hr, context := hx, agent := ha, store := Exact.Ground.Place.fits_sound (above_spec hu xs) hs hb hf, host := W.begins_sound h }⟩

/-! ## The check -/

variable (W) in
/-- What shows that two scripts behave the same: the states of the page with either, which of them comes first, where its own cells are then, and what its unknowns are then. -/
structure Certificate where
  places : Array W.Place
  first : Nat
  tableOne : Exact.Table
  tableTwo : Exact.Table
  values : Values

/-- A run that needs a choice and has none has come to where it waits. -/
theorem comes_of_needs {M : Model} {P : Machine.Program} {H : HostOps M} : ∀ {k : Nat} {c w : Config M H}, run k P H c [] = .needsChoice w → Comes P H c w
  | 0, _, _, h => by cases h
  | k + 1, c, w, h => by
    unfold run at h
    split at h
    · next hc => exact .next hc (comes_of_needs h)
    · next hc => cases h; rw [needs_config hc]; exact .here
    · cases h
    · cases h

variable (W) in
/-- Where a page first waits for its visitor, if its log is in order where it begins. Here every step counts, also one without a proof. Nearly all steps of a large script look for mistakes in its text before it runs, and lean-web's `run` takes each walk over the
tree of the text in one go (`Machine.run_eq`). -/
def comesTo (budget : Nat) (c : W.Conf) : Option W.Conf := match (logged? (W.ledger c.host) c.steps).isSome, run budget W.page.P W.page.H c [] with
  | true, .needsChoice w => some w
  | _, _ => none

theorem comesTo_sound {n : Nat} {c w : W.Conf} (h : W.comesTo n c = some w) : InOrder W.ledger c ∧ Comes W.page.P W.page.H c w := by
  unfold comesTo at h
  split at h
  · next hl h' =>
    cases h
    obtain ⟨es, hes⟩ := Option.isSome_iff_exists.1 hl
    exact ⟨⟨es, logged?_spec hes⟩, comes_of_needs h'⟩
  · cases h

variable (W) in
/-- Whether two pages that wait are in the first state and have logged the same, and each state leads to a state. `P` says where the cells are that all states have. -/
def verify {ground : Exact.Ground} (P : ground.Place) (w v : W.Conf) (cert : W.Certificate) : Bool :=
  match cert.places[cert.first]? with
  | some x => match starts P cert.tableOne x.unknowns cert.values x.one w, starts P cert.tableTwo x.unknowns cert.values x.two v with
    | some es, some es' => decide (es = es') && allAtOnce (turns ground cert.places) cert.places.toList
    | _, _ => false
  | none => false

/-- spec 010 FR7, spec 030 FR13: two pages can stand for each other when a certificate fits where they wait for the first time, whatever the visitor does then and however often. -/
theorem verify_sound {ground : Exact.Ground} {P : ground.Place} {c d w v : W.Conf} {cert : W.Certificate} (hw : InOrder W.ledger c ∧ Comes W.page.P W.page.H c w)
    (hv : InOrder W.ledger d ∧ Comes W.page.P W.page.H d v) (h : W.verify P w v cert = true) : W.page.Interchangeable c d := by
  unfold verify at h
  split at h
  case h_2 => cases h
  next x hx =>
  split at h
  case h_2 => cases h
  next es es' h₁ h₂ =>
  rw [Bool.and_eq_true, decide_eq_true_eq, allAtOnce_eq, List.all_eq_true] at h
  obtain ⟨rfl, all⟩ := h
  exact (turns_sound fun i y hy => all y (Array.mem_toList_iff.2 (Array.mem_of_getElem? hy))).interchangeable W.only.grows
    ⟨hw.1, hv.1, w, v, hw.2, hv.2, _, x, es, cert.values, hx, starts_sound h₁, starts_sound h₂⟩

end Watch

end Facts
