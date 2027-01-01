import EcmaEngine.Returns
import Facts.Cases
import Facts.Follow
import Facts.Table
import Facts.Zones
import Facts.Pages.Logged
import Facts.Pages.Page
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
abbrev Values := List (LanguageValue sorts)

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
/-- What is known in a state: the shapes of its unknowns. -/
def knownIn (us : List (Nat × Shape)) : Knowledge sorts := Knowledge.free (M := Page.M p) us

variable (p) in
/-- What the unknowns of a state are. -/
def unknowns (us : List (Nat × Shape)) (xs : Values) : Unknowns := unknownOf (M := Page.M p) us xs

/-- Whether no cell of the ground is one of the unknowns. -/
def above (ground : Exact.Ground) (us : List (Nat × Shape)) : Bool := us.all fun u => Nat.ble ground.store.size u.1

theorem above_spec {ground : Exact.Ground} : ∀ {us : List (Nat × Shape)}, above ground us = true → ∀ (xs : Values) (r : Nat), r < ground.store.size → unknowns p us xs r = none
  | [], _, _, _, _ => rfl
  | _ :: _, _, [], _, _ => rfl
  | u :: us, h, x :: xs, r, hr => by
    simp only [above, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at h
    show (match Nat.beq u.1 r with | true => some x | false => unknowns p us xs r) = none
    cases hu : Nat.beq u.1 r with
    | true => have := Nat.eq_of_beq_eq_true hu; omega
    | false => exact above_spec h.2 xs r hr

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
structure Placed (us : List (Nat × Shape)) (es : List Entry) (xs : Values) (a : W.State) (c : W.Conf) : Prop where
  fit : Fit (M := Page.M p) us xs
  is : ∃ F : Filling sorts, F.unknown = unknowns p us xs ∧ Is es F a c

/-! ## What happens in a state -/

/-- Whether the page waits in a state, and nothing can happen there but these events. -/
def covers (K : Knowledge sorts) (a : W.State) (xs : List W.Event) : Bool :=
  match Knowledge.step (M := Page.M p) K W.page.P (W.host K a.agent) (a.small K), Knowledge.calls (M := Page.M p) K W.page.P (a.small K) with
  | .needs _ _, some (alg, args, σ) => (W.events alg args σ a.host).all fun x => decide (x ∈ xs)
  | _, _ => false

/-- Where an event leads, with all that follows, until the page waits again. -/
def after (ground : Exact.Ground) (budget : Nat) (K : Knowledge sorts) (a : W.State) (x : W.Event) : Option (W.Small K a.agent) :=
  match Knowledge.step (M := Page.M p) K W.page.P (W.host K a.agent) (a.small K) with
  | .needs _ f => match f x with
    | some c => Exact.follow (answers := Intl.Zones.answers p) K (Knowledge.call (M := Page.M p) K Summary.all W.page.P) W.page.P (W.inside K a.agent) budget ground.store c
    | none => none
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

/-- An event leads any page in the state `a` to a page that is what the run with unknowns gives, with values in their place. -/
theorem Is.goes (hK : Knowledge.Closed (M := Page.M p) K) {ground : Exact.Ground} {budget : Nat} {x : W.Event} {w : W.Small K a.agent} (ha : after ground budget K a x = some w)
    {ch : W.page.H.Choice} (hx : W.isEvent F.unknown ch x) :
    ∃ f c' w' G, step W.page.P W.page.H c = .needs c f ∧ f ch = some c' ∧ Comes W.page.P W.page.H c' w' ∧ (G.unknown = F.unknown ∧ (∀ r s, G.unsaid r s = false) ∧ (∀ r, G.secret r = false) ∧ ∀ r, G.fixed r = false) ∧
      Filling.Knows (M := Page.M p) G K ∧
      Under (M := Page.M p) (H := W.host K a.agent) (H' := W.page.H) G (Exact.Filled G) (W.Beside es a.agent G) w w' := by
  have says := h.says
  have tells := h.tells
  have free := h.free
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
    obtain ⟨w', G, hw', hG, hGK, hu', -⟩ := Exact.follow_marks (answers := Intl.Zones.answers p) (to := fun F _ _ => W.isEvent F.unknown) (HR := W.Beside es a.agent) (.refl _)
      (Exact.call_skips (answers := Intl.Zones.answers p) (H := W.host K a.agent) (H' := W.page.H) (host := W.inside K a.agent) (HR := W.Beside es a.agent) W.right (W.lasts es a.agent) (fun hA hu hi h => W.agrees hA (.inl hu) hi h) hK) (W.lasts es a.agent) hK (fun F hF nb => W.goes hF nb es a.agent) ha (ground.within K) hF h.both hu
    exact ⟨f', d, w', G, hf', hd, hw', ⟨hG.unknown, fun r s => by rw [hG.unsaid]; exact says r s, fun r => by rw [hG.secret]; exact tells r, fun r => (hG.fixed r).trans (free r)⟩, hGK, hu'⟩

end

/-! ## The next state -/

/-- Whether an event led to the state `b`, with its own cells where the table says and `ys` for its unknowns. The cells of the ground are where they were. -/
def lands (ground : Exact.Ground) {K : Knowledge sorts} {agent : Ref} (t : Exact.Table) (us : List (Nat × Shape)) (ys : Values) (b : W.State) (w : W.Small K agent) : Bool :=
  let τ : EcmaEngine.Store := w.store
  let frames : List (Frame sorts) := w.frames
  if h : t.goesBack (τ.size - ground.itself.store.size) = true then
    let F := ground.itself.fill t τ.size h (unknowns p us ys)
    decide (b.store.size = ground.store.size + t.to.size) && ground.itself.fits F b.store τ && decide (frames = b.frames.map F.frame) &&
      decide (w.context = b.context.map F.addr) && decide (w.agent = F.addr b.agent) && decide (F.addr b.agent = agent) && W.fits F b.host w.host &&
      Knowledge.valuesFit (M := Page.M p) K us ys && (List.range t.to.size).all fun i => (K.shape (F.addr (ground.store.size + i))).isNone
  else false

theorem lands_sound {ground : Exact.Ground} {K : Knowledge sorts} {agent : Ref} {t : Exact.Table} {us : List (Nat × Shape)} {ys : Values} {b : W.State} {w : W.Small K agent}
    (h : lands ground t us ys b w = true) (hb : b.closed ground (knownIn p us) = true) (ha : above ground us = true) (hs : W.said b.host = []) {G : Filling sorts}
    (hG : Filling.Knows (M := Page.M p) G K) (hground : ∀ r : Nat, r < ground.store.size → G.unknown r = none) (says : ∀ r s, G.unsaid r s = false)
    (tells : ∀ r, G.secret r = false) (free : ∀ r, G.fixed r = false) {es : List Entry} {w' : W.Conf}
    (hu : Under (M := Page.M p) (H := W.host K agent) (H' := W.page.H) G (Exact.Filled G) (W.Beside es agent G) w w') :
    Placed us (es ++ (W.said w.host).map (Said.entry (M := Page.M p) G.unknown)) (ys.map G.lang) b w' := by
  unfold lands at h
  simp only at h
  split at h
  case isFalse => cases h
  next hback =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsize, hf⟩, hr⟩, hx⟩, hagent⟩, ha'⟩, hhost⟩, hv⟩, hno⟩ := h
  have fit := valuesFit_sound (M := Page.M p) hG hv
  refine ⟨fit, ?_⟩
  generalize hF : ground.itself.fill t _ hback (unknowns p us ys) = F at hf hr hx hagent ha' hhost hno
  have hFu : F.unknown = unknowns p us ys := by rw [← hF]; rfl
  have filled : Exact.Filled F b.store w.store := by subst hF; exact Exact.Ground.Place.fits_sound (above_spec ha ys) hsize hback hf
  have still (r : Nat) (h : r < ground.store.size) : F.addr r = r := by rw [← hF]; exact ground.itself.addr_ground t _ h
  -- the same addresses, and for the unknowns of the state what they are
  let N : Filling sorts := {
    addr := (G.comp F).addr
    shared := (G.comp F).shared
    stays := (G.comp F).stays
    addr_inj := (G.comp F).addr_inj
    unknown := unknowns p us (ys.map G.lang)
    marks := (G.comp F).marks }
  have none_ : ∀ r, (G.comp F).fixed r = false := fun r => by rw [Filling.comp_fixed, free, ← hF]; rfl
  have hN : ∀ r, N.unknown r = (F.unknown r).map G.lang := fun r => by rw [hFu]; exact unknownOf_map (M := Page.M p) G.lang us ys r
  have knows : Filling.Knows (M := Page.M p) N (knownIn p us) := free_knows (M := Page.M p) rfl fit (alone := none_)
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
        rw [(G.comp F).val_sym h₁, N.val_sym h₂]
  have is : Is (es ++ (W.said w.host).map (Said.entry (M := Page.M p) G.unknown)) (G.comp F) b w' := {
    both := by rw [← hF]; rfl
    says r s := by rw [← hF]; exact says _ s
    tells r := by rw [← hF]; exact tells _
    free := none_
    frames := (hu.frames.trans (congrArg (List.map G.frame) hr)).trans ((List.map_map ..).trans (List.map_congr_left fun f _ => (Filling.comp_frame G F f).symm))
    context := (hu.context.trans (congrArg (List.map G.addr) hx)).trans (List.map_map ..)
    agent := hu.agent.trans (congrArg G.addr hagent)
    store := filled.comp hu.store
    host := W.fits_sound hhost ha' hu.host }
  exact ⟨N, rfl, is.agree hb hs ⟨fun _ _ => rfl, same, fun _ _ => rfl, fun r s h => (by rw [is.says] at h; cases h), fun r h => (by rw [is.tells] at h; cases h)⟩ rfl rfl
    (fun _ _ => rfl) (fun _ => rfl) none_⟩

/-! ## The states of two scripts -/

/-- Where an event leads in one case: the next state, where the cells of both scripts are then, and what its unknowns are. -/
structure Turn where
  next : Nat
  tableOne : Exact.Table
  tableTwo : Exact.Table
  values : Values

variable (W) in
/-- A state of the page with each of two scripts. `unknowns` are the values that are not known there, the same for both, and `events` is all that can happen, each with its cases. -/
structure Place where
  unknowns : List (Nat × Shape)
  one : W.State
  two : W.State
  events : List (W.Event × Cases sorts Turn)

/-- Whether the terms are new to a state: their Symbols are none of its unknowns, and no cell of it is there. -/
def newTo (us : List (Nat × Shape)) (ts : List (Term sorts)) (a : W.State) : Bool := ts.all fun t => us.all (fun u => !Nat.beq u.1 t.ref) && Nat.ble a.store.size t.ref

/-- Two things, found at the same time. -/
def sideBySide {α β : Type} (f : Unit → α) (g : Unit → β) : α × β :=
  let second := Task.spawn g
  (f (), second.get)

/-- Whether an event leads both scripts from `a` and `b` to the next state in one case, and both log the same on the way. -/
def arrives (ground : Exact.Ground) (budget : Nat) (places : Array W.Place) (a b : W.State) (x : W.Event) (K : Knowledge sorts) (t : Turn) : Bool :=
  match places[t.next]?, sideBySide (fun _ => after ground budget K a x) fun _ => after ground budget K b x with
  | some y, (some w, some v) =>
    decide (W.said w.host = W.said v.host) && lands ground t.tableOne y.unknowns t.values y.one w && lands ground t.tableTwo y.unknowns t.values y.two v
  | _, _ => false

theorem arrives_spec {ground : Exact.Ground} {budget : Nat} {places : Array W.Place} {a b : W.State} {x : W.Event} {K : Knowledge sorts} {t : Turn}
    (h : arrives ground budget places a b x K t = true) :
    ∃ y w v, places[t.next]? = some y ∧ after ground budget K a x = some w ∧ after ground budget K b x = some v ∧ W.said w.host = W.said v.host ∧
      lands ground t.tableOne y.unknowns t.values y.one w = true ∧ lands ground t.tableTwo y.unknowns t.values y.two v = true ∧
      Knowledge.valuesFit (M := Page.M p) K y.unknowns t.values = true := by
  unfold arrives at h
  split at h
  case h_2 => cases h
  next y w v hy hwv =>
  have hw : after ground budget K a x = some w := congrArg Prod.fst hwv
  have hv : after ground budget K b x = some v := congrArg Prod.snd hwv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨y, w, v, hy, hw, hv, h.1.1, h.1.2, h.2, ?_⟩
  have hl := h.1.2
  unfold lands at hl
  simp only at hl
  split at hl
  · simp only [Bool.and_eq_true] at hl; exact hl.1.2
  · cases hl

/-- Whether something is so for all of a list, asked of each at the same time. -/
def allAtOnce {α : Type} (f : α → Bool) (xs : List α) : Bool := ((xs.map fun x => Task.spawn fun _ => f x).map Task.get).all id

theorem allAtOnce_eq {α : Type} (f : α → Bool) (xs : List α) : allAtOnce f xs = xs.all f := by
  unfold allAtOnce
  rw [List.map_map, List.all_map]
  rfl

/-- Whether both copies of a state are whole, one sees the same in both, and all that can happen leads to a state of the list. -/
def turns (ground : Exact.Ground) (budget : Nat) (places : Array W.Place) (x : W.Place) : Bool :=
  let K := knownIn p x.unknowns
  let happening := x.events.map (·.1)
  above ground x.unknowns && x.one.closed ground K && x.two.closed ground K && (W.said x.one.host).isEmpty && (W.said x.two.host).isEmpty &&
    (match W.sight K x.one.store x.one.host, W.sight K x.two.store x.two.host with | some s, some t => decide (s = t) | _, _ => false) &&
    covers K x.one happening && covers K x.two happening &&
    allAtOnce (fun (e, cases) => newTo x.unknowns cases.terms x.one && newTo x.unknowns cases.terms x.two &&
      cases.check (M := Page.M p) (arrives ground budget places x.one x.two e) K) x.events

/-- The values of the terms come beside what a state has. -/
theorem goTo_agree {us : List (Nat × Shape)} {cs : Cases sorts Turn} {a : W.State} (hn : newTo us cs.terms a = true) (F : Filling sorts) (K : Knowledge sorts) :
    Agree (knownIn p us) a.store.size F (cs.goTo (M := Page.M p) F K).filling where
  addr r _ := congrFun (Cases.goTo_addr (M := Page.M p) cs F K).symm r
  sym r hr := by
    have hu : (cs.goTo (M := Page.M p) F K).filling.unknown r = F.unknown r := Cases.goTo_unknown (M := Page.M p) cs F K fun t ht e => by
      have h := List.all_eq_true.1 hn t ht
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      rcases hr with hr | hr
      · have hr : ((us.find? fun u => Nat.beq u.1 r).map (·.2)).isSome = true := hr
        cases hf : us.find? fun u => Nat.beq u.1 r with
        | none => rw [hf] at hr; cases hr
        | some u =>
          have h₁ := List.find?_some hf
          have h₂ := List.all_eq_true.1 h.1 u (List.mem_of_find?_eq_some hf)
          simp only [Nat.beq_eq] at h₁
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
    have hr : (r : Nat) < a.store.size := Nat.blt_eq.mp hr
    exact absurd hr (Nat.not_lt.2 (e ▸ h.2))).symm
  unsaid r s h := by rw [Cases.goTo_unsaid (M := Page.M p) cs F K]; exact h
  secret r h := by rw [Cases.goTo_secret (M := Page.M p) cs F K]; exact h

/-- No term is a cell of the ground. -/
theorem goTo_ground {ground : Exact.Ground} {us : List (Nat × Shape)} {cs : Cases sorts Turn} {a : W.State} {F : Filling sorts} {K : Knowledge sorts}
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

/-- spec 030 FR13: two pages that are in the same state show the same, and each event leads both to the same state, or can happen in neither. -/
theorem turns_sound {ground : Exact.Ground} {budget : Nat} {places : Array W.Place}
    (h : ∀ (i : Nat) (x : W.Place), places[i]? = some x → turns ground budget places x = true) :
    W.page.InStep fun c d => ∃ w v, Comes W.page.P W.page.H c w ∧ Comes W.page.P W.page.H d v ∧ Both places w v := by
  have whole {x : W.Place} (hx : turns ground budget places x = true) : above ground x.unknowns = true ∧ x.one.closed ground (knownIn p x.unknowns) = true ∧
      x.two.closed ground (knownIn p x.unknowns) = true ∧ W.said x.one.host = [] ∧ W.said x.two.host = [] := by
    simp only [turns, Bool.and_eq_true, List.isEmpty_iff] at hx
    exact ⟨hx.1.1.1.1.1.1.1.1, hx.1.1.1.1.1.1.1.2, hx.1.1.1.1.1.1.2, hx.1.1.1.1.1.2, hx.1.1.1.1.2⟩
  rintro c d ⟨w, v, hc, hd, i, x, es, xs, hi, ⟨fit, F₁, hF₁, is₁⟩, ⟨-, F₂, hF₂, is₂⟩⟩
  have hx := h i x hi
  obtain ⟨above_, closed₁, closed₂, silent₁, silent₂⟩ := whole hx
  simp only [turns, Bool.and_eq_true, allAtOnce_eq] at hx
  obtain ⟨⟨⟨⟨-, seen⟩, covers₁⟩, covers₂⟩, each⟩ := hx
  have knows₁ : Filling.Knows (M := Page.M p) F₁ (knownIn p x.unknowns) := free_knows (M := Page.M p) hF₁ fit is₁.both is₁.says is₁.free is₁.tells
  have knows₂ : Filling.Knows (M := Page.M p) F₂ (knownIn p x.unknowns) := free_knows (M := Page.M p) hF₂ fit is₂.both is₂.says is₂.free is₂.tells
  have free : Knowledge.Closed (M := Page.M p) (knownIn p x.unknowns) := free_closed _
  have hu := hF₁.trans hF₂.symm
  obtain ⟨f, hf, no₁⟩ := is₁.covered knows₁ covers₁
  obtain ⟨g, hg, no₂⟩ := is₂.covered knows₂ covers₂
  refine ⟨w, f, v, g, hc, hf, hd, hg, ?_, fun ch => ?_⟩
  · split at seen
    · next s t hs ht =>
      obtain rfl := of_decide_eq_true seen
      rw [W.shown knows₁ is₁.store is₁.host silent₁ hs, W.shown knows₂ is₂.store is₂.host silent₂ ht, hu]
    · cases seen
  · obtain ⟨e, he⟩ := W.total ch
    by_cases hm : e ∈ x.events.map (·.1)
    · obtain ⟨⟨e, cases⟩, listed, rfl⟩ := List.mem_map.1 hm
      have here := List.all_eq_true.1 each _ listed
      simp only [Bool.and_eq_true] at here
      obtain ⟨⟨new₁, new₂⟩, hcheck⟩ := here
      -- the values of the unknowns lead both to the same leaf
      obtain ⟨k₁, closed, hleaf⟩ := Cases.goTo_sound (M := Page.M p) knows₁ is₁.both free hcheck
      obtain ⟨k₂, -, -⟩ := Cases.goTo_sound (M := Page.M p) knows₂ is₂.both free hcheck
      obtain ⟨-, hknown, hunknown⟩ := Cases.goTo_same (M := Page.M p) knows₁ is₁.both free hcheck hu
      have ground₁ := goTo_ground (K := knownIn p x.unknowns) new₁ (State.closed_size closed₁) (hF₁ ▸ above_spec above_ xs)
      have ground₂ := goTo_ground (K := knownIn p x.unknowns) new₂ (State.closed_size closed₂) (hF₂ ▸ above_spec above_ xs)
      rw [← hknown] at k₂
      have at₁ := is₁.agree closed₁ silent₁ (goTo_agree new₁ F₁ (knownIn p x.unknowns)) (Cases.goTo_addr (M := Page.M p) cases F₁ _).symm
        (Cases.goTo_both (M := Page.M p) cases F₁ _ is₁.both) (fun r s => (congrFun (congrFun (Cases.goTo_unsaid (M := Page.M p) cases F₁ _) r) s).trans (is₁.says r s))
        (fun r => (congrFun (Cases.goTo_secret (M := Page.M p) cases F₁ _) r).trans (is₁.tells r)) fun r => (congrFun (Cases.goTo_fixed (M := Page.M p) cases F₁ _) r).trans (is₁.free r)
      have at₂ := is₂.agree closed₂ silent₂ (goTo_agree new₂ F₂ (knownIn p x.unknowns)) (Cases.goTo_addr (M := Page.M p) cases F₂ _).symm
        (Cases.goTo_both (M := Page.M p) cases F₂ _ is₂.both) (fun r s => (congrFun (congrFun (Cases.goTo_unsaid (M := Page.M p) cases F₂ _) r) s).trans (is₂.says r s))
        (fun r => (congrFun (Cases.goTo_secret (M := Page.M p) cases F₂ _) r).trans (is₂.tells r)) fun r => (congrFun (Cases.goTo_fixed (M := Page.M p) cases F₂ _) r).trans (is₂.free r)
      generalize (cases.goTo (M := Page.M p) F₁ (knownIn p x.unknowns)).known = K at k₁ k₂ closed hleaf
      generalize (cases.goTo (M := Page.M p) F₁ (knownIn p x.unknowns)).leaf = turn at hleaf
      obtain ⟨y, w₁, v₁, hy, hw₁, hv₁, said, lands₁, lands₂, hv⟩ := arrives_spec hleaf
      obtain ⟨f', c', w', G₁, hf', hc', hcw, ⟨hG₁, says₁, tells₁, free₁⟩, hGK₁, under₁⟩ := at₁.goes k₁ closed hw₁ (he _)
      obtain ⟨g', d', v', G₂, hg', hd', hdv, ⟨hG₂, says₂, tells₂, free₂⟩, hGK₂, under₂⟩ := at₂.goes k₂ closed hv₁ (he _)
      obtain rfl : f = f' := by rw [hf] at hf'; cases hf'; rfl
      obtain rfl : g = g' := by rw [hg] at hg'; cases hg'; rfl
      obtain ⟨above', closed₁', closed₂', silent₁', silent₂'⟩ := whole (h _ _ hy)
      have hG : G₁.unknown = G₂.unknown := hG₁.trans (hunknown.trans hG₂.symm)
      have hvalues := values_same (M := Page.M p) hGK₁ hG hv
      have p₂ := lands_sound lands₂ closed₂' above' silent₂' hGK₂ (hG₂ ▸ ground₂) says₂ tells₂ free₂ under₂
      rw [← said, ← hG] at p₂
      exact .inr ⟨c', d', hc', hd', w', v', hcw, hdv, _, y, _, _, hy, lands_sound lands₁ closed₁' above' silent₁' hGK₁ (hG₁ ▸ ground₁) says₁ tells₁ free₁ under₁, Eq.symm hvalues ▸ p₂⟩
    · exact .inl ⟨no₁ ch e (he _) hm, no₂ ch e (he _) hm⟩

/-! ## The first state -/

/-- What the page has logged, if it waits in the state `a` with `xs` for its unknowns. The cells of the ground are where `P` says, and its other cells where the table says. -/
def starts {ground : Exact.Ground} (P : ground.Place) (t : Exact.Table) (us : List (Nat × Shape)) (xs : Values) (a : W.State) (c : W.Conf) : Option (List Entry) :=
  let τ : EcmaEngine.Store := c.store
  let frames : List (Frame sorts) := c.frames
  if h : t.goesBack (τ.size - P.store.size) = true then
    let F := P.fill t τ.size h (unknowns p us xs)
    match above ground us && decide (a.store.size = ground.store.size + t.to.size) && P.fits F a.store τ && decide (frames = a.frames.map F.frame) &&
        decide (c.context = a.context.map F.addr) && decide (c.agent = F.addr a.agent) && Knowledge.valuesFit (M := Page.M p) Knowledge.nothing us xs with
    | true => W.begins a.agent F a.host c.host c.steps
    | false => none
  else none

theorem starts_sound {ground : Exact.Ground} {P : ground.Place} {t : Exact.Table} {us : List (Nat × Shape)} {xs : Values} {a : W.State} {c : W.Conf} {es : List Entry}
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
  exact ⟨valuesFit_nothing (M := Page.M p) hv, P.fill t _ hb (unknowns p us xs), rfl,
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
/-- Where a page first waits for its visitor. Here every step counts, also one without a proof. Nearly all steps of a large script look for mistakes in its text before it runs, and lean-web's `run` takes each walk over the
tree of the text in one go (`Machine.run_eq`). -/
def comesTo (budget : Nat) (c : W.Conf) : Option W.Conf := match run budget W.page.P W.page.H c [] with
  | .needsChoice w => some w
  | _ => none

theorem comesTo_sound {n : Nat} {c w : W.Conf} (h : W.comesTo n c = some w) : Comes W.page.P W.page.H c w := by
  unfold comesTo at h
  split at h
  · next h' => cases h; exact comes_of_needs h'
  · cases h

variable (W) in
/-- Whether two pages that wait are in the first state and have logged the same, and each event leads from a state to a state. `P` says where the cells are that all states have. -/
def verify {ground : Exact.Ground} (P : ground.Place) (budget : Nat) (w v : W.Conf) (cert : W.Certificate) : Bool :=
  match cert.places[cert.first]? with
  | some x => match starts P cert.tableOne x.unknowns cert.values x.one w, starts P cert.tableTwo x.unknowns cert.values x.two v with
    | some es, some es' => decide (es = es') && allAtOnce (turns ground budget cert.places) cert.places.toList
    | _, _ => false
  | none => false

/-- spec 010 FR7, spec 030 FR13: two pages can stand for each other when a certificate fits where they wait for the first time, whatever the visitor does then and however often. -/
theorem verify_sound {ground : Exact.Ground} {P : ground.Place} {budget : Nat} {c d w v : W.Conf} {cert : W.Certificate} (hw : Comes W.page.P W.page.H c w)
    (hv : Comes W.page.P W.page.H d v) (h : W.verify P budget w v cert = true) : W.page.Interchangeable c d := by
  unfold verify at h
  split at h
  case h_2 => cases h
  next x hx =>
  split at h
  case h_2 => cases h
  next es es' h₁ h₂ =>
  rw [Bool.and_eq_true, decide_eq_true_eq, allAtOnce_eq, List.all_eq_true] at h
  obtain ⟨rfl, all⟩ := h
  exact ((turns_sound fun i y hy => all y (Array.mem_toList_iff.2 (Array.mem_of_getElem? hy))).together (c := c) (d := d)
    ⟨w, v, hw, hv, _, x, es, cert.values, hx, starts_sound h₁, starts_sound h₂⟩).interchangeable

end Watch

end Facts
