import EcmaEngine.Returns
import Facts.Compose
import Facts.Comes

/-!
# Two runs of the machine itself

The machine doesn't see where its cells are, and not what else is in the store (spec 020 FR2): from two configurations that are the same but for that, it takes the same steps,
stops for the same reasons, and asks for the same choices. This is what `step_goes` says where nothing is an unknown, since then the step with unknowns is the machine's own
(`step_nothing`).
-/

namespace Facts

open Ecma Ecma.Machine

/-! ## Each store is itself -/

theorem map_same {α : Type} {f : α → α} (h : ∀ a, f a = a) (l : List α) : l.map f = l := by rw [show f = id from funext h]; exact List.map_id l

section
variable {M : Model}

theorem fields_same {S : Sorts} (fs : List (Name × Val S)) : Filling.same.fields fs = fs := map_same (fun p => by rw [Filling.same_val]) fs

theorem answer_same {Store : Type} : ∀ x : Option (Except Name (Val M.toSorts × Store)), AnswerFilled (S := M.toSorts) Filling.same Eq x x
  | none => .none
  | some (.error _) => .error
  | some (.ok (v, σ)) => by
    have h : AnswerFilled Filling.same Eq (some (.ok (v, σ))) (some (.ok (Filling.same.val v, σ))) := .ok rfl
    rwa [Filling.same_val] at h

/-- Each store is itself, with nothing filled in. -/
theorem fills_same : Fills M Filling.same Eq where
  kind r h := by rw [h]; rfl
  field r f h _ := by rw [h, Filling.same_val]; rfl
  fields r h _ := by rw [h, fields_same]; rfl
  elems r h := by rw [h, Filling.same_map]; rfl
  prop r k h _ := by
    rw [h, Filling.same_key]
    show M.prop _ r k = _
    cases M.prop _ r k with
    | none => rfl
    | some p => exact congrArg some (Filling.same_property p).symm
  propKeys r h _ := by rw [h, map_same Filling.same_key]; rfl
  props r h _ := by rw [h, map_same fun p => by rw [Filling.same_key, Filling.same_property]]; rfl
  binding r n h _ := by
    rw [h]
    show M.binding _ r n = _
    cases M.binding _ r n with
    | none => rfl
    | some b => exact congrArg some (Filling.same_binding b).symm
  bindings r h _ := by rw [h, map_same fun p => by rw [Filling.same_binding]]; rfl
  suspended r h := by rw [h, map_same Filling.same_frame]; rfl
  alloc_ref k fs h := by rw [h, fields_same]; rfl
  alloc k fs h := by rw [h, fields_same]
  alloc_alone _ _ _ := rfl
  setField r f v h _ := by rw [h, Filling.same_val]; rfl
  setElems r vs h _ := by rw [h, Filling.same_map]; rfl
  extend r other vs h _ := by rw [h, Filling.same_map]; rfl
  setElem r i v h _ := by rw [h, Filling.same_val]; rfl
  push r v h _ := by rw [h, Filling.same_val]; rfl
  removeFirst r h _ := by rw [h]; rfl
  setProp r k p h _ _ := by rw [h, Filling.same_key, Filling.same_property]; rfl
  removeProp r k h _ := by rw [h, Filling.same_key]; rfl
  setBinding r n b h _ := by rw [h, Filling.same_binding]; rfl
  removeBinding r n h _ := by rw [h]; rfl
  setSuspended r fs h _ := by rw [h, map_same Filling.same_frame]; rfl
  implementation what args h _ _ := by rw [h, Filling.same_map]; exact answer_same _

/-! ## Where nothing is unknown -/

/-- Two runs of one host: the same number of steps, and the same state. -/
def SameHost {State : Type} (k k' : Nat) (s t : State) : Prop := k = k' ∧ s = t

theorem host_same (H : HostOps M) : HostGoes H H (fun _ _ => Eq) Filling.same Eq SameHost := by
  rintro a args σ _ s _ k _ rfl ⟨rfl, rfl⟩
  rw [Filling.same_map]
  generalize H.op a args (k + 1) σ s = x
  cases x with
  | value v σ s =>
    have h : AnswersAlike (Choice' := H.Choice) (Choice := H.Choice) Eq Filling.same Eq (SameHost (k + 1) (k + 1)) (.value v σ s) (.value (Filling.same.val v) σ s) := .value rfl ⟨rfl, rfl⟩
    rwa [Filling.same_val] at h
  | call a args σ s =>
    have h : AnswersAlike (Choice' := H.Choice) (Choice := H.Choice) Eq Filling.same Eq (SameHost (k + 1) (k + 1)) (.call a args σ s) (.call a (args.map Filling.same.val) σ s) := .call rfl ⟨rfl, rfl⟩
    rwa [Filling.same_map] at h
  | choose f =>
    refine .choose fun ch x hx => ?_
    cases hx
    cases h : f ch with
    | none => exact .inl ⟨rfl, rfl⟩
    | some q =>
      obtain ⟨v, σ, s⟩ := q
      exact .inr ⟨v, σ, σ, s, s, rfl, by rw [Filling.same_val], rfl, rfl, rfl⟩
  | stop why => exact .stop fun _ => rfl

variable {H : HostOps M}

theorem under_same (c : Config M H) : Under Filling.same Eq SameHost c c where
  frames := (map_same Filling.same_frame _).symm
  context := (map_same (fun _ => rfl) _).symm
  agent := rfl
  store := rfl
  host := ⟨rfl, rfl⟩

theorem Under.eq {c d : Config M H} (h : Under Filling.same Eq SameHost c d) : d = c := by
  obtain ⟨fs, cx, ag, σ, s, k⟩ := c
  obtain ⟨gs, dx, bg, τ, t, k'⟩ := d
  obtain ⟨hf, hc, ha, hR, hk, hh⟩ := h
  simp only at hf hc ha hR hk hh
  rw [map_same Filling.same_frame] at hf
  have hc := hc.trans (map_same (fun _ => rfl) cx)
  subst hf hc ha hR hk hh
  rfl

/-- A program that takes every step of the text has no shortcut. -/
theorem isPlain_plain (P : Machine.Program) : IsPlain P.plain := by
  intro a q h
  rw [EcmaEngine.ShortcutCorrect.def?_plain] at h
  cases hd : P.def? a with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    cases d with
    | host => cases h
    | proc => cases h; rfl

/-- spec 020 FR2: where nothing is an unknown, the step with unknowns is the machine's own, and refuses nothing. A call that stands for its steps (`Machine.Shortcut`) is refused, so no
algorithm of the program has such a one (`isPlain_plain`). -/
theorem step_nothing {P : Machine.Program} (plain : IsPlain P) (c : Config M H) : (Knowledge.nothing : Knowledge M.toSorts).step P H c = Machine.step P H c := by
  have goes := step_goes P fills_same (Filling.both_knows rfl) (host_same H) (fun ⟨h, h'⟩ => ⟨congrArg (· + 1) h, h'⟩) (under_same c) fun _ => plain
  cases hx : (Knowledge.nothing : Knowledge M.toSorts).step P H c with
  | next c' => obtain ⟨d, hd, hu⟩ := goes.next _ hx; rw [hd, hu.eq]
  | done v c' => obtain ⟨d, hd, hu⟩ := goes.done _ _ hx; rw [hd, hu.eq, Filling.same_val]
  | stop why c' =>
    obtain ⟨d, hd, hu, -⟩ := goes.stop _ _ hx (by cases why <;> rfl)
    rw [hd, hu.eq]
  | needs c' f =>
    obtain ⟨d, g, hd, hu, hg⟩ := goes.needs _ _ hx
    rw [hd, hu.eq]
    refine congrArg (StepResult.needs c') (funext fun ch => ?_)
    rcases hg ch ch rfl with ⟨h₁, h₂⟩ | ⟨c₁, d₁, h₁, h₂, hu₁⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, hu₁.eq]

end

/-! ## Cells that are elsewhere -/

namespace Relate

section
variable {S : Sorts}

/-- Nothing is an unknown, and each cell is where `addr` says. What is at other addresses is garbage for the run that this is said of. -/
def elsewhere (addr : Ref → Ref) (inj : ∀ {a b}, addr a = addr b → a = b) : Filling S where
  addr := addr
  addr_inj h := .inl (inj h)
  unknown _ := none
  both := true
  pure _ := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Of two lists of choices, each one stands for the other. -/
inductive Paired {A B : Type} (to : A → B → Prop) : List A → List B → Prop where
  | nil : Paired to [] []
  | cons {a : A} {b : B} {as : List A} {bs : List B} (h : to a b) (hs : Paired to as bs) : Paired to (a :: as) (b :: bs)

end

variable {M : Model} {H H' : HostOps M} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {HR : Nat → Nat → H.State → H'.State → Prop} {P : Machine.Program}

/-- spec 020 FR2: from two configurations that are the same but for where their cells are, and what else is in the store, the machine takes the same step. It goes on, returns, asks for
a choice or stops in both, for the same reason, and what comes of it is the same again, but for that. A new cell comes at the next address of each store, which `F` says already. -/
theorem step_related {to : H.State → H'.State → H'.Choice → H.Choice → Prop} (plain : IsPlain P) (hs : Fills M F R) (pure : F.both = true) (hH : HostGoes H H' to F R HR)
    (hk : GoesOn HR) {c : Config M H} {d : Config M H'} (hu : Under F R HR c d) : Goes to F R HR (c.steps + 1) (d.steps + 1) (Machine.step P H c) (Machine.step P H' d) :=
  step_nothing plain c ▸ step_goes P hs (Filling.both_knows pure) hH hk hu fun _ => plain

/-- What comes of two runs: both return, stop for the same reason, need a choice or ran out of steps, in configurations that are the same but for where their cells are, with the same
choices left. -/
inductive RunsAlike (to : H'.Choice → H.Choice → Prop) (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : Nat → Nat → H.State → H'.State → Prop) :
    RunResult M H → RunResult M H' → Prop where
  | done {v : Value M} {c : Config M H} {d : Config M H'} {cs : List H.Choice} {ds : List H'.Choice} (hu : Under F R HR c d) (hc : Paired to ds cs) :
      RunsAlike to F R HR (.done v c cs) (.done (F.val v) d ds)
  | stop {why : Stop} {c : Config M H} {d : Config M H'} {cs : List H.Choice} {ds : List H'.Choice} (hu : Under F R HR c d) (hc : Paired to ds cs) :
      RunsAlike to F R HR (.stop why c cs) (.stop why d ds)
  | needsChoice {c : Config M H} {d : Config M H'} (hu : Under F R HR c d) : RunsAlike to F R HR (.needsChoice c) (.needsChoice d)
  | outOfSteps {c : Config M H} {d : Config M H'} {cs : List H.Choice} {ds : List H'.Choice} (hu : Under F R HR c d) (hc : Paired to ds cs) :
      RunsAlike to F R HR (.outOfSteps c cs) (.outOfSteps d ds)

/-- spec 020 FR2: two configurations that are the same but for where their cells are, and for garbage, behave the same: with the same choices, both runs come as far, and in the same way.
What a host shows is in its state, of which `HR` says what it has to do with the other one's. -/
theorem behavior_of_related {to : H'.Choice → H.Choice → Prop} (plain : IsPlain P) (hs : Fills M F R) (pure : F.both = true) (hH : HostGoes H H' (fun _ _ => to) F R HR)
    (hk : GoesOn HR) : ∀ (n : Nat) {c : Config M H} {d : Config M H'} {cs : List H.Choice} {ds : List H'.Choice}, Under F R HR c d → Paired to ds cs →
    RunsAlike to F R HR (Machine.run n P H c cs) (Machine.run n P H' d ds)
  | 0, _, _, _, _, hu, hc => .outOfSteps hu hc
  | n + 1, c, d, cs, ds, hu, hc => by
    have goes := step_related plain hs pure hH hk hu
    unfold Machine.run
    cases hx : Machine.step P H c with
    | next c' => obtain ⟨d', hd, hu'⟩ := goes.next _ hx; rw [hd]; exact behavior_of_related plain hs pure hH hk n hu' hc
    | done v c' => obtain ⟨d', hd, hu'⟩ := goes.done _ _ hx; rw [hd]; exact .done hu' hc
    | stop why c' =>
      obtain ⟨d', hd, hu', -⟩ := goes.stop _ _ hx (by unfold Filling.stops; rw [pure]; split <;> rfl)
      rw [hd]; exact .stop hu' hc
    | needs c' f =>
      obtain ⟨d', g, hd, hu', hg⟩ := goes.needs _ _ hx
      rw [hd]
      cases hc with
      | nil => exact .needsChoice hu'
      | @cons y x ds cs h hc =>
        rcases hg y x h with ⟨h₁, h₂⟩ | ⟨c₁, d₁, h₁, h₂, hu₁⟩
        · simp only [h₁, h₂]; exact .stop hu' hc
        · simp only [h₁, h₂]; exact behavior_of_related plain hs pure hH hk n hu₁ hc

/-- The same without a choice. -/
theorem comes_related {to : H.State → H'.State → H'.Choice → H.Choice → Prop} (plain : IsPlain P) (hs : Fills M F R) (pure : F.both = true) (hH : HostGoes H H' to F R HR)
    (hk : GoesOn HR) {c w : Config M H} {d : Config M H'} (hu : Under F R HR c d) (h : Comes P H c w) : ∃ v, Comes P H' d v ∧ Under F R HR w v := by
  induction h generalizing d with
  | here => exact ⟨d, .here, hu⟩
  | next hn _ ih =>
    obtain ⟨d', hd, hu'⟩ := (step_related plain hs pure hH hk hu).next _ hn
    obtain ⟨v, hv, hw⟩ := ih hu'
    exact ⟨v, .next hd hv, hw⟩

end Relate

end Facts
