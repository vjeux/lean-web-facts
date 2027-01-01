import Facts.Pages.Together

/-!
# Two runs that stay side by side, and may never end

`InStep` is about runs that come back to a choice again and again. A loop needs more: a click can lead into one that goes round as often as the visitor has clicked, or that never ends. So
here a relation is about places: some where both runs wait for a choice, and some on the way, from which both come to two such places again after at least one step (`Rounds`). Then the
two runs end alike for every list of choices, or neither ends, and whatever the one has logged, the other logs, too (spec 028 DEC-4).

Nobody has to say how often a loop goes round, or that it ends at all. What the theorem asks for instead is that a run only adds to what it has logged (`Grows`), since two runs that never
end are compared by their logs.
-/

namespace Facts

open Ecma Ecma.Machine

section
variable {M : Model} {P : Machine.Program} {H : HostOps M}

/-- The run comes from one configuration to another in so many steps, without a choice. -/
inductive ComesIn (P : Machine.Program) (H : HostOps M) : Nat → Config M H → Config M H → Prop where
  | here {c} : ComesIn P H 0 c c
  | next {n c c' w} (h : step P H c = .next c') (hr : ComesIn P H n c' w) : ComesIn P H (n + 1) c w

theorem ComesIn.comes {n : Nat} {c w : Config M H} (h : ComesIn P H n c w) : Comes P H c w := by
  induction h with
  | here => exact .here
  | next hs _ ih => exact .next hs ih

theorem comesIn_of {c w : Config M H} (h : Comes P H c w) : ∃ n, ComesIn P H n c w := by
  induction h with
  | here => exact ⟨0, .here⟩
  | next hs _ ih => obtain ⟨n, ih⟩ := ih; exact ⟨n + 1, .next hs ih⟩

theorem ComesIn.trans {n m : Nat} {a b c : Config M H} (h : ComesIn P H n a b) (h' : ComesIn P H m b c) : ComesIn P H (n + m) a c := by
  induction h with
  | here => rw [Nat.zero_add]; exact h'
  | next hs _ ih => rw [Nat.add_right_comm]; exact .next hs (ih h')

theorem ComesIn.run {n : Nat} {c w : Config M H} (h : ComesIn P H n c w) (m : Nat) (cs : List H.Choice) : run (n + m) P H c cs = Machine.run m P H w cs := by
  induction h with
  | here => rw [Nat.zero_add]
  | @next n c c' w hs _ ih => rw [Nat.add_right_comm]; simp only [Machine.run, hs]; exact ih

end

namespace ScriptRun

variable {M : Model} {S : ScriptRun M}

/-- What a configuration has logged. -/
def logOf (S : ScriptRun M) (c : Config M S.H) : List Entry := (shown (S.observe c)).log

/-- A run only adds to the log, from wherever `Good` is so, and that is so again after each step. -/
def Grows (S : ScriptRun M) (Good : Config M S.H → Prop) : Prop := ∀ c c' x, Good c → Step S.P S.H c x c' → Good c' ∧ S.logOf c <+: S.logOf c'

/-- From each two places that are related both runs go on to two others that are, and both have logged the same there. Either both wait for a choice, show the same, and go on alike with
each, or both take some steps. -/
def Rounds (S : ScriptRun M) (T : Config M S.H → Config M S.H → Prop) : Prop :=
  ∀ c d, T c d → S.logOf c = S.logOf d ∧
    ((∃ f f', step S.P S.H c = .needs c f ∧ step S.P S.H d = .needs d f' ∧ shown (S.observe c) = shown (S.observe d) ∧
        ∀ ch, (f ch = none ∧ f' ch = none) ∨ ∃ c' d' w v, f ch = some c' ∧ f' ch = some d' ∧ Comes S.P S.H c' w ∧ Comes S.P S.H d' v ∧ T w v) ∨
      ∃ n m w v, ComesIn S.P S.H (n + 1) c w ∧ ComesIn S.P S.H (m + 1) d v ∧ T w v)

variable {Good : Config M S.H → Prop} {T : Config M S.H → Config M S.H → Prop}

theorem Grows.comes (hS : S.Grows Good) {c w : Config M S.H} (h : Comes S.P S.H c w) (hc : Good c) : Good w ∧ S.logOf c <+: S.logOf w := by
  induction h with
  | here => exact ⟨hc, List.prefix_refl _⟩
  | next hs _ ih =>
    obtain ⟨h₁, h₂⟩ := hS _ _ _ hc (Step_of_next hs)
    obtain ⟨h₃, h₄⟩ := ih h₁
    exact ⟨h₃, h₂.trans h₄⟩

/-- On the way to `w` the run is out of steps, and nothing is in its log that isn't in it there. -/
theorem Grows.before (hS : S.Grows Good) {n : Nat} {c w : Config M S.H} (h : ComesIn S.P S.H n c w) (hc : Good c) :
    ∀ m ≤ n, ∀ cs : List S.H.Choice, ∃ x, Machine.run m S.P S.H c cs = .outOfSteps x cs ∧ S.logOf x <+: S.logOf w := by
  induction h with
  | here => intro m hm cs; obtain rfl := Nat.le_zero.1 hm; exact ⟨_, rfl, List.prefix_refl _⟩
  | @next n c c' w hs hr ih =>
    obtain ⟨h₁, h₂⟩ := hS _ _ _ hc (Step_of_next hs)
    intro m hm cs
    cases m with
    | zero => exact ⟨c, rfl, h₂.trans (hS.comes hr.comes h₁).2⟩
    | succ m =>
      obtain ⟨x, hx, hw⟩ := ih h₁ m (by omega) cs
      exact ⟨x, by simp only [Machine.run, hs]; exact hx, hw⟩

theorem Rounds.symm (hT : S.Rounds T) : S.Rounds fun d c => T c d := fun d c h => by
  obtain ⟨hl, hn⟩ := hT c d h
  refine ⟨hl.symm, ?_⟩
  rcases hn with ⟨f, f', hc, hd, ho, each⟩ | ⟨n, m, w, v, hc, hd, h⟩
  · refine .inl ⟨f', f, hd, hc, ho.symm, fun ch => ?_⟩
    rcases each ch with ⟨h₁, h₂⟩ | ⟨c', d', w, v, h₁, h₂, hw, hv, h⟩
    · exact .inl ⟨h₂, h₁⟩
    · exact .inr ⟨d', c', v, w, h₂, h₁, hv, hw, h⟩
  · exact .inr ⟨m, n, v, w, hd, hc, h⟩

/-- Both runs are on their way to two places that are related. -/
structure Near (S : ScriptRun M) (Good : Config M S.H → Prop) (T : Config M S.H → Config M S.H → Prop) (c d : Config M S.H) : Prop where
  one : Good c
  two : Good d
  to : ∃ w v, Comes S.P S.H c w ∧ Comes S.P S.H d v ∧ T w v

theorem Near.symm {c d : Config M S.H} (h : S.Near Good T c d) : S.Near Good (fun d c => T c d) d c :=
  ⟨h.two, h.one, let ⟨w, v, hw, hv, ht⟩ := h.to; ⟨v, w, hv, hw, ht⟩⟩

/-- Where the first run ends, the second one does, in the same way and showing the same, and not because the model gives up. -/
theorem Rounds.ends (hT : S.Rounds T) (hS : S.Grows Good) : ∀ (n : Nat) {c d : Config M S.H}, S.Near Good T c d → ∀ (cs : List S.H.Choice) (r : RunResult M S.H),
    run n S.P S.H c cs = r → r.ended = true →
    ∃ r', Runs S.P S.H d cs r' ∧ outcome r' = outcome r ∧ shown (S.observe (last r')) = shown (S.observe (last r)) ∧ (outcome r).known = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c d ⟨g, g', w, v, hc, hd, h⟩ cs r hr ended
    obtain ⟨k, hk⟩ := comesIn_of hc
    by_cases le : n ≤ k
    · obtain ⟨x, hx, -⟩ := hS.before hk g n le cs
      rw [hx] at hr; subst hr; cases ended
    obtain ⟨j, rfl⟩ : ∃ j, n = k + (j + 1) := ⟨n - k - 1, by omega⟩
    have gw := (hS.comes hc g).1
    have gv := (hS.comes hd g').1
    obtain ⟨-, hn⟩ := hT w v h
    rcases hn with ⟨f, f', hw, hv, ho, each⟩ | ⟨a, b, w', v', hw, hv, h'⟩
    · rw [hk.run] at hr
      simp only [run, hw] at hr
      cases cs with
      | nil => subst hr; exact ⟨_, hd.runs (.needsChoice hv), rfl, ho.symm, rfl⟩
      | cons ch cs =>
        simp only at hr
        rcases each ch with ⟨h₁, h₂⟩ | ⟨c', d', w', v', h₁, h₂, hw', hv', h'⟩
        · rw [h₁] at hr; subst hr; exact ⟨_, hd.runs (.invalidChoice hv h₂), rfl, ho.symm, rfl⟩
        · rw [h₁] at hr
          have near : S.Near Good T c' d' := ⟨(hS _ _ _ gw (Step_of_needs hw h₁)).1, (hS _ _ _ gv (Step_of_needs hv h₂)).1, w', v', hw', hv', h'⟩
          obtain ⟨r', hr', e, o, known⟩ := ih j (by omega) near cs r hr ended
          exact ⟨r', hd.runs (.choice (Step_of_needs hv h₂) hr'), e, o, known⟩
    · have near : S.Near Good T w' v' := ⟨(hS.comes hw.comes gw).1, (hS.comes hv.comes gv).1, w', v', .here, .here, h'⟩
      by_cases le : k + (j + 1) ≤ k + (a + 1)
      · obtain ⟨x, hx, -⟩ := hS.before (hk.trans hw) g _ le cs
        rw [hx] at hr; subst hr; cases ended
      obtain ⟨i, e⟩ : ∃ i, k + (j + 1) = k + (a + 1) + i := ⟨j - a, by omega⟩
      rw [e, (hk.trans hw).run] at hr
      obtain ⟨r', hr', e', o, known⟩ := ih i (by omega) near cs r hr ended
      exact ⟨r', hd.runs (hv.comes.runs hr'), e', o, known⟩

/-- Whatever the first run has logged at some time, the second one logs, too. -/
theorem Rounds.logs (hT : S.Rounds T) (hS : S.Grows Good) : ∀ (n : Nat) {c d : Config M S.H}, S.Near Good T c d → ∀ (cs : List S.H.Choice) (x : Config M S.H) (rest : List S.H.Choice),
    run n S.P S.H c cs = .outOfSteps x rest → ∃ m, S.logOf x <+: S.logAfter d cs m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c d ⟨g, g', w, v, hc, hd, h⟩ cs x rest hr
    -- the second run is at a place after so many steps
    have at_ {m : Nat} {d v : Config M S.H} (hd : ComesIn S.P S.H m d v) (cs : List S.H.Choice) : S.logAfter d cs m = S.logOf v := by
      have := hd.run 0 cs
      rw [Nat.add_zero] at this
      unfold logAfter
      rw [this]; rfl
    obtain ⟨k, hk⟩ := comesIn_of hc
    obtain ⟨k', hk'⟩ := comesIn_of hd
    obtain ⟨hl, hn⟩ := hT w v h
    by_cases le : n ≤ k
    · obtain ⟨y, hy, hp⟩ := hS.before hk g n le cs
      rw [hy] at hr; cases hr
      exact ⟨k', by rw [at_ hk', ← hl]; exact hp⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = k + (j + 1) := ⟨n - k - 1, by omega⟩
    have gw := (hS.comes hc g).1
    have gv := (hS.comes hd g').1
    rcases hn with ⟨f, f', hw, hv, ho, each⟩ | ⟨a, b, w', v', hw, hv, h'⟩
    · rw [hk.run] at hr
      simp only [run, hw] at hr
      cases cs with
      | nil => cases hr
      | cons ch cs =>
        simp only at hr
        rcases each ch with ⟨h₁, h₂⟩ | ⟨c', d', w', v', h₁, h₂, hw', hv', h'⟩
        · rw [h₁] at hr; cases hr
        · rw [h₁] at hr
          have near : S.Near Good T c' d' := ⟨(hS _ _ _ gw (Step_of_needs hw h₁)).1, (hS _ _ _ gv (Step_of_needs hv h₂)).1, w', v', hw', hv', h'⟩
          obtain ⟨m, hm⟩ := ih j (by omega) near cs x rest hr
          refine ⟨k' + (m + 1), ?_⟩
          unfold logAfter at hm ⊢
          rw [hk'.run]
          simp only [run, hv, h₂]
          exact hm
    · have near : S.Near Good T w' v' := ⟨(hS.comes hw.comes gw).1, (hS.comes hv.comes gv).1, w', v', .here, .here, h'⟩
      by_cases le : k + (j + 1) ≤ k + (a + 1)
      · obtain ⟨y, hy, hp⟩ := hS.before (hk.trans hw) g _ le cs
        rw [hy] at hr; cases hr
        exact ⟨k' + (b + 1), by rw [at_ (hk'.trans hv), ← (hT w' v' h').1]; exact hp⟩
      obtain ⟨i, e⟩ : ∃ i, k + (j + 1) = k + (a + 1) + i := ⟨j - a, by omega⟩
      rw [e, (hk.trans hw).run] at hr
      obtain ⟨m, hm⟩ := ih i (by omega) near cs x rest hr
      refine ⟨k' + (b + 1) + m, ?_⟩
      unfold logAfter at hm ⊢
      rw [(hk'.trans hv).run]
      exact hm

/-- spec 010 FR7, spec 028 FR3: two runs that stay side by side can stand for each other, also where neither ends. -/
theorem Rounds.interchangeable (hT : S.Rounds T) (hS : S.Grows Good) {c d : Config M S.H} (h : S.Near Good T c d) : S.Interchangeable c d := by
  have one {T : Config M S.H → Config M S.H → Prop} (hT : S.Rounds T) {c d : Config M S.H} (h : S.Near Good T c d) {cs : List S.H.Choice} {how : Outcome} {o : Shown} (he : S.Ends c cs how o) :
      S.Ends d cs how o ∧ how.known = true := by
    obtain ⟨r, hr, rfl, rfl⟩ := he
    obtain ⟨n, hn, ended⟩ := run_complete hr
    obtain ⟨r', hr', e, o, known⟩ := hT.ends hS n h cs r hn ended
    exact ⟨⟨r', hr', e, o⟩, known⟩
  have on {T : Config M S.H → Config M S.H → Prop} (hT : S.Rounds T) {c d : Config M S.H} (h : S.Near Good T c d) {cs : List S.H.Choice} (hf : S.Forever c cs) : S.Forever d cs := fun n => by
    cases hr : run n S.P S.H d cs with
    | outOfSteps x rest => exact ⟨x, rest, rfl⟩
    | _ =>
      obtain ⟨r', hr', -⟩ := hT.symm.ends hS n h.symm cs _ hr rfl
      exact absurd hf (not_forever hr')
  have log {T : Config M S.H → Config M S.H → Prop} (hT : S.Rounds T) {c d : Config M S.H} (h : S.Near Good T c d) {cs : List S.H.Choice} (hf : S.Forever c cs) (n : Nat) :
      ∃ m, S.logAfter c cs n <+: S.logAfter d cs m := by
    obtain ⟨x, rest, hx⟩ := hf n
    obtain ⟨m, hm⟩ := hT.logs hS n h cs x rest hx
    refine ⟨m, ?_⟩
    unfold logAfter at hm ⊢
    rw [hx]; exact hm
  exact {
    same := {
      ends := fun cs how o => ⟨fun he => (one hT h he).1, fun he => (one hT.symm h.symm he).1⟩
      forever := fun cs => ⟨on hT h, on hT.symm h.symm⟩
      log₁ := fun cs hf n => log hT h hf n
      log₂ := fun cs hf n => log hT.symm h.symm hf n }
    known := fun cs how o he => (one hT h he).2 }

end ScriptRun

end Facts
