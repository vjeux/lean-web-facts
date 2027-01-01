import Facts.Alone
import Facts.Follow
import Facts.Growing

/-!
# A call with unknowns that is run alone

A sort calls its comparison, and `map` its function, again and again, from activations that nobody has to know. Such a call can be run alone, without what is below it and without a host
(`Facts.Alone`), also where something is unknown, and with what algorithms return for unknown arguments in the place of their steps. When it ends there with a value, the real run ends it
alike, whatever values the unknowns have, wherever its cells are, and with any activations below that make no difference (`quiet`, spec 025 FR5).
-/

namespace Facts.Exact

open Ecma Ecma.Machine EcmaEngine EcmaEngine.ShortcutCorrect

variable {p : Profile} {answers : Answers}

/-- What a piece gives that is run alone, if it ends within `n` steps, with the stack of contexts and the store that it leaves. Nobody may look for garbage, since what is below could hold
some of it. No cell of `seen`, an earlier store, leads out of it. -/
def ends (K : Knowledge sorts) (ss : List (Summary (withAnswers p answers))) (P : Machine.Program) : (n : Nat) → (seen : Store) → Config (withAnswers p answers) nobody →
    Option (Val sorts × List Ref × Store)
  | 0, _, _ => none
  | n + 1, seen, c => match nextAsks P c .garbage with
    | true => none
    | false => match K.call ss P c with
      | some c => match withinFrom K (fun _ _ => true) seen c with
        | true => ends K ss P n c.store c
        | false => none
      | none => match K.step P nobody c with
        | .next c => ends K ss P n seen c
        | .done v c => some (v, c.context, c.store)
        | _ => none

/-- What the run of a piece comes from: the store that it began with, of which it changes nothing, and how many cells of the small store were there then. -/
structure Since (first : Store) (n : Nat) (F : Filling sorts) : Prop where
  low : ∀ r : Nat, r < n → (F.addr r : Nat) < first.size
  later : ∀ r : Nat, F.fixed r = false → first.size ≤ (F.addr r : Nat)

/-- The cells that were there are still there. -/
theorem Since.size {first : Store} {n : Nat} {F : Filling sorts} {σ τ : Store} (h : Since first n F) (hR : FilledFrom first F σ τ) : n ≤ σ.size := by
  refine Nat.le_of_not_lt fun lt => ?_
  have at_ : (F.addr (σ.size + (n - 1 - σ.size)) : Nat) = τ.size + (n - 1 - σ.size) := hR.filled.next (n - 1 - σ.size)
  have low : (F.addr (σ.size + (n - 1 - σ.size)) : Nat) < first.size := h.low _ (by omega)
  rw [at_] at low
  exact Nat.not_lt.2 (Nat.le_trans hR.grows.size (Nat.le_add_right _ _)) low

variable {P Q : Machine.Program} {H : HostOps (withAnswers p answers)} {K : Knowledge sorts} {ss : List (Summary (withAnswers p answers))}

theorem same_config {M : Model} {H : HostOps M} {fs fs' : List (Frame M.toSorts)} {cx cx' : List Ref} {ag ag' : Ref} (hf : fs = fs') (hc : cx = cx') (ha : ag = ag') (σ : M.Store) (h : H.State)
    (k : Nat) : (⟨fs, cx, ag, σ, h, k⟩ : Config M H) = ⟨fs', cx', ag', σ, h, k⟩ := by subst hf hc ha; rfl

theorem nobody_goes {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} (nb : F.both = false) :
    HostGoes (M := M) nobody nobody (fun _ _ _ _ => True) F R (fun _ _ _ _ => True) :=
  fun _ _ _ _ => .stop fun both => Bool.noConfusion (both.symm.trans nb)

/-- Where a call in a piece has a summary, the steps of the program come to what it says, whatever is below. -/
theorem call_onto (stands : Stands P Q) [AnswersFilled answers] [AnswersGrow answers] (hss : ∀ s ∈ ss, s.Right Q) {F : Filling sorts}
    (hF : Filling.Knows (M := withAnswers p answers) F K) {first : Store} {n : Nat} (since : Since first n F)
    {c c' d : Config (withAnswers p answers) nobody} (hc : K.call ss P c = some c') (hw : within K (fun _ _ => true) c' = true)
    (hu : Under (M := withAnswers p answers) F (FilledFrom first F) (fun _ _ _ _ => True) c d) (no : nextAsks P c .garbage = false)
    {below : List (Frame sorts)} (to : Nat) (hq : quiet (M := withAnswers p answers) Q below = true) :
    ∃ (d' : Config (withAnswers p answers) nobody) (G : Filling sorts) (k : Nat), F.Moved G ∧ Since first n G ∧ (∀ r : Nat, r < n → G.addr r = F.addr r) ∧
      Under (M := withAnswers p answers) G (FilledFrom first G) (fun _ _ _ _ => True) c' d' ∧ d'.agent = d.agent ∧
      ∀ (h : H.State) (m j : Nat) (cs : List H.Choice), run (k + j) Q H ((d.with h m).onto to below) cs = run j Q H ((d'.with h (m + k)).onto to below) cs := by
  have hs : Fills (withAnswers p answers) F (FilledFrom first F) := fills_from p answers since.later
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  obtain ⟨gs, dx, bg, τ, h', k'⟩ := d
  obtain ⟨hf, hx, ha, hR, hh⟩ := hu
  simp only at hf hx ha hR hh
  subst hf hx ha
  rcases fs with _ | ⟨f, fs⟩
  · cases hc
  cases f with
  | resumed => cases hc
  | alg alg pc L dst =>
    simp only [Knowledge.call] at hc
    split at hc
    case h_2 => cases hc
    next p' d f args hl =>
    split at hc
    case h_2 => cases hc
    have he := evalArgs_alike (E := ⟨P, fs, cx, ag⟩) (L := L) hs hF args hR
    split at hc
    case h_2 => cases hc
    next vs σ' hv =>
    obtain ⟨τ₁, hy, hR₁⟩ := he.of_ok hv
    split at hc
    case h_2 => cases hc
    next t hm hres =>
    split at hc
    case h_2 => cases hc
    next v hsum =>
    cases hc
    -- the arguments are the same with others below
    have asks : ∀ q, allAsk q args = true → quietAbout (M := withAnswers p answers) Q below q = true := fun q hq' => quiet_about hq q fun e => by
      subst e
      have : nextAsks P (⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩ : Config (withAnswers p answers) nobody) .garbage = true := by
        simp only [nextAsks, hl]; exact hq'
      rw [no] at this; cases this
    obtain ⟨defs, index, rfl⟩ := stands.rest
    have hl' : fetch (P.having defs index) alg pc = some ⟨p', .call d f args⟩ := by
      unfold fetch at hl ⊢
      split at hl
      · next q hq => rw [stands.has hq]; exact hl
      · cases hl
    have hy' : evalArgs (M := withAnswers p answers) ⟨P.having defs index, onto to below (fs.map F.frame), cx.map F.addr, F.addr ag⟩ (F.locals L) args τ = .ok (vs.map F.val) τ₁ := by
      have over := evalArgs_over (M := withAnswers p answers) stands (fs := fs.map F.frame) (gs := onto to below (fs.map F.frame)) (cx := cx.map F.addr) (ag := F.addr ag) (F.locals L) args τ
        fun q hq => sees_onto stands to _ (asks q hq)
      cases over with
      | of_eq e => exact e.trans hy
      | fails e => exact nomatch e.symm.trans hy
    obtain ⟨q, hdef, hshort, hbind, hends⟩ := summarized_right hss hF hsum H (cx.map F.addr) (F.addr ag) τ₁
    have first' : GoesTo (P.having defs index) H (cx.map F.addr) (F.addr ag) 1 (.alg alg pc (F.locals L) (toward (M := withAnswers p answers) to (fs.map F.frame) dst) :: onto to below (fs.map F.frame)) τ
        (.alg q.id 0 (initialLocals (t.args.map F.val) q.size) d :: .alg alg (pc + 1) (F.locals L) (toward (M := withAnswers p answers) to (fs.map F.frame) dst) :: onto to below (fs.map F.frame)) τ₁ :=
      goes_to hl' hy' (tooMuch_sound hs hF hR₁ hm) ((resolve_over (M := withAnswers p answers) (fs.map F.frame) _ _ stands _ _ _).trans (resolve_sound hs hF hR₁ hres))
        hdef (bindArgs_lenient t.lenient hbind) (by unfold Proc.known; rw [hshort])
    obtain ⟨j, w, τ₂, rest, rfl, adds⟩ := hends d alg (pc + 1) (F.locals L) (toward (M := withAnswers p answers) to (fs.map F.frame) dst) (onto to below (fs.map F.frame)) trivial
    simp only [within, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨⟨hstore, hf⟩, hcx⟩, hagent⟩, _⟩ := hw
    obtain ⟨G, hG, hA, hR₂⟩ := Filled.later (K := K) hR₁.filled adds.grows hstore hF.unknown_ne
    have size : n ≤ Store.size σ' := since.size hR₁
    have same (r : Nat) (hr : r < n) : G.addr r = F.addr r := (hA.addr r (Nat.lt_of_lt_of_le hr size)).symm
    have since' : Since first n G := by
      refine ⟨fun r hr => by rw [same r hr]; exact since.low r hr, fun r hr => ?_⟩
      rcases Nat.lt_or_ge r (Store.size σ') with lt | ge
      · rw [← hA.addr r lt]; exact since.later r (by rw [← hG.fixed]; exact hr)
      · obtain ⟨i, rfl⟩ : ∃ i, r = Store.size σ' + i := ⟨r - Store.size σ', by omega⟩
        rw [hR₂.next]
        exact Nat.le_trans (hR₁.grows.trans adds.grows).size (Nat.le_add_right _ _)
    refine ⟨⟨(.alg alg (pc + 1) (setLocal L d v) dst :: fs).map G.frame, cx.map G.addr, G.addr ag, τ₂, (), k'⟩, G, 1 + j, hG, since', same,
      ⟨rfl, rfl, rfl, ⟨hR₂, hR₁.grows.trans adds.grows⟩, trivial⟩, (hA.addr _ (by simpa only [Nat.blt_eq] using hagent)).symm, fun h m i cs => ?_⟩
    refine ((first'.trans rest) h m i cs).trans ?_
    have frames : (.alg alg (pc + 1) (setLocal L d v) dst :: fs).map G.frame = .alg alg (pc + 1) (setLocal (F.locals L) d (F.val v)) dst :: fs.map F.frame :=
      (hA.frames hf).symm.trans (congrArg (fun L => Frame.alg alg (pc + 1) L dst :: fs.map F.frame) (F.setLocal_locals L d v).symm)
    exact congrArg (fun c => run i (P.having defs index) H c cs) (same_config (congrArg (onto (M := withAnswers p answers) to below) frames.symm) (context_agree hA hcx)
      (hA.addr _ (by simpa only [Nat.blt_eq] using hagent)) _ _ _)

/-- The next step asks the same with the unknowns filled in, since it is the same instruction. -/
theorem nextAsks_under {M : Model} {H H' : HostOps M} {P : Machine.Program} {F : Filling M.toSorts} {c : Config M H} {d : Config M H'} (h : d.frames = c.frames.map F.frame) (q : Asked) :
    nextAsks P d q = nextAsks P c q := by
  unfold nextAsks
  rw [h]
  cases c.frames with
  | nil => rfl
  | cons f _ => cases f <;> rfl

/-- One step of a piece that is run alone is one of the real run, whatever its host is and has, and whatever is below. -/
theorem step_alone {M : Model} {H : HostOps M} {P Q : Machine.Program} (stands : Stands P Q) {c : Config M nobody} (no : nextAsks P c .garbage = false) {below : List (Frame M.toSorts)} (to : Nat)
    (hq : quiet Q below = true) (h : H.State) (m : Nat) : StepOver (H := H) below to false (returnsTo c.frames 0) (step P H (c.with h m)) (step Q H ((c.with h m).onto to below)) :=
  step_onto stands to fun q hq' => quiet_about hq q fun e => by
    subst e
    rw [show nextAsks P (c.with (H := H) h m) .garbage = nextAsks P c .garbage from rfl, no] at hq'
    cases hq'

/-- spec 025 FR5: where a piece ends that is run alone, the real run comes to its end as well, with the value that it has there, in the local `to` of the activation below it. It takes the
same number of steps whatever the host is and has, asks for no choice, and changes nothing of what was there. -/
theorem ends_right (stands : Stands P Q) [AnswersFilled answers] [AnswersGrow answers] (hss : ∀ s ∈ ss, s.Right Q) (hK : Knowledge.Closed (M := withAnswers p answers) K) {first : Store} {size : Nat}
    {a : AlgId} {pc : Nat} {L : Locals (withAnswers p answers)} {dst : Nat} {below : List (Frame sorts)} (to : Nat) (hq : quiet (M := withAnswers p answers) Q (.alg a pc L dst :: below) = true) :
    ∀ {n : Nat} {seen : Store} {F : Filling sorts} {c d : Config (withAnswers p answers) nobody} {v : Val sorts} {cx : List Ref} {σ : Store}, ends K ss P n seen c = some (v, cx, σ) →
      withinStore K seen.size seen = true → Filling.Knows (M := withAnswers p answers) F K → F.both = false → Since first size F →
      Under (M := withAnswers p answers) F (FilledFrom first F) (fun _ _ _ _ => True) c d →
      ∃ (G : Filling sorts) (k : Nat) (τ : Store), F.Moved G ∧ (∀ r : Nat, r < size → G.addr r = F.addr r) ∧ FilledFrom first G σ τ ∧
        ∀ (h : H.State) (m j : Nat) (cs : List H.Choice), run (k + j) Q H ((d.with h m).onto to (.alg a pc L dst :: below)) cs =
          run j Q H ⟨.alg a pc (setLocal L to (G.val v)) dst :: below, cx.map G.addr, d.agent, τ, h, m + k⟩ cs
  | 0, _, _, _, _, _, _, _, he, _, _, _, _, _ => by cases he
  | n + 1, seen, F, c, d, v, cx, σ, he, hw, hF, nb, since, hu => by
    unfold ends at he
    split at he
    · cases he
    next no =>
    split at he
    · next c' hc =>
      split at he
      case h_2 => cases he
      next hw' =>
      have hw' := withinFrom_sound hw (.refl K) hw'
      obtain ⟨d', G, k, moved, since', same, hu', agent, goes⟩ := call_onto stands (H := H) hss hF since hc hw' hu no to hq
      have hstore : withinStore K (Store.size c'.store) c'.store = true := by simp only [within, Bool.and_eq_true] at hw'; exact hw'.1.1.1.1
      obtain ⟨G', k', τ, moved', same', hR, goes'⟩ := ends_right stands hss hK to hq he hstore (hF.moved hK moved) (moved.both.trans nb) since' hu'
      refine ⟨G', k + k', τ, moved.trans moved', fun r hr => (same' r hr).trans (same r hr), hR, fun h m j cs => ?_⟩
      rw [Nat.add_assoc, goes, goes', agent, Nat.add_assoc]
    · have step := step_goes P (fills_from p answers since.later) hF (nobody_goes nb) (fun _ => trivial) hu fun both => Bool.noConfusion (both.symm.trans nb)
      have no' : nextAsks P d .garbage = false := (nextAsks_under hu.frames .garbage).trans no
      split at he
      · next c' hc =>
        obtain ⟨d', hd, hu'⟩ := step.next _ hc
        have agent : d'.agent = d.agent := by have := counted_step P d; rw [hd] at this; exact this.1
        obtain ⟨G, k, τ, moved, same, hR, goes⟩ := ends_right stands hss hK to hq he hw hF nb since hu'
        refine ⟨G, k + 1, τ, moved, same, hR, fun h m j cs => ?_⟩
        have hs : Machine.step P H (d.with h m) = .next (d'.with h (m + 1)) := by have := likewise_step (H := H) P d h m; rwa [hd] at this
        have hy := step_alone stands no' to hq h m
        rw [hs] at hy
        generalize hg : Machine.step Q H ((d.with h m).onto to (.alg a pc L dst :: below)) = y at hy
        cases hy
        rw [show k + 1 + j = k + j + 1 by omega]
        have one : run (k + j + 1) Q H ((d.with h m).onto to (.alg a pc L dst :: below)) cs = run (k + j) Q H ((d'.with h (m + 1)).onto to (.alg a pc L dst :: below)) cs := by
          simp only [run, hg]
        rw [one, goes, agent, show m + 1 + k = m + (k + 1) by omega]
      · next v' c' hc =>
        cases he
        obtain ⟨d', hd, hu'⟩ := step.done _ _ hc
        have agent : d'.agent = d.agent := by have := counted_step P d; rw [hd] at this; exact this.1
        refine ⟨F, 1, d'.store, .refl F, fun _ _ => rfl, hu'.store, fun h m j cs => ?_⟩
        have hs : Machine.step P H (d.with h m) = .done (F.val v) (d'.with h (m + 1)) := by have := likewise_step (H := H) P d h m; rwa [hd] at this
        have hy := step_alone stands no' to hq h m
        rw [hs] at hy
        generalize hg : Machine.step Q H ((d.with h m).onto to (.alg a pc L dst :: below)) = y at hy
        cases hy
        rw [Nat.add_comm 1 j]
        simp only [run, hg, returnValue, deliver]
        exact congrArg (fun c => run j Q H c cs) (same_config rfl hu'.context agent _ _ _)
      · cases he

end Facts.Exact
