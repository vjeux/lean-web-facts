import Facts.Deeper
import Facts.Ending

/-!
# A piece of a run, wherever it is

A piece of a run begins with some activations on the top of the stack, and ends when they have returned (spec 031 DEC-4). Here one is run with unknowns, alone: without what is below it, and
without a host. Wherever its run comes to, the real run comes to as well: with any activations below that make no difference, with any execution contexts below for which there is room, and
with any host. And of the real store it changes only the cells that the run with unknowns may change. Everything else is as it was (`FilledIn`), whoever has it.
-/

namespace Facts.Exact

open Ecma Ecma.Machine EcmaEngine EcmaEngine.ShortcutCorrect

/-! ## What else is in the store -/

/-- `τ` is `σ` with its unknowns filled in, and every cell of `first` that is none of those that may change is there as it was. -/
structure FilledIn (first : Store) (F : Filling sorts) (σ τ : Store) : Prop where
  filled : Filled F σ τ
  size : first.size ≤ τ.size
  rest : ∀ t : Nat, t < first.size → (∀ r : Nat, F.fixed r = false → (F.addr r : Nat) ≠ t) → τ.cell? t = first.cell? t

variable {first : Store} {F G : Filling sorts} {σ τ τ' : Store}

theorem Filled.inside (h : Filled F σ τ) : FilledIn τ F σ τ := ⟨h, Nat.le_refl _, fun _ _ _ => rfl⟩

theorem FilledIn.change (h : FilledIn first F σ τ) {σ' : Store} {r : Nat} {f : Cell → Cell} (alone : F.fixed r = false) (hf : Filled F σ' (τ.change f (F.addr r))) :
    FilledIn first F σ' (τ.change f (F.addr r)) :=
  ⟨hf, h.size, fun t ht no => by rw [Store.cell?_change, ite_eq_right fun e => no r alone e.symm]; exact h.rest t ht no⟩

theorem FilledIn.grow (h : FilledIn first F σ τ) {σ' : Store} (hf : Filled F σ' τ') (hg : Grows τ τ') : FilledIn first F σ' τ' :=
  ⟨hf, Nat.le_trans h.size hg.size, fun t ht no => (hg.same t (Nat.lt_of_lt_of_le ht h.size)).trans (h.rest t ht no)⟩

theorem answer_in {x y : Option (Except Name (Val sorts × Store))} (h : AnswerFilled F (Filled F) x y) (hR : FilledIn first F σ τ)
    (grows : ∀ v τ', y = some (.ok (v, τ')) → Grows τ τ') : AnswerFilled F (FilledIn first F) x y := by
  cases h with
  | none => exact .none
  | error => exact .error
  | ok hf => exact .ok (hR.grow hf (grows _ _ rfl))

/-- spec 031 DEC-4: every operation of the store keeps that. -/
theorem fills_in (p : Profile) (answers : Answers) [AnswersFilled answers] [AnswersGrow answers] (first : Store) (F : Filling sorts) : Fills (withAnswers p answers) F (FilledIn first F) := by
  have h := fills p answers F
  exact {
    kind := fun r hR => h.kind r hR.filled
    field := fun r f hR => h.field r f hR.filled
    fields := fun r hR => h.fields r hR.filled
    elems := fun r hR => h.elems r hR.filled
    prop := fun r k hR => h.prop r k hR.filled
    propKeys := fun r hR => h.propKeys r hR.filled
    props := fun r hR => h.props r hR.filled
    binding := fun r n hR => h.binding r n hR.filled
    bindings := fun r hR => h.bindings r hR.filled
    suspended := fun r hR => h.suspended r hR.filled
    alloc_ref := fun k fs hR => h.alloc_ref k fs hR.filled
    alloc := fun k fs hR => hR.grow (h.alloc k fs hR.filled) (.add _ _)
    alloc_alone := fun k fs hR => h.alloc_alone k fs hR.filled
    setField := fun r f v hR alone => hR.change alone (h.setField r f v hR.filled alone)
    setElems := fun r vs hR alone => hR.change alone (h.setElems r vs hR.filled alone)
    extend := fun r other vs hR alone => hR.change alone (h.extend r other vs hR.filled alone)
    setElem := fun r i v hR alone => hR.change alone (h.setElem r i v hR.filled alone)
    push := fun r v hR alone => hR.change alone (h.push r v hR.filled alone)
    removeFirst := fun r hR alone => hR.change alone (h.removeFirst r hR.filled alone)
    setProp := fun r k p hR alone hk => hR.change alone (h.setProp r k p hR.filled alone hk)
    removeProp := fun r k hR alone => hR.change alone (h.removeProp r k hR.filled alone)
    setBinding := fun r n b hR alone => hR.change alone (h.setBinding r n b hR.filled alone)
    removeBinding := fun r n hR alone => hR.change alone (h.removeBinding r n hR.filled alone)
    setSuspended := fun r fs hR alone => hR.change alone (h.setSuspended r fs hR.filled alone)
    implementation := fun what args hR hk hr => answer_in (h.implementation what args hR.filled hk hr) hR ((withAnswers_grow p answers).grows what _ _) }

/-- When the real store got more, the cells that come next are elsewhere. -/
theorem FilledIn.later {K : Knowledge sorts} (h : FilledIn first F σ τ) (hg : Grows τ τ') (hw : withinStore K σ.size σ = true)
    (hs : ∀ r : Nat, (K.shape r).isSome = true → F.unknown r ≠ none) : ∃ G : Filling sorts, F.Moved G ∧ Agree K σ.size F G ∧ FilledIn first G σ τ' := by
  obtain ⟨G, moved, hA, hR⟩ := h.filled.later hg hw hs
  refine ⟨G, moved, hA, hR, Nat.le_trans h.size hg.size, fun t ht no => (hg.same t (Nat.lt_of_lt_of_le ht h.size)).trans (h.rest t ht fun r hr => ?_)⟩
  rcases Nat.lt_or_ge r σ.size with lt | ge
  · rw [hA.addr r lt]; exact no r (by rw [moved.fixed]; exact hr)
  · obtain ⟨k, rfl⟩ : ∃ k, r = σ.size + k := ⟨r - σ.size, by omega⟩
    rw [h.filled.next]
    intro e
    have e : τ.size + k = t := e
    have := h.size
    omega

/-! ## The run of a piece -/

variable {p : Profile} {answers : Answers} {P Q : Machine.Program} {H : HostOps (withAnswers p answers)} {K : Knowledge sorts} {ss : List (Summary (withAnswers p answers))}

/-- Where the run of a piece comes to. -/
inductive Halted (p : Profile) (answers : Answers) where
  /-- The next step is one that somebody wants to see. -/
  | sees (c : Config (withAnswers p answers) nobody)
  /-- The piece is over, with the value that it returns, and the contexts and the store that it leaves. -/
  | over (v : Val sorts) (context : List Ref) (store : Store)

/-- Whether what comes next is the same wherever the piece is: nobody looks for garbage, or at the contexts below its own, of which there are `height` at most. -/
def isInside (P : Machine.Program) (height : Nat) (c : Config (withAnswers p answers) nobody) : Bool :=
  !nextAsks P c .garbage && !nextReads P c && !c.context.isEmpty && Nat.ble c.context.length height

/-- Where the run of a piece comes to within `n` steps. No cell of `seen`, an earlier store, leads out of it. So after a call that has a summary only what has changed since then is looked at. -/
def inside (K : Knowledge sorts) (ss : List (Summary (withAnswers p answers))) (P : Machine.Program) (wants : Config (withAnswers p answers) nobody → Bool) (height : Nat) :
    (n : Nat) → (seen : Store) → Config (withAnswers p answers) nobody → Option (Halted p answers)
  | 0, _, _ => none
  | n + 1, seen, c => match wants c with
    | true => some (.sees c)
    | false => match isInside P height c with
      | false => none
      | true => match K.call ss P c with
        | some c => match withinFrom K (fun _ _ => true) seen c with
          | true => inside K ss P wants height n c.store c
          | false => none
        | none => match K.step P nobody c with
          | .next c => inside K ss P wants height n seen c
          | .done v c => some (.over v c.context c.store)
          | _ => none

/-- A context that has a script has one in the real store. -/
theorem ownScript_filled {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} (h : Fills M F R) {σ τ : M.Store} (hR : R σ τ) : ∀ {cs : List Ref}, ownScript σ cs = true →
    ownScript τ (cs.map F.addr) = true
  | [], h' => by cases h'
  | c :: cs, h' => by
    unfold ownScript at h'
    rw [List.map_cons]
    unfold ownScript
    rw [h.said c _ hR (by decide)]
    revert h'
    cases M.field σ c n%"ScriptOrModule" <;> intro h' <;> first | rfl | cases h' | exact ownScript_filled h hR h'

/-- The next step doesn't look at the contexts below when it didn't with unknowns, since it is the same instruction. -/
theorem nextReads_under {M : Model} {H H' : HostOps M} {P : Machine.Program} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {HR : Nat → Nat → H.State → H'.State → Prop} (hs : Fills M F R)
    {c : Config M H} {d : Config M H'} (hu : Under F R HR c d) (h : nextReads P c = false) : nextReads P d = false := by
  unfold nextReads at h ⊢
  rw [hu.frames]
  revert h
  cases c.frames with
  | nil => exact id
  | cons f _ =>
    cases f with
    | resumed => exact id
    | alg a pc L dst =>
      simp only [List.map_cons, Filling.frame]
      cases fetch P a pc with
      | none => exact id
      | some l =>
        simp only
        intro h
        rcases Bool.and_eq_false_iff.1 h with h | h
        · rw [h]; rfl
        · rw [Bool.not_eq_false', Bool.and_eq_true] at h
          rw [h.1, hu.context, ownScript_filled hs hu.store h.2]
          exact Bool.and_false _

/-- And it's the same instruction in every program for which `P` stands. -/
theorem nextReads_stands {M : Model} {H H' : HostOps M} (stands : Stands P Q) {c : Config M H} {d : Config M H'} {to : Nat} {below : List (Frame M.toSorts)} (hf : d.frames = onto to below c.frames)
    (hx : d.context = c.context) (hσ : d.store = c.store)
    (ne : ∀ a pc L dst fs, c.frames = .alg a pc L dst :: fs → (fetch P a pc).isSome = true) (is : c.frames ≠ []) (h : nextReads P c = false) : nextReads Q d = false := by
  unfold nextReads at h ⊢
  rw [hf]
  cases hc : c.frames with
  | nil => exact absurd hc is
  | cons f fs => cases f with
    | resumed => rfl
    | alg a pc L dst =>
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (ne a pc L dst fs hc)
      rw [hx, hσ]
      rw [hc] at h
      simp only [hl] at h
      have hl' : fetch Q a pc = some l := by
        unfold fetch at hl ⊢
        split at hl
        · next q hq => rw [stands.has hq]; exact hl
        · cases hl
      simp only [onto, hl']; exact h

/-- The first `n` cells of the small store were in the store `first` already, and all others came later. -/
structure Low (first : Store) (n : Nat) (F : Filling sorts) : Prop where
  low : ∀ r : Nat, r < n → (F.addr r : Nat) < first.size
  high : ∀ r : Nat, n ≤ r → first.size ≤ (F.addr r : Nat)

theorem Filled.low (h : Filled F σ τ) : Low τ σ.size F :=
  ⟨fun _ hr => h.addr_lt hr, fun r hr => by
    obtain ⟨k, rfl⟩ : ∃ k, r = σ.size + k := ⟨r - σ.size, by omega⟩
    rw [h.next]; exact Nat.le_add_right _ _⟩

/-- They are still there. -/
theorem Low.size {n : Nat} (h : Low first n F) (hR : FilledIn first F σ τ) : n ≤ σ.size := by
  refine Nat.le_of_not_lt fun lt => ?_
  have at_ : (F.addr (σ.size + (n - 1 - σ.size)) : Nat) = τ.size + (n - 1 - σ.size) := hR.filled.next (n - 1 - σ.size)
  have low : (F.addr (σ.size + (n - 1 - σ.size)) : Nat) < first.size := h.low _ (by omega)
  rw [at_] at low
  exact Nat.not_lt.2 (Nat.le_trans hR.size (Nat.le_add_right _ _)) low

/-- When only cells that came later are elsewhere now, that is still so. -/
theorem Low.later {n : Nat} (h : Low first n F) (size : n ≤ σ.size) (same : ∀ r : Nat, r < σ.size → F.addr r = G.addr r) (hR : FilledIn first G σ τ) : Low first n G := by
  refine ⟨fun r hr => by rw [← same r (Nat.lt_of_lt_of_le hr size)]; exact h.low r hr, fun r hr => ?_⟩
  rcases Nat.lt_or_ge r σ.size with lt | ge
  · rw [← same r lt]; exact h.high r hr
  · obtain ⟨k, rfl⟩ : ∃ k, r = σ.size + k := ⟨r - σ.size, by omega⟩
    rw [hR.filled.next]; exact Nat.le_trans hR.size (Nat.le_add_right _ _)

/-- Where all cells of the beginning stay, the real store has all that it had then. -/
theorem FilledIn.grows {n : Nat} (h : FilledIn first F σ τ) (low : Low first n F) (stays : ∀ r : Nat, r < n → F.fixed r = true) : Grows first τ :=
  ⟨h.size, fun t ht => h.rest t ht fun r hr e => by
    rcases Nat.lt_or_ge r n with lt | ge
    · rw [stays r lt] at hr; cases hr
    · exact Nat.not_lt.2 (low.high r ge) (by rw [e]; exact ht)⟩

theorem isInside_spec {height : Nat} {c : Config (withAnswers p answers) nobody} (h : isInside P height c = true) :
    nextAsks P c .garbage = false ∧ nextReads P c = false ∧ (∃ top cx, c.context = top :: cx) ∧ c.context.length ≤ height := by
  simp only [isInside, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, ?_, h.2⟩
  cases hc : c.context with
  | nil => rw [hc] at h; exact absurd h.1.2 (by decide)
  | cons top cx => exact ⟨top, cx, rfl⟩

variable {wants : Config (withAnswers p answers) nobody → Bool} {height : Nat} {more : List Ref} {below : List (Frame sorts)}

/-- A configuration of a piece in a real run: with these activations and these contexts below its own. -/
abbrev _root_.Ecma.Machine.Config.within (d : Config (withAnswers p answers) nobody) (H : HostOps (withAnswers p answers)) (h : H.State) (m to : Nat) (below : List (Frame sorts)) (more : List Ref) :
    Config (withAnswers p answers) H := ((d.with h m).onto to below).deeper more

/-- Where a call in a piece has a summary, the steps of the program come to what it says, wherever the piece is. -/
theorem call_inside (stands : Stands P Q) [AnswersFilled answers] [AnswersGrow answers] (hss : ∀ s ∈ ss, s.Right Q) (hF : Filling.Knows (M := withAnswers p answers) F K) {n : Nat}
    (low : Low first n F) {c c' d : Config (withAnswers p answers) nobody} (hc : K.call ss P c = some c') (hw : Exact.within K (fun _ _ => true) c' = true)
    (hu : Under (M := withAnswers p answers) F (FilledIn first F) (fun _ _ _ _ => True) c d) (is : isInside P height c = true) (to : Nat) (hq : quiet (M := withAnswers p answers) Q below = true)
    (room : height + more.length < (withAnswers p answers).limits.callDepth) :
    ∃ (d' : Config (withAnswers p answers) nobody) (G : Filling sorts) (k : Nat), F.Moved G ∧ Low first n G ∧ (∀ r : Nat, r < n → G.addr r = F.addr r) ∧
      Under (M := withAnswers p answers) G (FilledIn first G) (fun _ _ _ _ => True) c' d' ∧ d'.agent = d.agent ∧
      ∀ (h : H.State) (m j : Nat) (cs : List H.Choice), run (k + j) Q H (d.within H h m to below more) cs = run j Q H (d'.within H h (m + k) to below more) cs := by
  have hs : Fills (withAnswers p answers) F (FilledIn first F) := fills_in p answers first F
  obtain ⟨no, reads, ⟨top, cx', hcx⟩, le⟩ := isInside_spec is
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  obtain ⟨gs, dx, bg, τ, h', k'⟩ := d
  obtain ⟨hf, hx, ha, hR, hh⟩ := hu
  simp only at hf hx ha hR hh hcx le
  subst hf hx ha hcx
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
    have he := evalArgs_alike (E := ⟨P, fs, top :: cx', ag⟩) (L := L) hs hF args hR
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
      have : nextAsks P (⟨.alg alg pc L dst :: fs, top :: cx', ag, σ, h, k⟩ : Config (withAnswers p answers) nobody) .garbage = true := by
        simp only [nextAsks, hl]; exact hq'
      rw [no] at this; cases this
    have reads : allRead args = false := by
      have : nextReads P (⟨.alg alg pc L dst :: fs, top :: cx', ag, σ, h, k⟩ : Config (withAnswers p answers) nobody) = allRead args := by simp only [nextReads, hl]; exact Bool.and_true _
      rw [← this]; exact reads
    obtain ⟨defs, index, rfl⟩ := stands.rest
    have hl' : fetch (P.having defs index) alg pc = some ⟨p', .call d f args⟩ := by
      unfold fetch at hl ⊢
      split at hl
      · next q hq => rw [stands.has hq]; exact hl
      · cases hl
    have hy' : evalArgs (M := withAnswers p answers) ⟨P.having defs index, onto to below (fs.map F.frame), (top :: cx').map F.addr, F.addr ag⟩ (F.locals L) args τ = .ok (vs.map F.val) τ₁ := by
      have over := evalArgs_over (M := withAnswers p answers) stands (fs := fs.map F.frame) (gs := onto to below (fs.map F.frame)) (cx := (top :: cx').map F.addr) (ag := F.addr ag) (F.locals L) args τ
        fun q hq => sees_onto stands to _ (asks q hq)
      cases over with
      | of_eq e => exact e.trans hy
      | fails e => exact nomatch e.symm.trans hy
    have deep : evalArgs (M := withAnswers p answers) ⟨P.having defs index, onto to below (fs.map F.frame), (top :: cx').map F.addr ++ more, F.addr ag⟩ (F.locals L) args τ = .ok (vs.map F.val) τ₁ :=
      (evalArgs_deeper (M := withAnswers p answers) more (F.locals L) args τ reads).trans hy'
    obtain ⟨q, hdef, hshort, hbind, hends⟩ := summarized_right hss hF hsum H ((top :: cx').map F.addr ++ more) (F.addr ag) τ₁
    have few : ((top :: cx').map F.addr).length + more.length < (withAnswers p answers).limits.callDepth := by
      rw [List.length_map]; omega
    have first' : GoesTo (P.having defs index) H ((top :: cx').map F.addr ++ more) (F.addr ag) 1
        (.alg alg pc (F.locals L) (toward (M := withAnswers p answers) to (fs.map F.frame) dst) :: onto to below (fs.map F.frame)) τ
        (.alg q.id 0 (initialLocals (t.args.map F.val) q.size) d :: .alg alg (pc + 1) (F.locals L) (toward (M := withAnswers p answers) to (fs.map F.frame) dst) :: onto to below (fs.map F.frame)) τ₁ :=
      goes_to hl' deep ((tooMuch_deeper (M := withAnswers p answers) more few τ₁ f _).trans (tooMuch_sound hs hF hR₁ hm))
        ((resolve_over (M := withAnswers p answers) (fs.map F.frame) ((top :: cx').map F.addr) (F.addr ag) stands (gs := onto to below (fs.map F.frame)) _ _ _).trans (resolve_sound hs hF hR₁ hres))
        hdef (bindArgs_lenient t.lenient hbind) (by unfold Proc.known; rw [hshort])
    obtain ⟨j, w, τ₂, rest, rfl, adds⟩ := hends d alg (pc + 1) (F.locals L) (toward (M := withAnswers p answers) to (fs.map F.frame) dst) (onto to below (fs.map F.frame)) trivial
    simp only [Exact.within, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨⟨hstore, hf⟩, hcx⟩, hagent⟩, _⟩ := hw
    obtain ⟨G, hG, hA, hR₂⟩ := FilledIn.later (K := K) hR₁ adds.grows hstore hF.unknown_ne
    have size : n ≤ Store.size σ' := low.size hR₁
    have same (r : Nat) (hr : r < n) : G.addr r = F.addr r := (hA.addr r (Nat.lt_of_lt_of_le hr size)).symm
    refine ⟨⟨(.alg alg (pc + 1) (setLocal L d v) dst :: fs).map G.frame, (top :: cx').map G.addr, G.addr ag, τ₂, (), k'⟩, G, 1 + j, hG, low.later size hA.addr hR₂, same,
      ⟨rfl, rfl, rfl, hR₂, trivial⟩, (hA.addr _ (by simpa only [Nat.blt_eq] using hagent)).symm, fun h m i cs => ?_⟩
    refine ((first'.trans rest) h m i cs).trans ?_
    have frames : (.alg alg (pc + 1) (setLocal L d v) dst :: fs).map G.frame = .alg alg (pc + 1) (setLocal (F.locals L) d (F.val v)) dst :: fs.map F.frame :=
      (hA.frames hf).symm.trans (congrArg (fun L => Frame.alg alg (pc + 1) L dst :: fs.map F.frame) (F.setLocal_locals L d v).symm)
    exact congrArg (fun c => run i (P.having defs index) H c cs) (same_config (congrArg (onto (M := withAnswers p answers) to below) frames.symm)
      (congrArg (· ++ more) (context_agree hA hcx)) (hA.addr _ (by simpa only [Nat.blt_eq] using hagent)) _ _ _)

/-- Where the real run comes to, when the piece with unknowns comes to one of these places. Its unknowns are the same as before, and only cells that are made later can be elsewhere. `to` is
the local of the activation below that gets what the piece returns. -/
def Arrives (Q : Machine.Program) (H : HostOps (withAnswers p answers)) (K : Knowledge sorts) (wants : Config (withAnswers p answers) nobody → Bool) (first : Store) (n : Nat) (F : Filling sorts) (to : Nat)
    (a : AlgId) (pc : Nat) (L : Locals (withAnswers p answers)) (dst : Nat) (below : List (Frame sorts)) (more : List Ref) (d : Config (withAnswers p answers) nobody) : Halted p answers → Prop
  | .sees w => ∃ (G : Filling sorts) (d' : Config (withAnswers p answers) nobody) (k : Nat), F.Moved G ∧ Low first n G ∧ (∀ r : Nat, r < n → G.addr r = F.addr r) ∧
      Filling.Knows (M := withAnswers p answers) G K ∧ wants w = true ∧ Under (M := withAnswers p answers) G (FilledIn first G) (fun _ _ _ _ => True) w d' ∧ d'.agent = d.agent ∧
      ∀ (h : H.State) (m j : Nat) (cs : List H.Choice), run (k + j) Q H (d.within H h m to (.alg a pc L dst :: below) more) cs = run j Q H (d'.within H h (m + k) to (.alg a pc L dst :: below) more) cs
  | .over v cx σ => ∃ (G : Filling sorts) (τ : Store) (k : Nat), F.Moved G ∧ Low first n G ∧ (∀ r : Nat, r < n → G.addr r = F.addr r) ∧
      Filling.Knows (M := withAnswers p answers) G K ∧ FilledIn first G σ τ ∧
      ∀ (h : H.State) (m j : Nat) (cs : List H.Choice), run (k + j) Q H (d.within H h m to (.alg a pc L dst :: below) more) cs =
        run j Q H ⟨.alg a pc (setLocal L to (G.val v)) dst :: below, cx.map G.addr ++ more, d.agent, τ, h, m + k⟩ cs

/-- spec 031 DEC-4: where a piece comes to that is run alone, the real run comes to as well, whatever values the unknowns have, with any activations below that make no difference and any
contexts for which there is room. It takes the same number of steps whatever the host is and has, and asks for no choice. -/
theorem inside_right (stands : Stands P Q) (plain : IsPlain Q) [AnswersFilled answers] [AnswersGrow answers] (hss : ∀ s ∈ ss, s.Right Q) (hK : Knowledge.Closed (M := withAnswers p answers) K)
    {a : AlgId} {pc : Nat} {L : Locals (withAnswers p answers)} {dst : Nat} (to : Nat) (hq : quiet (M := withAnswers p answers) Q (.alg a pc L dst :: below) = true)
    (room : height + more.length < (withAnswers p answers).limits.callDepth) {size : Nat} :
    ∀ {n : Nat} {seen : Store} {F : Filling sorts} {c d : Config (withAnswers p answers) nobody} {x : Halted p answers}, inside K ss P wants height n seen c = some x →
      withinStore K seen.size seen = true → Filling.Knows (M := withAnswers p answers) F K → F.both = false → Low first size F →
      Under (M := withAnswers p answers) F (FilledIn first F) (fun _ _ _ _ => True) c d → Arrives Q H K wants first size F to a pc L dst below more d x
  | 0, _, _, _, _, _, he, _, _, _, _, _ => by cases he
  | n + 1, seen, F, c, d, x, he, hw, hF, nb, low, hu => by
    unfold inside at he
    split at he
    · next is => cases he; exact ⟨F, d, 0, .refl F, low, fun _ _ => rfl, hF, is, hu, rfl, fun h m j cs => by rw [Nat.zero_add, Nat.add_zero]⟩
    split at he
    · cases he
    next is =>
    split at he
    · next c' hc =>
      split at he
      case h_2 => cases he
      next hw' =>
      have hw' := withinFrom_sound hw (.refl K) hw'
      obtain ⟨d', G, k, moved, low', same, hu', agent, goes⟩ := call_inside (H := H) stands hss hF low hc hw' hu is to hq room
      have hstore : withinStore K (Store.size c'.store) c'.store = true := by simp only [Exact.within, Bool.and_eq_true] at hw'; exact hw'.1.1.1.1
      have rest := inside_right stands plain hss hK to hq room he hstore (hF.moved hK moved) (moved.both.trans nb) low' hu'
      cases x with
      | sees w =>
        obtain ⟨G', d'', k', moved', low'', same', hK', is', hu'', agent', goes'⟩ := rest
        refine ⟨G', d'', k + k', moved.trans moved', low'', fun r hr => (same' r hr).trans (same r hr), hK', is', hu'', agent'.trans agent, fun h m j cs => ?_⟩
        rw [show k + k' + j = k + (k' + j) by omega, show m + (k + k') = m + k + k' by omega]
        exact (goes h m (k' + j) cs).trans (goes' h (m + k) j cs)
      | over v cx σ =>
        obtain ⟨G', τ, k', moved', low'', same', hK', hR, goes'⟩ := rest
        refine ⟨G', τ, k + k', moved.trans moved', low'', fun r hr => (same' r hr).trans (same r hr), hK', hR, fun h m j cs => ?_⟩
        rw [show k + k' + j = k + (k' + j) by omega, show m + (k + k') = m + k + k' by omega, ← agent]
        exact (goes h m (k' + j) cs).trans (goes' h (m + k) j cs)
    · have step := step_goes P (fills_in p answers first F) hF (nobody_goes nb) (fun _ => trivial) hu fun both => Bool.noConfusion (both.symm.trans nb)
      obtain ⟨no, reads, ⟨top, cx, hcx⟩, le⟩ := isInside_spec is
      have no' : nextAsks P d .garbage = false := (nextAsks_under hu.frames .garbage).trans no
      have reads' : nextReads P d = false := nextReads_under (fills_in p answers first F) hu reads
      -- the next instruction is there, since the step goes on
      have there {y : StepResult (withAnswers p answers) nobody} (hd : Machine.step P nobody d = y) (good : ∀ why c, y ≠ .stop why c) :
          ∀ a pc L dst fs, d.frames = .alg a pc L dst :: fs → (fetch P a pc).isSome = true := by
        intro a pc L dst fs hf
        obtain ⟨gs, dx, bg, τ, h', k'⟩ := d
        have hf : gs = .alg a pc L dst :: fs := hf
        subst hf
        cases hl : fetch P a pc with
        | some => rfl
        | none =>
          have hd : runLine P nobody a pc L dst fs dx bg τ h' k' (fetch P a pc) = y := hd
          rw [hl] at hd
          exact absurd hd.symm (good _ _)
      have some_ {y : StepResult (withAnswers p answers) nobody} (hd : Machine.step P nobody d = y) (good : ∀ why c, y ≠ .stop why c) : d.frames ≠ [] := by
        intro e
        obtain ⟨gs, dx, bg, τ, h', k'⟩ := d
        have e : gs = [] := e
        subst e
        exact good _ _ hd.symm
      split at he
      · next c' hc =>
        obtain ⟨d', hd, hu'⟩ := step.next _ hc
        have agent : d'.agent = d.agent := by have := counted_step P d; rw [hd] at this; exact this.1
        have one (h : H.State) (m : Nat) : Machine.step Q H (d.within H h m to (.alg a pc L dst :: below) more) = .next (d'.within H h (m + 1) to (.alg a pc L dst :: below) more) := by
          have hs : Machine.step P H (d.with h m) = .next (d'.with h (m + 1)) := by have := likewise_step (H := H) P d h m; rwa [hd] at this
          have hy := step_alone stands no' to hq h m
          rw [hs] at hy
          generalize hg : Machine.step Q H ((d.with h m).onto to (.alg a pc L dst :: below)) = y at hy
          cases hy
          refine step_deeper more plain hg (nextReads_stands stands (c := d) rfl rfl rfl (there hd fun _ _ => nofun) (some_ hd fun _ _ => nofun) reads') ?_ ?_
          · show d.context ≠ []
            rw [hu.context, hcx]; exact nofun
          · show d.context.length + _ < _
            rw [hu.context, List.length_map]; omega
        have rest := inside_right stands plain hss hK to hq room he hw hF nb low hu'
        have goes (h : H.State) (m k j : Nat) (cs : List H.Choice) : run (k + 1 + j) Q H (d.within H h m to (.alg a pc L dst :: below) more) cs =
            run (k + j) Q H (d'.within H h (m + 1) to (.alg a pc L dst :: below) more) cs := by
          rw [show k + 1 + j = k + j + 1 by omega]
          simp only [run, one]
        cases x with
        | sees w =>
          obtain ⟨G, d'', k, moved, low', same, hK', is', hu'', agent', goes'⟩ := rest
          refine ⟨G, d'', k + 1, moved, low', same, hK', is', hu'', agent'.trans agent, fun h m j cs => ?_⟩
          rw [show m + (k + 1) = m + 1 + k by omega]
          exact (goes h m k j cs).trans (goes' h (m + 1) j cs)
        | over v cx σ =>
          obtain ⟨G, τ, k, moved, low', same, hK', hR, goes'⟩ := rest
          refine ⟨G, τ, k + 1, moved, low', same, hK', hR, fun h m j cs => ?_⟩
          rw [show m + (k + 1) = m + 1 + k by omega, ← agent]
          exact (goes h m k j cs).trans (goes' h (m + 1) j cs)
      · next v' c' hc =>
        cases he
        obtain ⟨d', hd, hu'⟩ := step.done _ _ hc
        have agent : d'.agent = d.agent := by have := counted_step P d; rw [hd] at this; exact this.1
        refine ⟨F, d'.store, 1, .refl F, low, fun _ _ => rfl, hF, hu'.store, fun h m j cs => ?_⟩
        have hs : Machine.step P H (d.with h m) = .done (F.val v') (d'.with h (m + 1)) := by have := likewise_step (H := H) P d h m; rwa [hd] at this
        have hy := step_alone stands no' to hq h m
        rw [hs] at hy
        generalize hg : Machine.step Q H ((d.with h m).onto to (.alg a pc L dst :: below)) = y at hy
        cases hy
        have hg' := step_deeper more plain hg (nextReads_stands stands (c := d) rfl rfl rfl (there hd fun _ _ => nofun) (some_ hd fun _ _ => nofun) reads')
          (by show d.context ≠ []; rw [hu.context, hcx]; exact nofun) (by show d.context.length + _ < _; rw [hu.context, List.length_map]; omega)
        rw [Nat.add_comm 1 j]
        have hg' : Machine.step Q H (d.within H h m to (.alg a pc L dst :: below) more) = _ := hg'
        simp only [run, hg']
        exact congrArg (fun c => run j Q H c cs) (same_config rfl (congrArg (· ++ more) hu'.context) agent _ _ _)
      · cases he

end Facts.Exact
