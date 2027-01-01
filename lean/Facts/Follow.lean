import Facts.Answers
import Facts.Below
import Facts.Comes
import Facts.Ground
import Facts.Kept
import Facts.Summary

/-!
# Following a run with unknowns from one choice to the next

`Knowledge.follow` runs a configuration in which some values are unknown until it needs a choice. Where a call has a summary, it takes that instead of the steps. Whatever
it finds is so of every configuration that has values in the place of the unknowns, wherever its cells are (spec 025 FR2, FR5). So one run on a small copy of a page's state
says what all pages in that state do.
-/

namespace Facts

open Ecma Ecma.Machine

/-! ## Steps of lean-web's rules -/

theorem comesIn_of_run {M : Model} {P : Machine.Program} {H : HostOps M} : ∀ {k : Nat} {c c' : Config M H}, run k P H c [] = .outOfSteps c' [] → ComesIn P H k c c'
  | 0, _, _, h => by cases h; exact .here
  | k + 1, c, c', h => by
    unfold run at h
    split at h
    · next hs => exact .next hs (comesIn_of_run h)
    · cases h
    · cases h
    · cases h

theorem comes_of_goes {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {k : Nat} {fs fs' : List (Frame M.toSorts)} {σ σ' : M.Store}
    (h : GoesTo P H cx ag k fs σ fs' σ') (s : H.State) (n : Nat) : ComesIn P H k ⟨fs, cx, ag, σ, s, n⟩ ⟨fs', cx, ag, σ', s, n + k⟩ :=
  comesIn_of_run (h s n 0 [])

/-! ## Calls that have a summary -/

section
variable {M : Model} {H : HostOps M}

/-- The configuration after a call that has a summary. -/
def Knowledge.call (K : Knowledge M.toSorts) (ss : List (Summary M)) (P : Machine.Program) (c : Config M H) : Option (Config M H) :=
  match c with
  | ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩ => match fetch P alg pc with
    | some ⟨_, .call d f args⟩ => match mayHave ss f with
      | true => match K.evalArgs ⟨P, fs, cx, ag⟩ L args σ with
        | .ok vs σ' => match K.tooMuch σ' cx f vs, K.resolve ⟨P, fs, cx, ag⟩ σ' f vs with
          | some none, .ok t => match summarized ss K t.alg t.args with
            | some v => some ⟨.alg alg (pc + 1) (setLocal L d v) dst :: fs, cx, ag, σ', h, k + 1⟩
            | none => none
          | _, _ => none
        | _ => none
      | false => none
    | _ => none
  | _ => none

/-- Where a run comes to. With `toWait` that is where it needs a choice, if it comes there within `n` steps, and without it where it is after `n` of them, if it needs none until then. What
stands in the place of steps counts as one. After such a thing `look` says whether the run can go on, from what it has seen before, and what it has seen now.

The model is an argument here, so its operations are made once for a run, and not for every step. Where the run waits, it waits where it is (`needs_same`). The configuration that
the step returns is the one to go on with: then nobody else has the one from before, and its store is changed in place. -/
def Knowledge.until {M : Model} {H : HostOps M} {Seen : Type} (K : Knowledge M.toSorts) (skip : Config M H → Option (Config M H)) (P : Machine.Program) (look : Seen → Config M H → Option Seen)
    (toWait : Bool) : (n : Nat) → Seen → Config M H → Option (Config M H)
  | 0, _, c => match toWait with
    | true => none
    | false => some c
  | n + 1, seen, c => match skip c with
    | some c => match look seen c with
      | some seen => K.until skip P look toWait n seen c
      | none => none
    | none => match K.step P H c with
      | .next c => K.until skip P look toWait n seen c
      | .needs x _ => match toWait with
        | true => some x
        | false => none
      | _ => none

/-- What was known of the unknowns is right of another filling, too, when that says the same of them. Of the stores something else can be known. -/
theorem Filling.Knows.of_stores {F G : Filling M.toSorts} {K : Knowledge M.toSorts} (hF : F.Knows K) (hK : K.Closed) (h : G.unknown = F.unknown) (hm : G.marks = F.marks)
    {unsaid : Ref → Option (M.Str → Bool)} {shared stays : Option (Ref → Bool)} (hs : ∀ r s, G.unsaid r s = true → ({ K with unsaid, shared, stays } : Knowledge M.toSorts).saysOf r s = false)
    (ha : ∀ r, G.shared r = true → ({ K with unsaid, shared, stays } : Knowledge M.toSorts).shares r = true)
    (hk : ∀ r, G.stays r = true → ({ K with unsaid, shared, stays } : Knowledge M.toSorts).fixes r = true) (hp : ∀ r, G.secret r = true → K.hides r = true)
    (hb : G.both = true → ({ K with unsaid, shared, stays } : Knowledge M.toSorts) = .nothing) : G.Knows { K with unsaid, shared, stays } where
  known r hr := by rw [h]; exact hF.known r hr
  has r s hr := by rw [h]; exact hF.has r s hr
  made op vs v w hv' hv := by
    have hc := hK op vs v hv'
    have shape (v : Value M) : ({ K with unsaid, shared, stays } : Knowledge M.toSorts).shapeOf v = K.shapeOf v := by cases v <;> rfl
    have shapes (vs : List (Value M)) : ({ K with unsaid, shared, stays } : Knowledge M.toSorts).shapesOf vs = K.shapesOf vs := by
      induction vs with
      | nil => rfl
      | cons v vs ih => simp only [Knowledge.shapesOf, shape, ih]
    have same (r : Ref) (_ : (K.shape r).isSome = true) : F.unknown r = G.unknown r := (congrFun h r).symm
    have sameMath (r : Nat) (_ : (K.marks r).isKnown = true) : F.marks r = G.marks r := (congrFun hm r).symm
    rw [← shapesOf_map same hF.unknown_ne sameMath hc.1] at hv
    rw [← shapeOf_val same hF.unknown_ne sameMath hc.2]
    exact hF.made op vs v w hv' hv
  marks r := by rw [hm]; exact hF.marks r
  unsaid := hs
  shared := ha
  stays := hk
  secret := hp
  both := hb

/-- The same knowledge is right when the cells are elsewhere. -/
theorem Filling.Knows.moved {F G : Filling M.toSorts} {K : Knowledge M.toSorts} (hF : F.Knows K) (hK : K.Closed) (h : F.Moved G) : G.Knows K :=
  hF.of_stores (unsaid := K.unsaid) (shared := K.shared) (stays := K.stays) hK h.unknown h.marks (fun r s hs => hF.unsaid r s (h.unsaid ▸ hs)) (fun r hs => hF.shared r (h.shared ▸ hs))
    (fun r hs => hF.stays r (h.stays ▸ hs)) (fun r hs => hF.secret r (h.secret ▸ hs)) fun hb => hF.both (h.both ▸ hb)

end

/-! ## Where a run waits -/

section
variable {M : Model} {K : Knowledge M.toSorts} {H : HostOps M} (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (h : H.State) (k : Nat)
  (p : Notation.StepPath)

theorem returnValue_goes_on {C : Prop} {v : Value M} {σ : M.Store} {x : Config M H} {f : H.Choice → Option (Config M H)} (hn : returnValue dst fs cx ag h k v σ = .needs x f) : C := by
  unfold returnValue at hn; split at hn <;> cases hn

/-- What a program sees of a limit is no choice. -/
theorem seen_needs {P : Machine.Program} {n : Nat} {r : StepResult M H} {x : Config M H} {f : H.Choice → Option (Config M H)} (hn : K.seenByProgram P n r = .needs x f) :
    r = .needs x f := by
  unfold Knowledge.seenByProgram at hn
  split at hn
  · split at hn
    · exact returnValue_goes_on _ _ _ _ _ _ hn
    · split at hn <;> cases hn
  · exact hn

/-- Only a call can wait for a choice. It waits for what the operation that it calls asks for, and nothing can happen that this one doesn't allow. -/
theorem exec_needs {P : Machine.Program} {σ : M.Store} {i : Instr} {x : Config M H} {f : H.Choice → Option (Config M H)}
    (hn : K.exec alg pc L dst fs cx ag (k + 1) p H h ⟨P, fs, cx, ag⟩ σ i = .needs x f) : x = ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩ ∧
      ∃ d callee args vs σ' t g, i = .call d callee args ∧ K.evalArgs ⟨P, fs, cx, ag⟩ L args σ = .ok vs σ' ∧ K.resolve ⟨P, fs, cx, ag⟩ σ' callee vs = .ok t ∧
        H.op t.alg t.args (k + 1) σ' h = .choose g ∧ ∀ ch, g ch = none → f ch = none := by
  cases i with
  | call d callee args =>
    simp only [Knowledge.exec] at hn
    unfold Knowledge.callWith at hn
    split at hn
    · next vs σ' hv =>
      split at hn
      · unfold refused at hn; split at hn <;> cases hn
      · split at hn
        · next t ht =>
          unfold Knowledge.enter at hn
          split at hn
          · split at hn
            · unfold started at hn; split at hn <;> cases hn
            · cases hn
          · unfold answered at hn
            split at hn
            · cases hn
            · split at hn
              · unfold started at hn; split at hn <;> cases hn
              · cases hn
              · cases hn
            · next g hg => cases hn; exact ⟨rfl, d, callee, args, vs, σ', t, g, rfl, hv, ht, hg, fun ch hch => by simp only [hch]⟩
            · cases hn
          · cases hn
        · cases hn
      · cases hn
    · cases hn
  | eval => simp only [Knowledge.exec] at hn; unfold putIn at hn; split at hn <;> cases hn
  | setField => simp only [Knowledge.exec] at hn; unfold putInField at hn; (repeat' split at hn) <;> cases hn
  | setElem => simp only [Knowledge.exec] at hn; unfold putInList at hn; (repeat' split at hn) <;> cases hn
  | act => simp only [Knowledge.exec] at hn; unfold Knowledge.actOn acted at hn; (repeat' split at hn) <;> cases hn
  | ret => simp only [Knowledge.exec] at hn; unfold returned at hn; split at hn <;> first | exact returnValue_goes_on _ _ _ _ _ _ hn | cases hn
  | returnIfAbrupt => simp only [Knowledge.exec] at hn; unfold unwrapped at hn; (repeat' split at hn) <;> first | exact returnValue_goes_on _ _ _ _ _ _ hn | cases hn
  | mustBeNormal => simp only [Knowledge.exec] at hn; unfold normalOnly at hn; (repeat' split at hn) <;> cases hn
  | branch => simp only [Knowledge.exec] at hn; unfold branchOn at hn; (repeat' split at hn) <;> cases hn
  | next => simp only [Knowledge.exec] at hn; unfold nextOf at hn; (repeat' split at hn) <;> cases hn
  | nextSuch => simp only [Knowledge.exec] at hn; unfold nextFound at hn; (repeat' split at hn) <;> cases hn
  | first => simp only [Knowledge.exec] at hn; unfold firstFound at hn; (repeat' split at hn) <;> cases hn
  | search => simp only [Knowledge.exec] at hn; unfold searched at hn; (repeat' split at hn) <;> cases hn
  | assert => simp only [Knowledge.exec] at hn; unfold assertThat at hn; (repeat' split at hn) <;> cases hn
  | resume => simp only [Knowledge.exec] at hn; unfold resumeWith runContext at hn; (repeat' split at hn) <;> cases hn
  | suspend => simp only [Knowledge.exec] at hn; unfold suspendWith refuse at hn; (repeat' split at hn) <;> first | exact returnValue_goes_on _ _ _ _ _ _ hn | cases hn
  | jump | loop | unsupported => cases hn

/-- A run that waits waits where it is. -/
theorem needs_same {P : Machine.Program} {c x : Config M H} {f : H.Choice → Option (Config M H)} (hn : K.step P H c = .needs x f) : x = c := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  unfold Knowledge.step at hn
  split at hn
  · next e =>
    cases e
    split at hn
    · exact (exec_needs _ _ _ _ _ _ _ _ _ _ (seen_needs hn)).1
    · cases hn
  · cases hn

/-- The operation that the next step calls, with its arguments, and the store that it sees. -/
def Knowledge.calls (K : Knowledge M.toSorts) (P : Machine.Program) (c : Config M H) : Option (AlgId × List (Value M) × M.Store) :=
  match c with
  | ⟨.alg alg pc L _ :: fs, cx, ag, σ, _, _⟩ => match fetch P alg pc with
    | some ⟨_, .call _ f args⟩ => match K.evalArgs ⟨P, fs, cx, ag⟩ L args σ with
      | .ok vs σ => match K.resolve ⟨P, fs, cx, ag⟩ σ f vs with
        | .ok t => some (t.alg, t.args, σ)
        | .error _ => none
      | .fail _ _ => none
    | _ => none
  | _ => none

/-- A run that waits for a choice waits for the operation that it calls. So that one says everything that can happen. -/
theorem needs_calls {P : Machine.Program} {c x : Config M H} {f : H.Choice → Option (Config M H)} (hn : K.step P H c = .needs x f) :
    ∃ a args σ g, K.calls P c = some (a, args, σ) ∧ H.op a args (c.steps + 1) σ c.host = .choose g ∧ ∀ ch, g ch = none → f ch = none := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  unfold Knowledge.step at hn
  split at hn
  · next e =>
    cases e
    split at hn
    · next hi =>
      obtain ⟨-, d, callee, args, vs, σ', t, g, rfl, hv, ht, hg, hf⟩ := exec_needs _ _ _ _ _ _ _ _ _ _ (seen_needs hn)
      exact ⟨t.alg, t.args, σ', g, by simp only [Knowledge.calls, hi, hv, ht], hg, hf⟩
    · cases hn
  · cases hn

end

namespace Exact

open EcmaEngine

variable {p : Profile} {answers : Answers} {H H' : HostOps (withAnswers p answers)}

/-- Whether all addresses in a configuration are those of cells that it has. `host` asks that of what the host keeps. -/
def within (K : Knowledge sorts) (host : Nat → H.State → Bool) (c : Config (withAnswers p answers) H) : Bool :=
  let σ : Store := c.store
  let frames : List (Frame sorts) := c.frames
  withinStore K σ.size σ && frames.all (K.withinFrame σ.size) && c.context.all (fun r => Nat.blt r σ.size) && Nat.blt c.agent σ.size && host σ.size c.host

/-- The same, when no cell of an earlier store leads out of that one: then only what has changed since is looked at. -/
def withinFrom (K : Knowledge sorts) (host : Nat → H.State → Bool) (seen : Store) (c : Config (withAnswers p answers) H) : Bool :=
  let σ : Store := c.store
  let frames : List (Frame sorts) := c.frames
  withinSince K seen σ && frames.all (K.withinFrame σ.size) && c.context.all (fun r => Nat.blt r σ.size) && Nat.blt c.agent σ.size && host σ.size c.host

theorem withinFrom_sound {K K' : Knowledge sorts} {host : Nat → H.State → Bool} {seen : Store} {c : Config (withAnswers p answers) H} (hs : withinStore K seen.size seen = true)
    (hK : K.Less K') (h : withinFrom K' host seen c = true) : within K' host c = true := by
  simp only [withinFrom, within, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨withinSince_sound hs hK h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

theorem context_agree {K : Knowledge sorts} {n : Nat} {F G : Filling sorts} (h : Agree K n F G) {cx : List Ref} (hc : cx.all (fun r => Nat.blt r n) = true) :
    cx.map F.addr = cx.map G.addr :=
  List.map_congr_left fun r hm => h.addr r (by simpa only [Nat.blt_eq] using List.all_eq_true.1 hc r hm)

variable {P : Machine.Program} {to : Filling sorts → H.State → H'.State → H'.Choice → H.Choice → Prop} {K : Knowledge sorts} {ss : List (Summary (withAnswers p answers))}
  {host : Nat → H.State → Bool} {HR : Filling sorts → Nat → Nat → H.State → H'.State → Prop} {Is : Beside}

/-- What is said of the hosts' states under one filling is so under another one that says the same of what they keep. -/
def HostAgrees (K : Knowledge sorts) (host : Nat → H.State → Bool) (HR : Filling sorts → Nat → Nat → H.State → H'.State → Prop) : Prop :=
  ∀ {F G : Filling sorts} {n k k' : Nat} {s : H.State} {t : H'.State}, Agree K n F G → F.unknown = G.unknown → host n s = true → HR F k k' s t → HR G k k' s t

/-- spec 025 FR5: where a call has a summary, the steps of the program come to what it says. They can leave Lists behind, so the cells that are made later are elsewhere. -/
theorem call_goes [AnswersFilled answers] [AnswersGrow answers] (hss : ∀ s ∈ ss, s.Right P) (hk : ∀ F, Lasts (HR F)) (ht : HostAgrees K host HR)
    (hK : Knowledge.Closed (M := withAnswers p answers) K) {F : Filling sorts} (hF : Filling.Knows (M := withAnswers p answers) F K)
    {c c' : Config (withAnswers p answers) H} {d : Config (withAnswers p answers) H'} (hc : K.call ss P c = some c') (hw : within K host c' = true)
    (hu : Under (M := withAnswers p answers) F (Both Is F) (HR F) c d) :
    ∃ j d' G, ComesIn P H' (j + 1) d d' ∧ F.Moved G ∧ Filling.Knows (M := withAnswers p answers) G K ∧
      Under (M := withAnswers p answers) G (Both Is G) (HR G) c' d' := by
  have hs : Fills (withAnswers p answers) F (Both Is F) := fills_kept p answers Is.cells (Is.so F.unknown F.marks) F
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
    obtain ⟨q, hdef, hshort, hbind, hends⟩ := summarized_right hss hF hsum H' (cx.map F.addr) (F.addr ag) τ₁
    have first : GoesTo P H' (cx.map F.addr) (F.addr ag) 1 (.alg alg pc (F.locals L) dst :: fs.map F.frame) τ
        (.alg q.id 0 (initialLocals (t.args.map F.val) q.size) d :: .alg alg (pc + 1) (F.locals L) dst :: fs.map F.frame) τ₁ :=
      goes_to hl hy (tooMuch_sound hs hF hR₁ hm) (resolve_sound hs hF hR₁ hres) hdef (bindArgs_lenient t.lenient hbind)
        (by unfold Proc.known; rw [hshort])
    obtain ⟨j, w, τ₂, rest, rfl, adds⟩ := hends d alg (pc + 1) (F.locals L) dst (fs.map F.frame) trivial
    have hw' := hw
    simp only [within, Bool.and_eq_true] at hw'
    obtain ⟨G, hG, hA, hR₂⟩ := hR₁.later (K := K) adds.grows hw'.1.1.1.1 hF.unknown_ne
    refine ⟨j, _, G, (comes_of_goes (first.trans rest) h' k').cast (Nat.add_comm 1 j), hG, hF.moved hK hG, ?_⟩
    have here : Under (M := withAnswers p answers) F (fun _ _ => True) (HR F)
        (⟨.alg alg (pc + 1) (setLocal L d v) dst :: fs, cx, ag, σ', h, k + 1⟩ : Config (withAnswers p answers) H)
        (⟨.alg alg (pc + 1) (setLocal (F.locals L) d (F.val v)) dst :: fs.map F.frame, cx.map F.addr, F.addr ag, τ₂, h', k' + (1 + j)⟩ : Config (withAnswers p answers) H') :=
      ⟨congrArg (fun L => Frame.alg alg (pc + 1) L dst :: fs.map F.frame) (F.setLocal_locals L d v), rfl, rfl, trivial, by rw [← Nat.add_assoc]; exact hk _ j hh⟩
    obtain ⟨⟨⟨⟨_, hf⟩, hc⟩, ha⟩, hhost⟩ := hw'
    exact ⟨here.frames.trans (hA.frames hf), here.context.trans (context_agree hA hc), here.agent.trans (hA.addr _ (by simpa only [Nat.blt_eq] using ha)), hR₂,
      ht hA hG.unknown.symm hhost here.host⟩

/-- What may stand in the place of steps in a run with unknowns: wherever it goes on with another configuration, the real run of the program `Q` comes there by its own steps, at least one,
whatever the unknowns are. What a call returns for unknown arguments is such a thing (`call_skips`), and so is what a sort comes to, and a loop that is run once for all its elements. `Is` is
what is known beside the stores of the cells that stay, such as what the elements of an Array are. -/
def Skips (Is : Beside) (K : Knowledge sorts) (host : Nat → H.State → Bool) (HR : Filling sorts → Nat → Nat → H.State → H'.State → Prop) (Q : Machine.Program)
    (skip : Config (withAnswers p answers) H → Option (Config (withAnswers p answers) H)) : Prop :=
  ∀ {F : Filling sorts}, Filling.Knows (M := withAnswers p answers) F K → F.both = false → ∀ {seen : Store} {c c' : Config (withAnswers p answers) H} {d : Config (withAnswers p answers) H'},
    skip c = some c' → withinStore K seen.size seen = true → withinFrom K host seen c' = true → Under (M := withAnswers p answers) F (Both Is F) (HR F) c d →
    ∃ j d' G, ComesIn Q H' (j + 1) d d' ∧ F.Moved G ∧ Filling.Knows (M := withAnswers p answers) G K ∧ Under (M := withAnswers p answers) G (Both Is G) (HR G) c' d'

theorem call_skips [AnswersFilled answers] [AnswersGrow answers] (hss : ∀ s ∈ ss, s.Right P) (hk : ∀ F, Lasts (HR F)) (ht : HostAgrees K host HR) (hK : Knowledge.Closed (M := withAnswers p answers) K) :
    Skips (p := p) (answers := answers) (H := H) (H' := H') Is K host HR P (K.call ss P) :=
  fun hF _ _ _ _ _ hc hs hw hu => call_goes hss hk ht hK hF hc (withinFrom_sound hs (.refl K) hw) hu

/-! ## The run -/

/-- Where the run needs a choice, or where it is after `n` steps (`Knowledge.until`). No cell of `seen`, an earlier store, leads out of it. So after a call that has a summary only what has changed since
then is looked at. -/
def follow {H : HostOps (withAnswers p answers)} (K : Knowledge sorts) (skip : Config (withAnswers p answers) H → Option (Config (withAnswers p answers) H)) (P : Machine.Program) (host : Nat → H.State → Bool) (toWait : Bool) (n : Nat)
    (seen : Store) (c : Config (withAnswers p answers) H) : Option (Config (withAnswers p answers) H) :=
  K.until skip P (fun seen c => match withinFrom K host seen c with | true => some c.store | false => none) toWait n seen c

/-- spec 025 FR5: where the run with unknowns comes to, the real one comes, too, whatever the unknowns are. What they are doesn't change on the way, and neither does what else the filling
says, but for where the cells are. The real run has taken a step on the way, unless the other one waits where it begins or has no steps to take. Nothing is said of a run that stops, so
nobody needs that both fail alike (`Filling.both`). -/
theorem follow_marks [AnswersFilled answers] [AnswersGrow answers] {Q : Machine.Program} (stands : Stands P Q) {skip : Config (withAnswers p answers) H → Option (Config (withAnswers p answers) H)}
    (hskip : Skips Is K host HR Q skip) (hk : ∀ F, Lasts (HR F)) (hK : Knowledge.Closed (M := withAnswers p answers) K)
    (hH : ∀ F : Filling sorts, Filling.Knows (M := withAnswers p answers) F K → F.both = false → HostGoes H H' (to F) F (Both Is F) (HR F)) :
    ∀ {toWait : Bool} {n : Nat} {seen : Store} {F : Filling sorts} {c w : Config (withAnswers p answers) H} {d : Config (withAnswers p answers) H'},
      follow K skip P host toWait n seen c = some w → withinStore K seen.size seen = true → Filling.Knows (M := withAnswers p answers) F K → F.both = false → Under (M := withAnswers p answers) F (Both Is F) (HR F) c d →
      ∃ j w' G, ComesIn Q H' j d w' ∧ F.Moved G ∧ Filling.Knows (M := withAnswers p answers) G K ∧ Under (M := withAnswers p answers) G (Both Is G) (HR G) w w' ∧
        (toWait = true → ∃ x f, K.step P H w = .needs x f) ∧ (0 < j ∨ n = 0 ∨ ∃ x f, K.step P H c = .needs x f)
  | true, 0, _, _, _, _, _, h, _, _, _, _ => by cases h
  | false, 0, _, F, _, _, d, h, _, hF, _, hu => by cases h; exact ⟨0, d, F, .here, .refl F, hF, hu, nofun, .inr (.inl rfl)⟩
  | toWait, n + 1, seen, F, c, w, d, h, hs, hF, nb, hu => by
    simp only [follow, Knowledge.until] at h
    split at h
    · next c' hc =>
      split at h
      · next hw =>
        split at hw
        case h_2 => cases hw
        next hw' =>
        cases hw
        have h : follow K skip P host toWait n c'.store c' = some w := h
        have hw := withinFrom_sound hs (.refl K) hw'
        have hs' : withinStore K c'.store.size c'.store = true := by simp only [within, Bool.and_eq_true] at hw; exact hw.1.1.1.1
        obtain ⟨i, d', G, hd, hG, hGK, hu'⟩ := hskip hF nb hc hs hw' hu
        obtain ⟨j, w', G', hw', hG', hGK', hu'', hn, -⟩ := follow_marks stands hskip hk hK hH h hs' hGK (hG.both.trans nb) hu'
        exact ⟨_, w', G', hd.trans hw', hG.trans hG', hGK', hu'', hn, .inl (by omega)⟩
      · cases h
    · have hg := step_goes P (fills_kept p answers Is.cells (Is.so F.unknown F.marks) F) hF (hH F hF nb) (Lasts.goesOn (hk F)) hu fun both => Bool.noConfusion (both.symm.trans nb)
      split at h
      · next hc =>
        have h : follow K skip P host toWait n seen _ = some w := h
        obtain ⟨d', hd, hu'⟩ := hg.next _ hc
        obtain ⟨j, w', G, hw', hG, hGK, hu'', hn, -⟩ := follow_marks stands hskip hk hK hH h hs hF nb hu'
        exact ⟨j + 1, w', G, .next (stands.next hd) hw', hG, hGK, hu'', hn, .inl (Nat.succ_pos j)⟩
      · next hc =>
        split at h
        · cases h; obtain rfl := needs_same hc; exact ⟨0, d, F, .here, .refl F, hF, hu, fun _ => ⟨_, _, hc⟩, .inr (.inr ⟨_, _, hc⟩)⟩
        · cases h
      · cases h

theorem follow_sound [AnswersFilled answers] [AnswersGrow answers] {Q : Machine.Program} (stands : Stands P Q) {skip : Config (withAnswers p answers) H → Option (Config (withAnswers p answers) H)}
    (hskip : Skips Is K host HR Q skip) (hk : ∀ F, Lasts (HR F)) (hK : Knowledge.Closed (M := withAnswers p answers) K)
    (hH : ∀ F : Filling sorts, Filling.Knows (M := withAnswers p answers) F K → F.both = false → HostGoes H H' (to F) F (Both Is F) (HR F))
    {n : Nat} {seen : Store} {F : Filling sorts} {c w : Config (withAnswers p answers) H} {d : Config (withAnswers p answers) H'} (h : follow K skip P host true n seen c = some w)
    (hs : withinStore K seen.size seen = true) (hF : Filling.Knows (M := withAnswers p answers) F K) (nb : F.both = false)
    (hu : Under (M := withAnswers p answers) F (Both Is F) (HR F) c d) :
    ∃ w' G, Comes Q H' d w' ∧ G.unknown = F.unknown ∧ Filling.Knows (M := withAnswers p answers) G K ∧
      Under (M := withAnswers p answers) G (Both Is G) (HR G) w w' ∧ ∃ x f, K.step P H w = .needs x f :=
  let ⟨_, w', G, hw', hG, hGK, hu, hn, _⟩ := follow_marks stands hskip hk hK hH h hs hF nb hu
  ⟨w', G, hw'.comes, hG.unknown, hGK, hu, hn rfl⟩

/-- What is said of two hosts without anything beside the stores is said with nothing beside them, too. -/
theorem HostGoes.beside {F : Filling sorts} (hH : HostGoes H H' (to F) F (Filled F) (HR F)) : HostGoes (M := withAnswers p answers) H H' (to F) F (Both nothingBeside F) (HR F) := by
  rwa [← congrFun both_nothing F] at hH

/-- What waits for a choice waits there with any values in the place of the unknowns, too, and goes on alike with each choice. -/
theorem waits_under [AnswersFilled answers] {F : Filling sorts} (hF : Filling.Knows (M := withAnswers p answers) F K) (nb : F.both = false)
    (hH : HostGoes H H' (to F) F (Filled F) (HR F)) (hk : Lasts (HR F))
    {w x : Config (withAnswers p answers) H} {w' : Config (withAnswers p answers) H'} {f : H.Choice → Option (Config (withAnswers p answers) H)}
    (hn : K.step P H w = .needs x f) (hu : Under (M := withAnswers p answers) F (Filled F) (HR F) w w') :
    ∃ f', step P H' w' = .needs w' f' ∧ ∀ ch y, to F w.host w'.host ch y → (f y = none ∧ f' ch = none) ∨
      ∃ c d, f y = some c ∧ f' ch = some d ∧ Under (M := withAnswers p answers) F (Filled F) (HR F) c d := by
  obtain ⟨y, f', hd, -, hc⟩ := (step_goes P (fills p answers F) hF hH (Lasts.goesOn hk) hu fun both => Bool.noConfusion (both.symm.trans nb)).needs _ _ hn
  obtain rfl := needs_config hd
  obtain rfl := needs_same hn
  exact ⟨f', hd, hc⟩

end Exact

end Facts
