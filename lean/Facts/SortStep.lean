import Facts.Sorting

/-!
# A run with unknowns goes on behind a sort

Where `SortItems` is called, a run with unknowns doesn't take steps of an engine. It runs the comparison for each two elements (`sortsTo`), puts the sorted List in its place, and goes on
behind the call (`sortCall`, spec 028 FR4). That is one of the things that `follow` may take in the place of steps (`sort_skips`), for every engine that does what the standard asks.
-/

namespace Facts.Exact

open Ecma Ecma.Machine EcmaEngine EcmaEngine.ShortcutCorrect

variable {p : Profile} {answers : Answers} {H H' : HostOps (withAnswers p answers)}

/-- The configuration behind a call of `SortItems`, when what comes of it is known: with the elements in order, in the same List. `most` is how many elements there can be, and `budget` how many
steps a comparison can take. -/
def sortCall (K : Knowledge sorts) (ss : List (Summary (withAnswers p answers))) (P : Machine.Program) (most budget : Nat) (c : Config (withAnswers p answers) H) :
    Option (Config (withAnswers p answers) H) :=
  match c with
  | ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩ => match fetch P alg pc with
    | some ⟨_, .call d (.alg f) args⟩ => match Nat.beq f n%"SortItems" with
      | true => match K.evalArgs (M := withAnswers p answers) ⟨P, fs, cx, ag⟩ L args σ with
        | .ok [.list r, .closure a caps] σ' => match P.def? a with
          | some (.proc q) =>
            let τ : Store := σ'
            match !isBehaviour P a && q.shortcut.isNone && takes q (caps.length + 2) && !K.fixes r && (τ.cell? r).isSome &&
                withinStore K τ.size τ && cx.all (fun r => Nat.blt r τ.size) && Nat.blt ag τ.size && quiet (M := withAnswers p answers) P (.alg alg (pc + 1) L dst :: fs) &&
                (.alg alg (pc + 1) L dst :: fs).all fun f => !K.isHidden (aliasOf (M := withAnswers p answers) P n%"catchEnv" f) with
            | true => match sortsTo K ss P most budget cx ag τ (τ.elems r).toList q caps with
              | some new => some ⟨.alg alg (pc + 1) (setLocal L d (.normal (.enum n%"unused"))) dst :: fs, cx, ag, τ.setElems r new, h, k + 1⟩
              | none => none
            | false => none
          | _ => none
        | _ => none
      | false => none
    | _ => none
  | _ => none

/-- What is called at most in a run with unknowns: a call that has a summary, or a sort. -/
def callOrSort (K : Knowledge sorts) (ss : List (Summary (withAnswers p answers))) (P : Machine.Program) (most budget : Nat) (c : Config (withAnswers p answers) H) :
    Option (Config (withAnswers p answers) H) :=
  match K.call ss P c with
  | some c => some c
  | none => sortCall K ss P most budget c

section
variable {Is : Beside} {K : Knowledge sorts} {host : Nat → H.State → Bool} {HR : Filling sorts → Nat → Nat → H.State → H'.State → Prop} {Q : Machine.Program}
  {f g : Config (withAnswers p answers) H → Option (Config (withAnswers p answers) H)}

/-- Activations that make no difference in one program make none in every program that it stands for. -/
theorem quiet_stands {M : Model} {P Q : Machine.Program} (stands : Stands P Q) {fs : List (Frame M.toSorts)} (h : quiet P fs = true) : quiet Q fs = true := by
  refine List.all_eq_true.2 fun q hq => ?_
  have h := List.all_eq_true.1 h q hq
  cases q with
  | caught =>
    refine List.all_eq_true.2 fun f hf => ?_
    have h := List.all_eq_true.1 (show fs.all _ = true from h) f hf
    cases f with
    | resumed => rfl
    | alg a pc L d => rw [stands.alias (.inr (.inl (Nat.beq_refl _))) pc L d]; exact h
  | _ => exact h

/-- Two things that may stand in the place of steps, one after the other. -/
theorem Skips.orElse (hf : Skips (p := p) (answers := answers) (H := H) (H' := H') Is K host HR Q f) (hg : Skips (p := p) (answers := answers) (H := H) (H' := H') Is K host HR Q g) :
    Skips (p := p) (answers := answers) (H := H) (H' := H') Is K host HR Q fun c => match f c with | some c => some c | none => g c := by
  intro F hF nb seen c c' d h hs hw hu
  cases hc : f c with
  | some c₁ => simp only [hc] at h; cases h; exact hf hF nb hc hs hw hu
  | none => simp only [hc] at h; exact hg hF nb h hs hw hu

/-- spec 028 FR4: a sort may stand in the place of an engine's steps, when the engine sorts as the standard asks. -/
theorem sort_skips {P : Machine.Program} (stands : Stands P Q) [AnswersFilled answers] [AnswersGrow answers] {ss : List (Summary (withAnswers p answers))} (sorts_ : SortsAsAsked p answers Q)
    (hss : ∀ s ∈ ss, s.Right Q) (hk : ∀ F, Lasts (HR F)) (ht : HostAgrees K host HR) (hK : Knowledge.Closed (M := withAnswers p answers) K) {most budget : Nat} :
    Skips (p := p) (answers := answers) (H := H) (H' := H') Is K host HR Q (sortCall K ss P most budget) := by
  intro F hF nb seen c c' d hc hseen hw hu
  have hs : Fills (withAnswers p answers) F (Both Is F) := fills_kept p answers Is.cells (Is.so F.unknown F.marks) F
  have hw := withinFrom_sound hseen (.refl K) hw
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  obtain ⟨gs, dx, bg, τ₀, h', k'⟩ := d
  obtain ⟨hf, hx, ha, hR₀, hh⟩ := hu
  simp only at hf hx ha hR₀ hh
  subst hf hx ha
  unfold sortCall at hc
  split at hc
  case h_2 => cases hc
  next alg pc L dst fs cx ag σ h k e =>
  cases e
  split at hc
  case h_2 => cases hc
  next p' d f args hl =>
  split at hc
  case h_2 => cases hc
  next hname =>
  obtain rfl := Nat.eq_of_beq_eq_true hname
  have he := evalArgs_alike (E := ⟨P, fs, cx, ag⟩) (L := L) hs hF args hR₀
  split at hc
  case h_2 => cases hc
  next r a caps σ' hv =>
  obtain ⟨τ, hy, hR⟩ := he.of_ok hv
  split at hc
  case h_2 => cases hc
  next q hq =>
  simp only at hc
  split at hc
  case h_2 => cases hc
  next hb =>
  split at hc
  case h_2 => cases hc
  next new hnew =>
  cases hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨plain, known⟩, params⟩, fixed⟩, hr⟩, hstore⟩, hcx⟩, hag⟩, hquiet⟩, hidden⟩ := hb
  have plain : isBehaviour P a = false := by simpa only [Bool.not_eq_true'] using plain
  have known := Option.isNone_iff_eq_none.1 known
  obtain ⟨c₀, hσ⟩ := Option.isSome_iff_exists.1 hr
  have hr : (r : Nat) < Store.size σ' := Nat.lt_of_not_le fun hle => by rw [show Store.cell? σ' r = none from Memory.get?_none _ hle] at hσ; cases hσ
  have quiet_ : quiet (M := withAnswers p answers) Q (.alg alg (pc + 1) (F.locals L) dst :: fs.map F.frame) = true := quiet_stands stands (quiet_frames hF hquiet hidden)
  obtain ⟨q', hq', hshort, hparams, j, τ', grows, goes⟩ := sortsTo_right (H := H') stands sorts_ hss hF hK nb hR.filled hstore hcx hag hr plain hq known params hnew (d := d) quiet_
  -- the call itself is one step of the engine
  obtain ⟨defs, index, rfl⟩ := stands.rest
  have hl' : fetch (P.having defs index) alg pc = some ⟨p', .call d (.alg n%"SortItems") args⟩ := by
    unfold fetch at hl ⊢
    split at hl
    · next q hq => rw [stands.has hq]; exact hl
    · cases hl
  have hy' : evalArgs (M := withAnswers p answers) ⟨P.having defs index, fs.map F.frame, cx.map F.addr, F.addr ag⟩ (F.locals L) args τ₀ = .ok [.list (F.addr r), F.val (.closure a caps)] τ := by
    have over := evalArgs_over (M := withAnswers p answers) stands (fs := fs.map F.frame) (gs := fs.map F.frame) (cx := cx.map F.addr) (ag := F.addr ag) (F.locals L) args τ₀
      fun q _ => stands.sees _ q
    cases over with
    | of_eq e => exact e.trans hy
    | fails e => exact nomatch e.symm.trans hy
  have first : GoesTo (M := withAnswers p answers) (P.having defs index) H' (cx.map F.addr) (F.addr ag) 1 (.alg alg pc (F.locals L) dst :: fs.map F.frame) τ₀
      (.alg q'.id 0 (initialLocals (M := withAnswers p answers) [.list (F.addr r), F.val (.closure a caps)] q'.size) d :: .alg alg (pc + 1) (F.locals L) dst :: fs.map F.frame) τ :=
    goes_to hl' hy' rfl rfl hq' (by rw [hparams]; rfl) (by unfold Proc.known; rw [hshort])
  -- the stores behind the sort
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, Store.cell? τ (F.addr r) = some c₀ := by
    have hcell := hR.filled.cells r
    rw [hσ] at hcell
    cases hd : Store.cell? τ (F.addr r) with
    | none => rw [hd] at hcell; cases hcell
    | some c₁ => exact ⟨c₁, rfl⟩
  obtain ⟨row, hrow, grows⟩ := grows.grows hc₀
  have sorted_ : Both Is F (Store.setElems σ' r new) (Store.change (fun c => c.withElems row) τ (F.addr r)) :=
    hR.change (hF.may fixed) (hR.filled.changeElems r (hF.may fixed) (fun _ => .ofList new) (fun _ => row) fun _ _ _ => by rw [hrow, Row.toList_ofList])
  simp only [within, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨hstore', hfs⟩, hcx'⟩, hagent⟩, hhost⟩ := hw
  obtain ⟨G, moved, hA, hR'⟩ := sorted_.later (K := K) grows hstore' hF.unknown_ne
  have hu : Under (M := withAnswers p answers) F (fun _ _ => True) (HR F)
      (⟨.alg alg (pc + 1) (setLocal L d (.normal (.enum n%"unused"))) dst :: fs, cx, ag, Store.setElems σ' r new, h, k + 1⟩ : Config (withAnswers p answers) H)
      (⟨.alg alg (pc + 1) (setLocal (F.locals L) d (.normal (.enum n%"unused"))) dst :: fs.map F.frame, cx.map F.addr, F.addr ag, τ', h', k' + (1 + j)⟩ : Config (withAnswers p answers) H') :=
    ⟨congrArg (fun L => Frame.alg alg (pc + 1) L dst :: fs.map F.frame) (F.setLocal_locals L d (.normal (.enum n%"unused"))), rfl, rfl, trivial, by rw [← Nat.add_assoc]; exact hk _ j hh⟩
  refine ⟨j, _, G, (comes_of_goes (first.trans goes) h' k').cast (Nat.add_comm 1 j), moved, hF.moved hK moved, ?_⟩
  exact ⟨hu.frames.trans (hA.frames hfs), hu.context.trans (context_agree hA hcx'), hu.agent.trans (hA.addr _ (by simpa only [Nat.blt_eq] using hagent)), hR',
    ht hA moved.unknown.symm hhost hu.host⟩

end

end Facts.Exact
