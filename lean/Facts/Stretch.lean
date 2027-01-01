import Facts.Follow

/-!
# A run with unknowns up to its next place

`Knowledge.stretch` goes on until the run is over, needs a choice, or comes to a step that somebody wants to see, such as a call whose result is given in another way than
by its steps. `stretch_sound` says that the real run comes to the same place, whatever the unknowns are, as `follow_marks` does for a choice alone (spec 025 FR2, FR5).
-/

namespace Facts

open Ecma Ecma.Machine

/-- Where a run comes to. -/
inductive Halt (C : Type) where
  /-- the next step needs a choice -/
  | waits (c : C)
  /-- the next step is one that somebody wants to see -/
  | sees (c : C)
  /-- the run is over -/
  | ends (c : C)

/-- Where a run comes to, if it gets there within the budget. `wants` says which steps somebody wants to see. After a call that has a summary `look` says whether it can
go on. -/
def Knowledge.stretch {M : Model} {H : HostOps M} {Seen : Type} (K : Knowledge M.toSorts) (ss : List (Summary M)) (P : Machine.Program) (wants : Config M H → Bool)
    (look : Seen → Config M H → Option Seen) : (budget : Nat) → Seen → Config M H → Option (Halt (Config M H))
  | 0, _, _ => none
  | n + 1, seen, c => match wants c with
    | true => some (.sees c)
    | false => match K.call ss P c with
      | some c => match look seen c with
        | some seen => K.stretch ss P wants look n seen c
        | none => none
      | none => match K.step P H c with
        | .next c => K.stretch ss P wants look n seen c
        | .needs c _ => some (.waits c)
        | .done _ c => some (.ends c)
        | .stop _ _ => none

namespace Exact

open EcmaEngine

variable {p : Profile} {answers : Answers} {H H' : HostOps (withAnswers p answers)}

/-- The real run from `d` comes to the same place, with the unknowns filled in. What they are is the same as before, and only the cells can be elsewhere. -/
inductive Halts (P : Machine.Program) (HR : Filling sorts → Nat → Nat → H.State → H'.State → Prop) (K : Knowledge sorts) (wants : Config (withAnswers p answers) H → Bool) (F : Filling sorts)
    (d : Config (withAnswers p answers) H') : Halt (Config (withAnswers p answers) H) → Prop where
  | waits {w x : Config (withAnswers p answers) H} {w' : Config (withAnswers p answers) H'} {G : Filling sorts} {f : H.Choice → Option (Config (withAnswers p answers) H)} (hd : Comes P H' d w')
      (hG : F.Moved G) (hK : Filling.Knows (M := withAnswers p answers) G K) (hu : Under (M := withAnswers p answers) G (Filled G) (HR G) w w') (hn : K.step P H w = .needs x f) :
      Halts P HR K wants F d (.waits w)
  | sees {w : Config (withAnswers p answers) H} {w' : Config (withAnswers p answers) H'} {G : Filling sorts} (hd : Comes P H' d w') (hG : F.Moved G)
      (hK : Filling.Knows (M := withAnswers p answers) G K) (hu : Under (M := withAnswers p answers) G (Filled G) (HR G) w w') (is : wants w = true) : Halts P HR K wants F d (.sees w)
  | ends {c : Config (withAnswers p answers) H} {w' d' : Config (withAnswers p answers) H'} {G : Filling sorts} {v : Val sorts} (hd : Comes P H' d w') (hs : step P H' w' = .done v d')
      (hG : F.Moved G) (hK : Filling.Knows (M := withAnswers p answers) G K) (hu : Under (M := withAnswers p answers) G (Filled G) (HR G) c d') : Halts P HR K wants F d (.ends c)

variable {P : Machine.Program} {K : Knowledge sorts} {HR : Filling sorts → Nat → Nat → H.State → H'.State → Prop} {wants : Config (withAnswers p answers) H → Bool}

/-- What comes before without a choice changes nothing. -/
theorem Halts.before {F G : Filling sorts} {d d' : Config (withAnswers p answers) H'} {x : Halt (Config (withAnswers p answers) H)} (hd : Comes P H' d d') (hG : F.Moved G)
    (h : Halts P HR K wants G d' x) : Halts P HR K wants F d x := by
  cases h with
  | waits hd' hG' hK hu hn => exact .waits (hd.trans hd') (hG.trans hG') hK hu hn
  | sees hd' hG' hK hu is => exact .sees (hd.trans hd') (hG.trans hG') hK hu is
  | ends hd' hs hG' hK hu => exact .ends (hd.trans hd') hs (hG.trans hG') hK hu

variable {to : Filling sorts → H.State → H'.State → H'.Choice → H.Choice → Prop} {ss : List (Summary (withAnswers p answers))} {host : Nat → H.State → Bool}

/-- spec 025 FR2, FR5: where the run with unknowns comes to, the real one does, too, whatever the unknowns are. -/
theorem stretch_sound [AnswersFilled answers] [AnswersGrow answers] (hss : ∀ s ∈ ss, s.Right P) (hk : ∀ F, Lasts (HR F)) (ht : HostAgrees K host HR) (hK : Knowledge.Closed (M := withAnswers p answers) K)
    (hH : ∀ F : Filling sorts, Filling.Knows (M := withAnswers p answers) F K → F.both = false → HostGoes H H' (to F) F (Filled F) (HR F)) :
    ∀ {n : Nat} {seen : Store} {F : Filling sorts} {c : Config (withAnswers p answers) H} {x : Halt (Config (withAnswers p answers) H)} {d : Config (withAnswers p answers) H'},
      K.stretch ss P wants (fun seen c => match withinFrom K host seen c with | true => some c.store | false => none) n seen c = some x → withinStore K seen.size seen = true →
      Filling.Knows (M := withAnswers p answers) F K → F.both = false → Under (M := withAnswers p answers) F (Filled F) (HR F) c d → Halts P HR K wants F d x
  | 0, _, _, _, _, _, h, _, _, _, _ => by cases h
  | n + 1, seen, F, c, x, d, h, hs, hF, nb, hu => by
    simp only [Knowledge.stretch] at h
    split at h
    · next is => cases h; exact .sees .here (.refl F) hF hu is
    · split at h
      · next c' hc =>
        split at h
        · next hw =>
          split at hw
          case h_2 => cases hw
          next hw' =>
          cases hw
          have hw := withinFrom_sound hs (.refl K) hw'
          have hs' : withinStore K c'.store.size c'.store = true := by simp only [within, Bool.and_eq_true] at hw; exact hw.1.1.1.1
          obtain ⟨_, d', G, hd, hG, hGK, hu'⟩ := call_goes (Is := nothingBeside) hss hk ht hK hF hc hw { hu with store := nothing_beside.2 hu.store }
          have hu' : Under (M := withAnswers p answers) G (Filled G) (HR G) c' d' := { hu' with store := nothing_beside.1 hu'.store }
          exact (stretch_sound hss hk ht hK hH h hs' hGK (hG.both.trans nb) hu').before hd.comes hG
        · cases h
      · have hg := step_goes P (fills p answers F) hF (hH F hF nb) (Lasts.goesOn (hk F)) hu fun both => Bool.noConfusion (both.symm.trans nb)
        split at h
        · next hc =>
          obtain ⟨d', hd, hu'⟩ := hg.next _ hc
          exact (stretch_sound hss hk ht hK hH h hs hF nb hu').before (.next hd .here) (.refl F)
        · next hc => cases h; obtain rfl := needs_same hc; exact .waits .here (.refl F) hF hu hc
        · next hc => cases h; obtain ⟨d', hd, hu'⟩ := hg.done _ _ hc; exact .ends .here hd (.refl F) hF hu'
        · cases h

end Exact

end Facts
