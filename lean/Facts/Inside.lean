import Facts.Step

/-!
# A host inside of another one

Hosts have parts in common. Each page on lean-web's test host has its promise jobs, and a shell has all that its page has. `answerInside` is the answer of a part, with
the state where the whole has it, and `AnswersAlike.inside` says that two wholes go alike where their parts do.
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop}

theorem AnswersAlike.imp {State State' Choice Choice' : Type} {to : Choice' → Choice → Prop} {HR HR' : State → State' → Prop} {x : HostAnswer M State Choice}
    {y : HostAnswer M State' Choice'} (h : AnswersAlike to F R HR x y) (hi : ∀ {s t}, HR s t → HR' s t) : AnswersAlike to F R HR' x y := by
  cases h with
  | value hR hh => exact .value hR (hi hh)
  | call hR hh => exact .call hR (hi hh)
  | stop hy => exact .stop hy
  | choose h =>
    exact .choose fun ch x hx => (h ch x hx).imp id fun ⟨v, σ, τ, s, t, h₁, h₂, hR, hh⟩ => ⟨v, σ, τ, s, t, h₁, h₂, hR, hi hh⟩

/-- The answer of a host that is a part of another one, when `f` puts its state where it is in that one's. -/
def answerInside {State State' Choice : Type} (f : State → State') : HostAnswer M State Choice → HostAnswer M State' Choice
  | .value v σ s => .value v σ (f s)
  | .call alg args σ s => .call alg args σ (f s)
  | .choose answer => .choose fun ch => (answer ch).map fun (v, σ, s) => (v, σ, f s)
  | .stop why => .stop why

/-- One that only changes the state back to itself is the answer itself. -/
theorem answerInside_id {State Choice : Type} (x : HostAnswer M State Choice) : answerInside id x = x := by
  cases x with
  | choose answer => exact congrArg HostAnswer.choose (funext fun ch => Option.map_id')
  | _ => rfl

theorem AnswersAlike.inside {State State' Whole Whole' Choice Choice' : Type} {to : Choice' → Choice → Prop} {HR : State → State' → Prop} {HR' : Whole → Whole' → Prop}
    {x : HostAnswer M State Choice} {y : HostAnswer M State' Choice'} (h : AnswersAlike to F R HR x y) {f : State → Whole} {g : State' → Whole'}
    (hf : ∀ {s t}, HR s t → HR' (f s) (g t)) : AnswersAlike to F R HR' (answerInside f x) (answerInside g y) := by
  cases h with
  | value hR hh => exact .value hR (hf hh)
  | call hR hh => exact .call hR (hf hh)
  | stop hy => exact .stop fun both => by rw [hy both]; rfl
  | choose h =>
    refine .choose fun ch x hx => ?_
    rcases h ch x hx with ⟨h₁, h₂⟩ | ⟨v, σ, τ, s, t, h₁, h₂, hR, hh⟩
    · exact .inl ⟨by rw [h₁]; rfl, by rw [h₂]; rfl⟩
    · exact .inr ⟨v, σ, τ, f s, g t, by rw [h₁]; rfl, by rw [h₂]; rfl, hR, hf hh⟩

/-- The same where the real host is the whole itself. -/
theorem AnswersAlike.part {State State' Whole Choice Choice' : Type} {to : Choice' → Choice → Prop} {HR : State → State' → Prop} {HR' : Whole → State' → Prop}
    {x : HostAnswer M State Choice} {y : HostAnswer M State' Choice'} (h : AnswersAlike to F R HR x y) {f : State → Whole} (hf : ∀ {s t}, HR s t → HR' (f s) t) :
    AnswersAlike to F R HR' (answerInside f x) y :=
  answerInside_id y ▸ h.inside (f := f) (g := id) hf

end Facts
