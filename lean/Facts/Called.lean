import EcmaEngine.Ends

/-!
# A call whose arguments are bound already

lean-web's `EndsIn` is for an algorithm that takes its arguments as they are. A built-in function with a rest parameter, such as `push`, gets a new List with them (§10.3.1). So here is the same from
there on: what a call ends with, when its parameters have these values.
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect

variable {M : Model}

/-- What a call of the algorithm `a` ends with, wherever it comes from, when `vs` are the values of its parameters. For a built-in function these are its *this* value, the NewTarget and its parameters. -/
def Called (P : Machine.Program) (H : HostOps M) (cx : List Ref) (ag : Ref) (σ : M.Store) (a : AlgId) (vs : List (Value M)) (Q : Value M → M.Store → Prop) : Prop :=
  ∃ q, P.def? a = some (.proc q) ∧ q.shortcut = none ∧ Ends P H cx ag anywhere σ q.id 0 (initialLocals vs q.size) Q

variable {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ : M.Store} {a : AlgId} {vs : List (Value M)} {Q Q₁ : Value M → M.Store → Prop}

/-- Where an algorithm takes its arguments as they are, that's the same. -/
theorem called_of_ends (h : EndsIn P H cx ag σ a vs Q) : Called P H cx ag σ a vs Q := let ⟨q, hd, hs, _, h⟩ := h; ⟨q, hd, hs, h⟩

theorem Called.imp (h : Called P H cx ag σ a vs Q₁) (hq : ∀ v τ, Q₁ v τ → Q v τ) : Called P H cx ag σ a vs Q := let ⟨q, hd, hs, h⟩ := h; ⟨q, hd, hs, h.imp hq⟩

end Facts
