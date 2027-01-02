import Base.Pauses
import Base.World

/-!
# `{A} code {B}`

`Runs P H ag Y a pc L dst A B` says what the algorithm `a` does from the instruction `pc` on: in every world that has the part `A`, whoever called it, it ends with a value and the part `B` in the place of `A`,
and nothing else has changed. Code can pause on the way, and then `Y` says what it gives away and what it gets back. Meanwhile others can change all the rest of the world.

Here are the rules that everything else is made of: a part that isn't used stays as it is (`Runs.frame`), a call (`Runs.call`), and the pause itself (`Runs.pause`).
-/

namespace Base

open Ecma Ecma.Machine

variable {M : Ecma.Model} {H : HostOps M} {P : Machine.Program} {ag : Ref}

/-- What code gives away when it pauses, and what it gets when it goes on. `State` links the two. -/
structure Gives (M : Ecma.Model) (H : HostOps M) where
  State : Type
  out : State → Value M → Says M H
  back : State → Value M → Says M H

/-- How an activation has ended. It returned, and `B` holds of its part. Or it paused: it gave away what `Y` says and kept the rest of its part; and when it gets back what `Y` says, in a world that may be another one by then
(`rest'` for `rest`), whoever calls it, it goes on to end like this again. -/
def Good (P : Machine.Program) (H : HostOps M) (ag : Ref) (Y : Gives M H) (B : Value M → Says M H) (rest : Part M H) (r : Out M × World M H) : Prop :=
  match r.1 with
  | .returns v => ∃ h, B v h ∧ Apart h rest ∧ In r.2 (h.and rest)
  | .yields v c saved => ∃ x given kept, Y.out x v given ∧ Apart given kept ∧ Apart (given.and kept) rest ∧ In r.2 ((given.and kept).and rest) ∧ ∃ e fs, saved = .resumed c e :: fs ∧
      ∀ u w' below back rest', Y.back x u back → Apart back kept → Apart (back.and kept) rest' → In w' ((back.and kept).and rest') →
        ∃ fs', deliver fs e u = some fs' ∧ ∃ r', resumed P H ag below fs' w' = some r' ∧ Good P H ag Y B rest' r'
coinductive_fixpoint

/-- **`{A} code {B}`** from a place in an algorithm: in every world that has the part `A`, whoever called. -/
def Runs (P : Machine.Program) (H : HostOps M) (ag : Ref) (Y : Gives M H) (a : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (A : Says M H) (B : Value M → Says M H) : Prop :=
  ∀ below w h rest, A h → Apart h rest → In w (h.and rest) → ∃ r, run P H ag below a pc L dst w = some r ∧ Good P H ag Y B rest r

theorem in_to {w : World M H} {a : Part M H} (h : In w a) : In (w.to w.store w.context) a := fun p c hp => by have := h p c hp; cases p <;> exact this

theorem Good.frame {Y : Gives M H} {B : Value M → Says M H} {F : Says M H} {g rest : Part M H} {r : Out M × World M H} (hg : F g) (ap : Apart g rest) (good : Good P H ag Y B (g.and rest) r) : Good P H ag Y (fun v => B v ∗ F) rest r := by
  refine Good.coinduct P H ag Y (fun v => B v ∗ F) (fun rest r => ∃ g, F g ∧ Apart g rest ∧ Good P H ag Y B (g.and rest) r) ?_ rest r ⟨g, hg, ap, good⟩
  rintro rest ⟨o, w⟩ ⟨g, hg, ap, good⟩
  rw [Good] at good
  cases o with
  | returns v =>
    obtain ⟨h, hb, hr, inn⟩ := good
    have ⟨hg', hr'⟩ := and_apart.1 hr
    exact ⟨h.and g, ⟨h, g, hg', rfl, hb, hg⟩, apart_and.2 ⟨hr', ap⟩, by rw [assoc]; exact inn⟩
  | yields v c saved =>
    obtain ⟨x, given, kept, out, gk, hr, inn, e, fs, hs, go⟩ := good
    have ⟨r₁, r₂⟩ := and_apart.1 hr
    have ⟨gg, kg⟩ := apart_and.1 r₁
    refine ⟨x, given, kept.and g, out, and_apart.2 ⟨gk, gg⟩, by rw [← assoc]; exact apart_and.2 ⟨r₂, ap⟩, by rw [← assoc, assoc]; exact inn, e, fs, hs, fun u w' below back rest' hb bk br inn' => ?_⟩
    have ⟨bk', bg⟩ := and_apart.1 bk
    rw [← assoc] at br inn'
    have ⟨br', gr⟩ := apart_and.1 br
    obtain ⟨fs', hd, r', hr', good'⟩ := go u w' below back (g.and rest') hb bk' (and_apart.2 ⟨apart_and.2 ⟨bg, kg⟩, br'⟩) (by rw [← assoc]; exact inn')
    exact ⟨fs', hd, r', hr', g, hg, gr, good'⟩

/-- **The frame rule, for code that pauses too:** what it doesn't use it still has at the end, whatever others did in the meantime. -/
theorem Runs.frame {Y : Gives M H} {a : AlgId} {pc dst : Nat} {L : Locals M} {A F : Says M H} {B : Value M → Says M H} (t : Runs P H ag Y a pc L dst A B) : Runs P H ag Y a pc L dst (A ∗ F) fun v => B v ∗ F := by
  rintro below w h rest ⟨x, g, xg, rfl, hx, hg⟩ away inn
  have ⟨xr, gr⟩ := apart_and.1 away
  obtain ⟨r, hr, good⟩ := t below w x (g.and rest) hx (and_apart.2 ⟨xg, xr⟩) (by rw [← assoc]; exact inn)
  exact ⟨r, hr, good.frame hg gr⟩

/-- **A call,** of code that pauses or doesn't. -/
theorem Runs.call {Y : Gives M H} {a : AlgId} {pc dst d : Nat} {L : Locals M} {l : Line} {q : Proc} {vs : List (Value M)} {A : Says M H} {B₁ B : Value M → Says M H} (hf : fetch P a pc = some l)
    (is : ∀ below (w : World M H) h rest, A h → In w (h.and rest) → one P ag below a pc L dst w.store w.context l.instr = .call d q vs w.store) (inner : Runs P H ag Y q.id 0 (initialLocals vs q.size) d A B₁)
    (next : ∀ v, Runs P H ag Y a (pc + 1) (setLocal L d v) dst (B₁ v) B) : Runs P H ag Y a pc L dst A B := fun below w h rest ha ap inn => by
  obtain ⟨⟨o, w₁⟩, hr, good⟩ := inner (.alg a (pc + 1) L dst :: below) (w.to w.store w.context) h rest ha ap (in_to inn)
  have shape := ((resumed_more P H ag).1 _ _ _ _ _ _ _ hr).2
  rw [Base.run, hf]
  simp only [is below w h rest ha inn, hr, Option.bind_eq_bind, Option.bind_some]
  cases o with
  | returns v => rw [Good] at good; obtain ⟨h', hb, ap', inn'⟩ := good; exact next v below w₁ h' rest hb ap' inn'
  | yields v c saved =>
    refine ⟨_, rfl, ?_⟩
    obtain ⟨e, fs, rfl, he⟩ := shape _ _ _ rfl
    refine Good.coinduct P H ag Y B (fun rest r => Good P H ag Y B rest r ∨ ∃ v c e fs w₁, r = (.yields v c (.resumed c e :: (fs ++ [.alg a (pc + 1) L dst])), w₁) ∧ endsAt d fs = true ∧ Good P H ag Y B₁ rest (.yields v c (.resumed c e :: fs), w₁)) ?_ _ _
      (.inr ⟨v, c, e, fs, w₁, rfl, he, good⟩)
    rintro rest r (g | ⟨v, c, e, fs, w₁, rfl, he, g⟩)
    · rw [Good] at g
      split at g
      · exact g
      · obtain ⟨x, given, kept, out, gk, hr, inn, e, fs, hs, go⟩ := g
        exact ⟨x, given, kept, out, gk, hr, inn, e, fs, hs, fun u w' below back rest' hb bk br inn' => let ⟨fs', hd, r', hr, g⟩ := go u w' below back rest' hb bk br inn'; ⟨fs', hd, r', hr, .inl g⟩⟩
    · rw [Good] at g
      obtain ⟨x, given, kept, out, gk, hr, inn, e', fs', hs, go⟩ := g
      cases hs
      refine ⟨x, given, kept, out, gk, hr, inn, e, fs ++ [.alg a (pc + 1) L dst], rfl, fun u w' below back rest' hb bk br inn' => ?_⟩
      obtain ⟨gs, hd, ⟨o, w₂⟩, hr, g⟩ := go u w' (.alg a (pc + 1) L dst :: below) back rest' hb bk br inn'
      cases fs with
      | nil => simp [endsAt] at he
      | cons f fs =>
        cases f with
        | resumed => simp [endsAt] at he
        | alg a₂ pc₂ L₂ d₂ =>
          cases hd
          have hd' : endsAt d (.alg a₂ pc₂ (setLocal L₂ e u) d₂ :: fs) = true := by cases fs <;> exact he
          obtain ⟨-, more⟩ := (resumed_more P H ag).2 _ _ _ _ hr
          obtain ⟨shape, more⟩ := more d hd'
          refine ⟨_, rfl, ?_⟩
          have eq := more a (pc + 1) L dst below rfl
          cases o with
          | returns v' =>
            rw [Good] at g
            obtain ⟨h', hb', ap', inn'⟩ := g
            obtain ⟨r, hr', gr⟩ := next v' below w₂ h' rest' hb' ap' inn'
            exact ⟨r, by rw [← hr', ← resumed_one]; exact eq, .inl gr⟩
          | yields v' c' saved' =>
            obtain ⟨e₂, fs₂, rfl, he₂⟩ := shape _ _ _ rfl
            exact ⟨_, eq, .inr ⟨v', c', e₂, fs₂, w₂, rfl, he₂, g⟩⟩

/-- **The pause itself** (`yield`, `await`): the code gives away `Y.out x v`, keeps `K`, and goes on with `Y.back x u` and `K`. -/
theorem Runs.pause {Y : Gives M H} {a : AlgId} {pc dst d : Nat} {L : Locals M} {l : Line} {v : Value M} {c : Ref} {x : Y.State} {K : Says M H} {B : Value M → Says M H} (hf : fetch P a pc = some l)
    (is : ∀ below (w : World M H) h rest, (Y.out x v ∗ K) h → In w (h.and rest) → one P ag below a pc L dst w.store w.context l.instr = .out (.yields v c [.resumed c d, .alg a (pc + 1) L dst]) w.store w.context)
    (next : ∀ u, Runs P H ag Y a (pc + 1) (setLocal L d u) dst (Y.back x u ∗ K) B) : Runs P H ag Y a pc L dst (Y.out x v ∗ K) B := fun below w h rest ha ap inn => by
  rw [Base.run, hf]
  simp only [is below w h rest ha inn]
  refine ⟨_, rfl, ?_⟩
  obtain ⟨given, kept, gk, rfl, out, hk⟩ := ha
  rw [Good]
  refine ⟨x, given, kept, out, gk, ap, in_to inn, d, _, rfl, fun u w' below' back rest' hb bk br inn' => ⟨_, rfl, ?_⟩⟩
  rw [resumed_one]
  exact next u below' w' (back.and kept) rest' ⟨back, kept, bk, rfl, hb, hk⟩ br inn'

/-- What is known can be used in a weaker form. -/
theorem Runs.conseq {Y : Gives M H} {a : AlgId} {pc dst : Nat} {L : Locals M} {A A' : Says M H} {B : Value M → Says M H} (pre : ∀ h, A' h → A h) (t : Runs P H ag Y a pc L dst A B) : Runs P H ag Y a pc L dst A' B :=
  fun below w h rest ha => t below w h rest (pre h ha)
end Base
