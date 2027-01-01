import Facts.Below
import Facts.Counted

/-!
# A piece of a run that asks nobody

A piece of a run can be run alone: without what is below it, and without a host (`nobody`). Each step that goes on there goes on alike in the real run, whatever its host is and has, and after
any number of steps (`likewise_step`), and with any activations below that make no difference (`step_over`, spec 020 FR5). So where the piece ends with a value, every real run goes on with
that value in the activation below it (`alone_ends`).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model}

/-- A host that does nothing: who calls it is refused. -/
@[reducible] def nobody : HostOps M where
  State := Unit
  Choice := Empty
  op _ _ _ _ _ := .stop (.unsupported n%"#unknown")

/-- A configuration without a host, in a run that has one. -/
def _root_.Ecma.Machine.Config.with (c : Config M nobody) {H : HostOps M} (h : H.State) (k : Nat) : Config M H := ⟨c.frames, c.context, c.agent, c.store, h, k⟩

/-- What a step gives with another host. Of a stop it is said only at a limit, and nothing where a host was asked. -/
def Likewise {H : HostOps M} (h : H.State) (k : Nat) (x : StepResult M nobody) (y : StepResult M H) : Prop :=
  match x with
  | .next c => y = .next (c.with h k)
  | .done v c => y = .done v (c.with h k)
  | .stop (.limit which) c => y = .stop (.limit which) (c.with h k)
  | _ => True

section
variable {H : HostOps M} (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (h : H.State) (j k : Nat) (p : Notation.StepPath)

theorem likewise_return (v : Value M) (σ : M.Store) : Likewise h k (returnValue dst fs cx ag () j v σ) (returnValue dst fs cx ag h k v σ) := by
  unfold returnValue; cases deliver fs dst v <;> rfl

theorem likewise_stop (why : Fault) (σ : M.Store) : Likewise h k (stopHere alg pc L dst fs cx ag () j p why σ) (stopHere alg pc L dst fs cx ag h k p why σ) := by
  cases why <;> first | rfl | trivial

/-- Ends a goal where both do the same. -/
macro "likewise" : tactic => `(tactic| first | rfl | trivial | exact likewise_stop .. | exact likewise_return ..)

theorem likewise_call (E : Env M) (d : Nat) (f : Callee) (σ₀ : M.Store) (x : Res M (List (Value M))) :
    Likewise h k (callWith alg pc L dst fs cx ag j p E nobody () d f σ₀ x) (callWith alg pc L dst fs cx ag k p E H h d f σ₀ x) := by
  cases x with
  | fail => exact likewise_stop ..
  | ok vs σ =>
    simp only [callWith]
    cases tooMuch σ cx f vs with
    | some which =>
      simp only
      cases callError E which alg σ <;> likewise
    | none =>
      simp only
      cases resolve E σ f vs with
      | error => exact likewise_stop ..
      | ok t =>
        simp only [enter]
        cases E.prog.def? t.alg with
        | none => exact likewise_stop ..
        | some df => cases df with
          | host => trivial
          | proc q =>
            simp only
            cases bindArgs t.lenient q.params t.args σ with
            | fail => exact likewise_stop ..
            | ok ws σ =>
              simp only [asked]
              rcases q.known E.prog cx ag ws σ with ⟨_ | v, σ⟩ <;> rfl

theorem likewise_exec (E : Env M) (σ : M.Store) (i : Instr) : Likewise h k (exec alg pc L dst fs cx ag j p nobody () E σ i) (exec alg pc L dst fs cx ag k p H h E σ i) := by
  cases i with
  | call d f args => exact likewise_call alg pc L dst fs cx ag h j k p E d f σ _
  | eval d e => simp only [exec]; cases eval E L e σ <;> likewise
  | ret e => simp only [exec]; cases eval E L e σ <;> likewise
  | returnIfAbrupt d e =>
    simp only [exec]
    cases eval E L e σ with
    | fail => likewise
    | ok v σ => cases v <;> first
      | likewise
      | (simp only [unwrapped]; split <;> likewise)
  | mustBeNormal d e =>
    simp only [exec]
    cases eval E L e σ with
    | fail => likewise
    | ok v σ => cases v <;> first
      | likewise
      | (next t v w => simp only [normalOnly]; cases Nat.beq t n%"normal" <;> cases limitOf t w <;> likewise)
  | setField r f e =>
    simp only [exec]
    cases evalAll E L [r, e] σ with
    | fail => likewise
    | ok vs σ => simp only [putInField]; (repeat' split) <;> likewise
  | setElem l i e =>
    simp only [exec]
    cases evalAll E L [l, i, e] σ with
    | fail => likewise
    | ok vs σ => simp only [putInList]; (repeat' split) <;> likewise
  | act a args =>
    simp only [exec]
    cases evalArgs E L args σ with
    | fail => likewise
    | ok vs σ => simp only [actOn]; cases Act.run a E vs σ cx <;> likewise
  | jump | loop => rfl
  | next x r skip => simp only [exec, nextOf]; split <;> likewise
  | nextSuch x r c skip =>
    simp only [exec]
    cases seekNext E c x r _ L σ with
    | fail => likewise
    | ok q σ => obtain ⟨o, L'⟩ := q; cases o <;> likewise
  | first x r xs c skip =>
    simp only [exec]
    cases lookForFirst E L x r xs c σ with
    | fail => likewise
    | ok q σ => obtain ⟨o, L'⟩ := q; cases o <;> likewise
  | search what d x xs c =>
    simp only [exec]
    cases lookFor E L what x xs c σ with
    | fail => likewise
    | ok q σ => simp only [searched]; cases what.answer q <;> likewise
  | branch t skip =>
    simp only [exec]
    cases test E L t σ with
    | fail => likewise
    | ok b σ => cases b <;> likewise
  | assert t =>
    simp only [exec]
    cases test E L t σ with
    | fail => likewise
    | ok b σ => cases b <;> likewise
  | resume d c v =>
    simp only [exec]
    cases evalAll E L [c, v] σ with
    | fail => likewise
    | ok vs σ => simp only [resumeWith, runContext]; (repeat' split) <;> likewise
  | suspend d r v c =>
    simp only [exec]
    cases evalAll E L [r, v, c] σ with
    | fail => likewise
    | ok vs σ => simp only [suspendWith]; (repeat' split) <;> likewise
  | unsupported => trivial

end

/-- spec 020 FR5: a step that asks no host is the same one with every host. -/
theorem likewise_step {H : HostOps M} (P : Machine.Program) (c : Config M nobody) (h : H.State) (k : Nat) : Likewise h (k + 1) (step P nobody c) (step P H (c.with h k)) := by
  obtain ⟨fs, cx, ag, σ, _, j⟩ := c
  rcases fs with _ | ⟨f, fs⟩
  · trivial
  cases f with
  | resumed => trivial
  | alg a pc L dst =>
    show Likewise h (k + 1) (runLine P nobody a pc L dst fs cx ag σ () j (fetch P a pc)) (runLine P H a pc L dst fs cx ag σ h k (fetch P a pc))
    cases fetch P a pc with
    | none => trivial
    | some l =>
      obtain ⟨p, i⟩ := l
      simp only [runLine]
      have he := likewise_exec (H := H) a pc L dst fs cx ag h (j + 1) (k + 1) p ⟨P, fs, cx, ag⟩ σ i
      generalize exec a pc L dst fs cx ag (j + 1) p nobody () ⟨P, fs, cx, ag⟩ σ i = x, exec a pc L dst fs cx ag (k + 1) p H h ⟨P, fs, cx, ag⟩ σ i = y at he
      cases x with
      | next c => rw [show y = _ from he]; rfl
      | done v c => rw [show y = _ from he]; rfl
      | needs => trivial
      | stop why c =>
        cases why with
        | limit which =>
          rw [show y = _ from he]
          simp only [seenByProgram]
          rw [show limitError P which (c.with h (k + 1)) = limitError P which c from rfl]
          cases limitError P which c with
          | none => rfl
          | some q => obtain ⟨e, σ', rest, d⟩ := q; exact likewise_return ..
        | _ => trivial

/-- What a piece of a run gives that is run alone, if it ends within `n` steps, with the stack of contexts and the store that it leaves. Nobody may look for garbage, since what is below
could hold some of it. -/
def endsAlone (P : Machine.Program) : (n : Nat) → Config M nobody → Option (Value M × List Ref × M.Store)
  | 0, _ => none
  | n + 1, c => match nextAsks P c .garbage with
    | true => none
    | false => match step P nobody c with
      | .next c => endsAlone P n c
      | .done v c => some (v, c.context, c.store)
      | _ => none

/-- spec 020 FR5: where a piece of a run ends that is run alone, every real run comes to its end, too, with the same value. The activation below it gets that in the local `to`. -/
theorem alone_ends {P Q : Machine.Program} (stands : Stands P Q) {H : HostOps M} (to : Nat) {a : AlgId} {pc : Nat} {L : Locals M} {dst : Nat} {below : List (Frame M.toSorts)}
    (hq : quiet Q (.alg a pc L dst :: below) = true) : ∀ {n : Nat} {c : Config M nobody} {v : Value M} {cx : List Ref} {σ : M.Store}, endsAlone P n c = some (v, cx, σ) →
    ∃ k, ∀ (h : H.State) (m j : Nat) (cs : List H.Choice), run (k + j) Q H ((c.with h m).onto to (.alg a pc L dst :: below)) cs =
      run j Q H ⟨.alg a pc (setLocal L to v) dst :: below, cx, c.agent, σ, h, m + k⟩ cs
  | 0, _, _, _, _, he => by cases he
  | n + 1, c, v, cx, σ, he => by
    unfold endsAlone at he
    split at he
    · cases he
    next no =>
    have over (h : H.State) (m : Nat) := step_onto stands (c := c.with (H := H) h m) to (below := .alg a pc L dst :: below) fun q hq' => quiet_about hq q fun e => by
      subst e
      rw [show nextAsks P (c.with (H := H) h m) .garbage = nextAsks P c .garbage from rfl, no] at hq'
      cases hq'
    split at he
    · next c' hc =>
      have agent : c'.agent = c.agent := by have := counted_step P c; rw [hc] at this; exact this.1
      obtain ⟨k, rest⟩ := alone_ends stands (H := H) to hq he
      refine ⟨k + 1, fun h m j cs => ?_⟩
      have hs : step P H (c.with h m) = .next (c'.with h (m + 1)) := by have := likewise_step (H := H) P c h m; rwa [hc] at this
      have hy := over h m
      rw [hs] at hy
      generalize hg : step Q H ((c.with h m).onto to (.alg a pc L dst :: below)) = y at hy
      cases hy
      rw [show k + 1 + j = k + j + 1 by omega]
      have one : run (k + j + 1) Q H ((c.with h m).onto to (.alg a pc L dst :: below)) cs = run (k + j) Q H ((c'.with h (m + 1)).onto to (.alg a pc L dst :: below)) cs := by
        simp only [run, hg]
      rw [one, rest, agent, show m + 1 + k = m + (k + 1) by omega]
    · next v' c' hc =>
      cases he
      have agent : c'.agent = c.agent := by have := counted_step P c; rw [hc] at this; exact this.1
      refine ⟨1, fun h m j cs => ?_⟩
      have hs : step P H (c.with h m) = .done v (c'.with h (m + 1)) := by have := likewise_step (H := H) P c h m; rwa [hc] at this
      have hy := over h m
      rw [hs] at hy
      generalize hg : step Q H ((c.with h m).onto to (.alg a pc L dst :: below)) = y at hy
      cases hy
      rw [Nat.add_comm 1 j]
      simp only [run, hg, returnValue, deliver]
      rw [show (c'.with (H := H) h (m + 1)).agent = c.agent from agent]; rfl
    · cases he

end Facts
