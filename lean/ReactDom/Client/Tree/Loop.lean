import ReactDom.Client.Tree.Runs

/-!
# The loop of a render is a recursion

`workLoop` has no stack. It begins a fiber, goes down to its first child, and where there is none it completes the fiber and goes to its sibling, or completes the one around it, and so on, by the
pointers that the fibers have at that moment. That's the same as: **begin a fiber, do the row that is in it then, complete it, and do those behind it.** `Works` says this recursion, as a relation
between two stores. It has a rule for an empty row and one for a fiber, so a proof about a render is an induction with two cases.

`Works B C up done first s s'`: from `s` on the fibers from `first` on, which are in the fiber `up`, are all done, and for that the fibers `done` were begun, one after the other. So the components
among them are those that React has looked at in this render. What it means to begin a fiber and to complete one are the arguments `B` and `C`. They are at least `beginFiber` and `Completes`. Who
knows more of them puts that into `B` and `C`, and has it in the induction then.

`Works.workLoop`: when the recursion comes to its end, the loop does, too, and gives the same. It needs twice as much room as there are fibers, since the way up takes some, too. The other direction
isn't said, that each run of the loop is such a recursion. A render in which something is thrown is none (#46).
-/

namespace ReactDom.Client.Tree

section
variable {W α : Type}

/-- What `performUnitOfWork` does first: a fiber is begun, and then it has its properties. What comes back is the first fiber in it. -/
def beginFiber (P : Page W) (f : Nat) : React W (Option Nat) := do
  modify ({ · with workInProgress := some f })
  let next ← beginWork P (← read f).alternate f
  write f fun w => { w with memoizedProps := w.pendingProps }
  return next

/-- What `completeUnitOfWork` does for one fiber -/
def completeFiber (f : Nat) : React W (Option Nat) := do
  modify ({ · with workInProgress := some f })
  completeWork (← read f).alternate f

/-- A fiber is completed: nothing was thrown in it (32768 in the flags), and it doesn't have to begin once more. -/
def Completes (f : Nat) (s s' : Store W) : Prop := (∃ w, s.fibers[f]? = some w ∧ overlaps w.flags 32768 = false) ∧ Gives (completeFiber f) s none s'

/-- The work on a row of fibers, as a recursion -/
inductive Works (B : Nat → Store W → Option Nat → Store W → Prop) (C : Nat → Store W → Store W → Prop) : (up : Option Nat) → (done : List Nat) → (first : Option Nat) → Store W → Store W → Prop
  | nil {up : Option Nat} {s : Store W} : Works B C up [] none s s
  | node {up child : Option Nat} {f : Nat} {ms ns : List Nat} {w : FiberNode} {s s₁ s₂ s₃ s₄ : Store W} : B f s child s₁ → Works B C (some f) ms child s₁ s₂ → C f s₂ s₃ → s₃.fibers[f]? = some w →
    w.return_ = up → Works B C up ns w.sibling s₃ s₄ → Works B C up (f :: (ms ++ ns)) (some f) s s₄

/-! ## The functions, cut where the recursion is -/

/-- The second half of `completeUnitOfWork`: where the render goes on behind a fiber that is complete -/
def turn (room f : Nat) : React W (Option Nat) := do
  let w ← read f
  match w.sibling, w.return_ with
  | some next, _ => return some next
  | none, some up => completeUnitOfWork room up
  | none, none => do modify fun s => { s with exitStatus := if s.exitStatus = 0 then 5 else s.exitStatus }; return none

theorem complete_is {f : Nat} {s s' : Store W} (h : Completes f s s') (room : Nat) : (completeUnitOfWork (room + 1) f).run.run s = (turn room f).run.run s' := by
  obtain ⟨⟨w, hw, no⟩, run⟩ := h
  have here : (read f : React W FiberNode).run.run { s with workInProgress := some f } = some (.ok w, { s with workInProgress := some f }) := run_read hw
  unfold Gives completeFiber at run
  rw [run_bind, run_modify] at run
  simp only at run
  rw [run_bind, here] at run
  simp only at run
  rw [completeUnitOfWork, run_bind, run_modify]
  simp only
  rw [run_bind, here]
  simp only [no, Bool.false_eq_true, ite_false]
  rw [run_bind, here]
  simp only
  rw [run_bind, run]
  rfl

/-- What `completeUnitOfWork` does when a row is through: the fiber around it is completed, and behind the root the render has come to its end. -/
def finish (room : Nat) : (up : Option Nat) → React W (Option Nat)
  | some up => completeUnitOfWork room up
  | none => do modify fun s => { s with exitStatus := if s.exitStatus = 0 then 5 else s.exitStatus }; return none

/-- What the loop still has to do when it's in the middle of a round -/
def goOn (P : Page W) (room : Nat) (x : React W (Option Nat)) : React W Unit := do workLoop P room (← tryCatch x fun thrown => do handleThrow P (← (← get).workInProgress) thrown)

theorem goOn_gives {P : Page W} {room : Nat} {x : React W (Option Nat)} {s s' : Store W} {next : Option Nat} (h : Gives x s next s') :
    (goOn P room x).run.run s = (workLoop P room next).run.run s' := by
  unfold goOn
  rw [run_bind, run_tryCatch, h]

theorem goOn_run {P : Page W} {room : Nat} {x y : React W (Option Nat)} {s s' : Store W} (h : x.run.run s = y.run.run s') : (goOn P room x).run.run s = (goOn P room y).run.run s' := by
  unfold goOn
  rw [run_bind, run_bind, run_tryCatch, run_tryCatch, h]

theorem goOn_bind {P : Page W} {room : Nat} {x : React W α} {g : α → React W (Option Nat)} {s s' : Store W} {a : α} (h : Gives x s a s') :
    (goOn P room (x >>= g)).run.run s = (goOn P room (g a)).run.run s' := by
  unfold goOn
  rw [run_bind, run_bind, run_tryCatch, run_tryCatch, run_bind, h]

theorem round_is (P : Page W) (room f : Nat) (s : Store W) : (workLoop P (room + 1) (some f)).run.run s =
    (goOn P room (do let next ← beginFiber P f; if next.isSome then return next else completeUnitOfWork room f)).run.run s := by
  have : (do let next ← beginFiber P f; if next.isSome then return next else completeUnitOfWork room f) =
      (do modify ({ · with workInProgress := some f }); performUnitOfWork P room f : React W (Option Nat)) := by
    simp only [beginFiber, performUnitOfWork, bind_assoc, pure_bind]
  rw [this, goOn_bind (run_modify _ s)]
  rfl

/-! ## The theorem -/

variable {B : Nat → Store W → Option Nat → Store W → Prop} {C : Nat → Store W → Store W → Prop}

/-- The loop comes through a row, and then it's where the fiber around that is completed. -/
theorem Works.loop {P : Page W} (hB : ∀ f s child s', B f s child s' → Gives (beginFiber P f) s child s') (hC : ∀ f s s', C f s s' → Completes f s s')
    {up first : Option Nat} {done : List Nat} {s s' : Store W} (h : Works B C up done first s s') :
    first.isSome → ∀ room, done.length ≤ room → ∃ k, room ≤ k + done.length ∧ (workLoop P (room + done.length) first).run.run s = (goOn P room (finish k up)).run.run s' := by
  induction h with
  | nil => intro h; cases h
  | @node up child f ms ns w s s₁ s₂ s₃ s₄ hb inner hc hw ret rest ih₁ ih₂ =>
    intro _ room
    obtain ⟨m, hm⟩ : ∃ m, ms.length = m := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, ns.length = n := ⟨_, rfl⟩
    rw [List.length_cons, List.length_append, hm, hn]
    rw [hm] at ih₁; rw [hn] at ih₂
    intro enough
    -- behind the fiber
    have behind : ∀ k, 0 < k → room ≤ k + m + n →
        ∃ k', room ≤ k' + (m + n + 1) ∧ (goOn P (room + n) (completeUnitOfWork k f)).run.run s₂ = (goOn P room (finish k' up)).run.run s₄ := by
      intro k pos le
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [goOn_run (complete_is (hC _ _ _ hc) k)]
      have r : ∀ next, w.sibling = some next → Gives (turn k f) s₃ (some next) s₃ := fun next e => by
        unfold turn Gives; rw [run_bind, run_read hw]; simp only [e]; rfl
      cases e : w.sibling with
      | some next =>
        rw [e] at ih₂
        obtain ⟨k', le', eq⟩ := ih₂ rfl room (by omega)
        exact ⟨k', by omega, (goOn_gives (r next e)).trans eq⟩
      | none =>
        rw [e] at rest
        cases rest
        obtain rfl : n = 0 := hn.symm
        refine ⟨k, by omega, ?_⟩
        have : (turn k f).run.run s₃ = (finish k up).run.run s₃ := by
          unfold turn
          rw [run_bind, run_read hw]
          simp only [e, ret]
          cases up <;> rfl
        rw [Nat.add_zero]
        exact goOn_run this
    rw [show room + (m + n + 1) = (room + n + m) + 1 by omega, round_is, goOn_bind (hB _ _ _ _ hb)]
    cases child with
    | none =>
      cases inner
      obtain rfl : m = 0 := hm.symm
      exact behind _ (by omega) (by omega)
    | some c =>
      simp only [Option.isSome_some, ite_true]
      obtain ⟨k, le, eq⟩ := ih₁ rfl (room + n) (by omega)
      rw [goOn_gives (run_pure _ _), eq]
      exact behind k (by omega) (by omega)

/-- spec 031 FR9: **the loop of a render gives what the recursion gives**, whenever that comes to its end. -/
theorem Works.workLoop {P : Page W} (hB : ∀ f s child s', B f s child s' → Gives (beginFiber P f) s child s') (hC : ∀ f s s', C f s s' → Completes f s s')
    {root : Nat} {done : List Nat} {s s' : Store W} (h : Works B C none done (some root) s s') {room : Nat} (enough : 2 * done.length ≤ room) :
    Gives (Client.workLoop P room (some root)) s () { s' with exitStatus := if s'.exitStatus = 0 then 5 else s'.exitStatus, workInProgress := none } := by
  obtain ⟨k, -, eq⟩ := h.loop hB hC rfl (room - done.length) (by omega)
  rw [show room - done.length + done.length = room by omega] at eq
  unfold Gives
  rw [eq, goOn_gives (x := finish k none) (next := none) rfl]
  cases room - done.length <;> rfl

end

/-! ## An example -/

/-- A text that nobody has rendered yet -/
private def text : Store Unit := { page := (), fibers := #[{ tag := 6, pendingProps := .text "a" }] }

/-- Nothing is in a text. So it's begun and completed, and that makes its node. -/
example (P : Page Unit) : ∃ s', Gives (workLoop P 2 (some 0)) text () s' ∧ s'.ops = [.createText 1 "a"] := by
  refine ⟨_, Works.workLoop (B := fun f s child s' => Gives (beginFiber P f) s child s') (C := Completes) (done := [0]) (fun _ _ _ _ h => h) (fun _ _ _ h => h)
    (.node rfl .nil ⟨⟨_, rfl, rfl⟩, rfl⟩ rfl rfl .nil) (Nat.le_refl 2), ?_⟩
  rfl

end ReactDom.Client.Tree
