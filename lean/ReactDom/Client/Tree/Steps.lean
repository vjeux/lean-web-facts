import ReactDom.Client.States
import ReactDom.Client.Tree.Runs

/-!
# One step after the other

To show what a `do` block gives one goes through it from the front: `rw [gives_then h]` takes the first step away, when `h` says what that gives. `Ends x s Q` says that `x` comes to its end from `s`
on, and that `Q` holds then. `ends_modify` and its like are for steps that change React's variables. They give the next store a name and say what has changed in it, so the store stays one variable,
however long the block is.
-/

namespace ReactDom.Client.Tree

variable {W α β : Type}

/-- When the first step is known, the rest begins behind it. -/
theorem gives_then {x : React W α} {g : α → React W β} {s s' s'' : Store W} {a : α} {b : β} (h : Gives x s a s') : Gives (x >>= g) s b s'' ↔ Gives (g a) s' b s'' := by
  unfold Gives at h ⊢; rw [run_bind, h]

theorem gives_unique {x : React W α} {s s' s'' : Store W} {a b : α} (h : Gives x s a s') (h' : Gives x s b s'') : b = a ∧ s'' = s' := by
  unfold Gives at h h'; rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩

theorem gives_get (s : Store W) : Gives (get : React W (Store W)) s s s := rfl
theorem gives_modify (g : Store W → Store W) (s : Store W) : Gives (modify g : React W Unit) s () (g s) := rfl
theorem gives_pure (a : α) (s : Store W) : Gives (pure a : React W α) s a s := rfl
theorem gives_lift {o : Option α} {a : α} (h : o = some a) (s : Store W) : Gives (liftM o : React W α) s a s := by subst h; rfl
theorem gives_read {f : Nat} {w : FiberNode} {s : Store W} (h : s.fibers[f]? = some w) : Gives (read f) s w s := run_read h
theorem gives_write (f : Nat) (change : FiberNode → FiberNode) (s : Store W) : Gives (write f change) s () { s with fibers := s.fibers.modify f change } := rfl

/-- From `s` on `x` comes to its end, and then this holds. -/
def Ends (x : React W α) (s : Store W) (Q : α → Store W → Prop) : Prop := ∃ a s', Gives x s a s' ∧ Q a s'

theorem ends_then {x : React W α} {g : α → React W β} {s s' : Store W} {a : α} {Q : β → Store W → Prop} (h : Gives x s a s') : Ends (x >>= g) s Q ↔ Ends (g a) s' Q := by
  unfold Ends; simp only [gives_then h]

theorem Ends.bind {x : React W α} {g : α → React W β} {s : Store W} {Q : α → Store W → Prop} {R : β → Store W → Prop} (h : Ends x s Q) (h' : ∀ a s', Q a s' → Ends (g a) s' R) :
    Ends (x >>= g) s R := by
  obtain ⟨a, s', hx, hq⟩ := h
  exact (ends_then hx).2 (h' a s' hq)

theorem Ends.mono {x : React W α} {s : Store W} {Q R : α → Store W → Prop} (h : Ends x s Q) (h' : ∀ a s', Q a s' → R a s') : Ends x s R :=
  h.imp fun _ h => h.imp fun _ h => ⟨h.1, h' _ _ h.2⟩

theorem ends_pure {a : α} {s : Store W} {Q : α → Store W → Prop} (h : Q a s) : Ends (pure a : React W α) s Q := ⟨a, s, rfl, h⟩

/-- A step that changes React's variables. All that is known of the next store is what it changes. -/
theorem ends_modify {change : Store W → Store W} {g : Unit → React W β} {s : Store W} {Q : β → Store W → Prop} (h : ∀ s', s' = change s → Ends (g ()) s' Q) : Ends (modify change >>= g) s Q :=
  (ends_then (gives_modify change s)).2 (h _ rfl)

theorem ends_write {f : Nat} {change : FiberNode → FiberNode} {g : Unit → React W β} {s : Store W} {Q : β → Store W → Prop}
    (h : ∀ s', s'.fibers = s.fibers.modify f change → s' = { s with fibers := s'.fibers } → Ends (g ()) s' Q) : Ends (write f change >>= g) s Q :=
  (ends_then (gives_write f change s)).2 (h _ rfl rfl)

theorem ends_writeQueue {q : Nat} {change : Queue → Queue} {g : Unit → React W β} {s : Store W} {Q : β → Store W → Prop}
    (h : ∀ s', s'.queues = s.queues.modify q change → s' = { s with queues := s'.queues } → Ends (g ()) s' Q) : Ends (writeQueue q change >>= g) s Q :=
  (ends_then (gives_modify _ s)).2 (h _ rfl rfl)

end ReactDom.Client.Tree
