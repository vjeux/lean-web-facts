import ReactDom.Client.Skips

/-!
# What the small functions give

`x.run.run s` is what `x` does from the store `s` on (`Skips.lean`). `Gives x s a s'` is the case in which it comes to its end with `a` and leaves `s'`. `gives_bind` takes a `do` block apart, in both
directions. Most functions for fibers change nothing but the fibers, and then `s'` is `s.put fs'`.

`Keeps I x` is for what stays true whatever `x` does, and `Agree I x y` says that two programs do the same as long as `I` holds, also when they throw something or don't come to an end.
-/

namespace ReactDom.Client

/-- The same store with other fibers -/
def Store.put {W : Type} (s : Store W) (fs : Array FiberNode) : Store W := { s with fibers := fs }

namespace Tree

section
variable {W α β : Type}

theorem put_fibers (s : Store W) (fs : Array FiberNode) : (s.put fs).fibers = fs := rfl
theorem put_put (s : Store W) (fs fs' : Array FiberNode) : (s.put fs).put fs' = s.put fs' := rfl
theorem put_self (s : Store W) : s.put s.fibers = s := rfl

theorem write_puts (f : Nat) (change : FiberNode → FiberNode) (s : Store W) : (write f change : React W Unit).run.run s = some (.ok (), s.put (s.fibers.modify f change)) := rfl
theorem run_createFiber (tag : Nat) (props : Val) (key : Option Units) (type : Val) (s : Store W) : (createFiber tag props key type : React W Nat).run.run s =
    some (.ok s.fibers.size, s.put (s.fibers.push { tag, pendingProps := props, key, elementType := type, type, lanes := s.entangledRenderLanes })) := rfl

/-- From `s` on `x` comes to its end with `a`, and leaves `s'`. -/
abbrev Gives (x : React W α) (s : Store W) (a : α) (s' : Store W) : Prop := x.run.run s = some (.ok a, s')

theorem gives_bind {x : React W α} {g : α → React W β} {s s'' : Store W} {b : β} : Gives (x >>= g) s b s'' ↔ ∃ a s', Gives x s a s' ∧ Gives (g a) s' b s'' := by
  unfold Gives
  rw [run_bind]
  constructor
  · intro h
    cases hx : x.run.run s with
    | none => rw [hx] at h; cases h
    | some p =>
      obtain ⟨a | a, s'⟩ := p <;> rw [hx] at h
      · cases h
      · exact ⟨a, s', rfl, h⟩
  · rintro ⟨a, s', h, h'⟩
    rw [h]; exact h'

/-- What a child is made into, and then the rest. Where its form isn't described, nothing is said. -/
theorem run_formOf (child : Val) (k : Option Form → React W α) (s : Store W) : ((liftM (formOf child) : React W (Option Form)) >>= k).run.run s = match formOf child with
    | some form => (k form).run.run s
    | none => none := by
  rw [run_bind, run_lift]; cases formOf child <;> rfl

/-! ## While something holds -/

/-- As long as `I` holds, `x` leaves it so, however it ends. -/
def Keeps (I : Store W → Prop) (x : React W α) : Prop := ∀ s r s', I s → x.run.run s = some (r, s') → I s'

/-- As long as `I` holds, `x` and `y` do the same. -/
def Agree (I : Store W → Prop) (x y : React W α) : Prop := ∀ s, I s → x.run.run s = y.run.run s

variable {I : Store W → Prop}

theorem Keeps.pure (a : α) : Keeps I (pure a : React W α) := fun _ _ _ i e => by cases e; exact i

theorem Keeps.bind {x : React W α} {g : α → React W β} (h : Keeps I x) (h' : ∀ a, Keeps I (g a)) : Keeps I (x >>= g) := fun s r s'' i e => by
  rw [run_bind] at e
  cases hx : x.run.run s with
  | none => rw [hx] at e; cases e
  | some p =>
    obtain ⟨a | a, s'⟩ := p <;> rw [hx] at e
    · cases e; exact h _ _ _ i hx
    · exact h' a _ _ _ (h _ _ _ i hx) e

theorem Keeps.forM {x : α → React W Unit} : ∀ {as : List α}, (∀ a ∈ as, Keeps I (x a)) → Keeps I (as.forM x)
  | [], _ => .pure ()
  | a :: as, h => .bind (g := fun _ => as.forM x) (h a List.mem_cons_self) fun _ => .forM fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem Agree.refl (x : React W α) : Agree I x x := fun _ _ => rfl
theorem Agree.of_eq {x y : React W α} (h : x = y) : Agree I x y := h ▸ .refl _
theorem Agree.symm {x y : React W α} (h : Agree I x y) : Agree I y x := fun s i => (h s i).symm
theorem Agree.trans {x y z : React W α} (h : Agree I x y) (h' : Agree I y z) : Agree I x z := fun s i => (h s i).trans (h' s i)
theorem Agree.keeps {x y : React W α} (h : Agree I x y) (k : Keeps I x) : Keeps I y := fun s r s' i e => k s r s' i ((h s i).trans e)

theorem Agree.bind {x x' : React W α} {g g' : α → React W β} (h : Agree I x x') (k : Keeps I x) (h' : ∀ a, Agree I (g a) (g' a)) : Agree I (x >>= g) (x' >>= g') := fun s i => by
  rw [run_bind, run_bind, ← h s i]
  cases hx : x.run.run s with
  | none => rfl
  | some p =>
    obtain ⟨a | a, s'⟩ := p
    · rfl
    · exact h' a s' (k _ _ _ i hx)

theorem forM_cons (x : α → React W Unit) (a : α) (as : List α) : (a :: as).forM x = (do x a; as.forM x) := rfl

end

end Tree

end ReactDom.Client
