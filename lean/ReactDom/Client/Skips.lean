import ReactDom.Client.Root

/-!
# What is true for every page

What the functions of a page do is an argument of the functions that describe React (spec 031 DEC-11). So a theorem can say what the description does, whatever they do. Here are two small ones, each about
one call of one function, and how such functions run.
-/

namespace ReactDom.Client

section
variable {W α β : Type}

/-! ## How these functions run -/

theorem run_bind (x : React W α) (g : α → React W β) (s : Store W) : (x >>= g).run.run s = match x.run.run s with
    | none => none
    | some (.ok a, s) => (g a).run.run s
    | some (.error e, s) => some (.error e, s) := by
  show (ExceptT.bind x g).run s = _
  simp only [ExceptT.bind, ExceptT.mk, StateT.run, bind, StateT.bind, Option.bind, ExceptT.run]
  cases h : x s with
  | none => rfl
  | some p => obtain ⟨a | a, s'⟩ := p <;> rfl

theorem run_pure (a : α) (s : Store W) : (pure a : React W α).run.run s = some (.ok a, s) := rfl
theorem run_get (s : Store W) : (get : React W (Store W)).run.run s = some (.ok s, s) := rfl
theorem run_modify (g : Store W → Store W) (s : Store W) : (modify g : React W Unit).run.run s = some (.ok (), g s) := rfl

theorem run_read {f : Nat} {w : FiberNode} {s : Store W} (h : s.fibers[f]? = some w) : (read f : React W FiberNode).run.run s = some (.ok w, s) := by
  unfold read
  rw [run_bind, run_get]
  simp only [h]
  rfl

theorem run_write (f : Nat) (change : FiberNode → FiberNode) (s : Store W) : (write f change : React W Unit).run.run s = some (.ok (), { s with fibers := s.fibers.modify f change }) := rfl
theorem run_lift (o : Option α) (s : Store W) : (liftM o : React W α).run.run s = o.map fun a => (.ok a, s) := by cases o <;> rfl

theorem run_tryCatch (x : React W α) (h : Thrown → React W α) (s : Store W) : (tryCatch x h).run.run s = match x.run.run s with
    | none => none
    | some (.ok a, s) => some (.ok a, s)
    | some (.error e, s) => (h e).run.run s := by
  show (ExceptT.tryCatch x h).run s = _
  simp only [ExceptT.tryCatch, ExceptT.mk, StateT.run, bind, StateT.bind, Option.bind, ExceptT.run]
  cases hx : x s with
  | none => rfl
  | some p => obtain ⟨a | a, s'⟩ := p <;> rfl

theorem forM_append (x : α → React W Unit) (as bs : List α) : (as ++ bs).forM x = (do as.forM x; bs.forM x) := by simp only [List.forM_eq_forM, List.forM_append]

/-! ## For every page -/

/-- One step of the description: when the properties of a component are the very object of before, when it has no update in the lanes of this render and has read no context, and when it hasn't caught anything
(128 in the flags), `beginWork` does what it does for all that is skipped, and only looks whether something below has an update. On the right side there is no `P`. So in this step no function of the page
runs, whatever they do.

That is one direction only. A component that has something to do could be skipped here, too, and this would still be true: that it isn't is held against React by the apps. That a render comes to this step,
and that it skips each component that it may skip, isn't said either. -/
theorem skips (P : Page W) {c f : Nat} {s : Store W} {old w : FiberNode} (hf : s.fibers[f]? = some w) (hc : s.fibers[c]? = some old) (isComponent : w.tag = 0)
    (same : isEqual old.memoizedProps w.pendingProps = true) (noUpdate : overlaps old.lanes s.entangledRenderLanes = false) (noContext : old.dependencies = []) (noError : overlaps w.flags 128 = false) :
    (beginWork P (some c) f).run.run s = (bailoutOnAlreadyFinishedWork (some c) f).run.run { s with didReceiveUpdate := false } := by
  have nothing : (checkScheduledUpdateOrContext c).run.run s = some (.ok false, s) := by
    simp [checkScheduledUpdateOrContext, checkIfContextChanged, run_bind, run_read hc, run_get, noUpdate, noContext]
  have skipped : (skip c f).run.run { s with didReceiveUpdate := false } = some (.ok .bailout, { s with didReceiveUpdate := false }) := by
    simp only [skip, run_bind, run_read (s := { s with didReceiveUpdate := false }) hf, isComponent, run_pure]
  simp only [beginWork, run_bind, run_read hf, run_read hc, same, nothing, noError, Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_self, ite_true, run_pure, run_modify, skipped]

/-- A call of `flushSyncWork` that finds `isFlushingWork` set does nothing. That's why what it calls gets `return` in its place. That it's still set then isn't said here. -/
theorem flushSyncWork_again (P : Page W) {s : Store W} (isAtWork : s.isFlushingWork = true) : (flushSyncWork P).run.run s = some (.ok (), s) := by
  simp only [flushSyncWork, run_bind, run_get, isAtWork, Bool.true_or, ite_true, run_pure]

end

end ReactDom.Client
