import ReactDom.Client.Tree.Begin
import ReactDom.Client.Tree.Steps

/-!
# A fiber in which nothing is to be done

`bailoutOnAlreadyFinishedWork`, line 7622: what is in the fiber `f` stays as it is. `f` is the other fiber of `c`, and has the same row in it as that one.

- **`skips_all`**: when nothing below waits for this render (`childLanes`), the render goes past all of it. `f` only gets the `dependencies` of `c`, and a flag that React has looked at the contexts.
- **`skips_one`**: otherwise the children of `f` get their other fibers, with all that they had, and the render goes on with these. They are copies of all those of before, in the same order (`again`
  in `Clone.lean`), and nobody has gone.

Both are what a render needs (`Begun`). So whoever begins a fiber of some kind, and finds that nothing is to be done in it, has this for the rest.

No context may have changed above it (`NoneChanged`). Otherwise React looks below for those that have read it (`propagateParentContextChanges`), and nothing is said of that here.
-/

namespace ReactDom.Client.Tree

variable {R : FiberNode → FiberNode → Prop} {W : Type}

/-- The fiber `f` has the contexts that `v` has read. -/
def depends (f : Nat) (v : FiberNode) (fs : Array FiberNode) : Array FiberNode := fs.modify f ({ · with dependencies := v.dependencies })

theorem depends_still (l : Leaves R) (f : Nat) (v : FiberNode) (fs : Array FiberNode) : Still R f fs (depends f v fs) :=
  .write (change := fun w => { w with dependencies := v.dependencies }) l (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩) fs

theorem depends_at {f : Nat} {w : FiberNode} (v : FiberNode) {fs : Array FiberNode} (hw : fs[f]? = some w) : (depends f v fs)[f]? = some { w with dependencies := v.dependencies } := by
  rw [depends, Array.getElem?_modify, ite_eq_left rfl, hw]; rfl

/-- React has looked whether a context has changed above the fiber `f`, line 3262. No phase of a commit looks for this flag. -/
def looked (f : Nat) (fs : Array FiberNode) : Array FiberNode := fs.modify f fun w => { w with flags := w.flags ||| 262144 }

theorem looked_still (l : Leaves R) (f : Nat) (fs : Array FiberNode) : Still R f fs (looked f fs) :=
  .write (change := fun w => { w with flags := w.flags ||| 262144 }) l (fun _ => rfl)
    (fun w => ⟨rfl, by show overlaps (w.flags ||| 262144) 16 = _; rw [overlaps_or, show overlaps 262144 16 = false from rfl, Bool.or_false], rfl⟩) fs

theorem looked_at {f : Nat} {w : FiberNode} {fs : Array FiberNode} (hw : fs[f]? = some w) : (looked f fs)[f]? = some { w with flags := w.flags ||| 262144 } := by
  rw [looked, Array.getElem?_modify, ite_eq_left rfl, hw]; rfl

/-- In this store no context has changed above the fiber `f`, whose other fiber is `c`: when React looks for that, it changes nothing but the flag. -/
def NoneChanged (c f : Nat) (s : Store W) : Prop := ∃ fs', Gives (propagateParentContextChanges c f) s () (s.put fs') ∧ (fs' = s.fibers ∨ fs' = looked f s.fibers)

/-- spec 031 FR9: nothing below has something to do, and the render goes past it, when no context has changed above it. React looks for that when `f` has the contexts of `c`. -/
theorem skips_all (l : Leaves R) {s : Store W} {c f : Nat} {w v : FiberNode} {was : Row} (p : Paired s.fibers) (ready : Ready s.fibers f was) (hw : s.fibers[f]? = some w) (hv : s.fibers[c]? = some v)
    (calm : overlaps w.childLanes s.entangledRenderLanes = false) (none_ : NoneChanged c f (s.put (depends f v s.fibers))) :
    ∃ fs', Gives (bailoutOnAlreadyFinishedWork (some c) f) s none (s.put fs') ∧ (fs' = depends f v s.fibers ∨ fs' = looked f (depends f v s.fibers)) ∧ Begun R s.fibers f was none fs' := by
  have hw' := depends_at v hw
  obtain ⟨fs', run, is⟩ := none_
  have still : Still R f s.fibers fs' := by
    rcases is with rfl | rfl
    · exact depends_still l f v s.fibers
    · exact (depends_still l f v s.fibers).trans l (looked_still l f _)
  have hw'' : ∃ w', fs'[f]? = some w' ∧ w'.childLanes = w.childLanes := by
    rcases is with rfl | rfl
    · exact ⟨_, hw', rfl⟩
    · exact ⟨_, looked_at hw', rfl⟩
  obtain ⟨w', hw'', same⟩ := hw''
  refine ⟨fs', ?_, is, still.skipped p ready⟩
  unfold bailoutOnAlreadyFinishedWork
  rw [gives_then (gives_get s)]
  dsimp only
  rw [gives_then (gives_read hv), gives_then (gives_write _ _ _), gives_then (gives_read (by exact hw'))]
  simp only [calm, Bool.not_false, ite_true]
  refine (gives_then run).2 ((gives_then (gives_read hw'')).2 ?_)
  simp only [same, calm, Bool.not_false, ite_true]
  exact gives_pure _ _

theorem stays_again (olds : List Old) : stays (olds.map again) = olds.map (·.1) := by
  unfold stays; rw [List.filterMap_map, ← List.filterMap_eq_map]; rfl

/-- spec 031 FR9: something below has something to do, and the render goes on with copies of what is in it. `olds` are the fibers of before. -/
theorem skips_one (l : Leaves R) {s : Store W} {c f : Nat} {w v : FiberNode} {was : Row} (p : Paired s.fibers) (ready : Ready s.fibers f was) (hw : s.fibers[f]? = some w) (hv : s.fibers[c]? = some v)
    (busy : overlaps w.childLanes s.entangledRenderLanes = true) (nodup : (partOf s.fibers f :: was.parts s.fibers).Nodup) {olds : List Old} (line : Line was.first olds)
    (tops : olds.map (·.1) = was.tops) (b : Before s.fibers f none olds) :
    ∃ fs' gs first, Gives (bailoutOnAlreadyFinishedWork (some c) f) s first (s.put fs') ∧ fs'[f]? = some { w with dependencies := v.dependencies, child := first } ∧
      Makes (depends f v s.fibers) (fs'.modify f ({ · with child := w.child })) f s.entangledRenderLanes none (olds.map again) [] first gs ∧ Begun R s.fibers f was first fs' := by
  have hw' := depends_at v hw
  have same := depends_still l f v s.fibers
  have b' : Before (depends f v s.fibers) f none olds := b.around (h := fun w => { w with dependencies := v.dependencies }) fun _ => rfl
  obtain ⟨fresh, child⟩ := ready.fresh hw
  obtain ⟨fs', gs, first, run, here, mk⟩ := cloneAll_gives (s := s.put (depends f v s.fibers)) hw' (by rw [show _ = was.first from child]; exact line) b'
  refine ⟨fs', gs, first, ?_, here, mk, same.begun l p ready.here.2 ?_⟩
  · unfold bailoutOnAlreadyFinishedWork
    rw [gives_then (gives_get s)]
    dsimp only
    rw [gives_then (gives_read hv), gives_then (gives_write _ _ _), gives_then (gives_read (by exact hw'))]
    simp only [busy, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [gives_then (gives_read (by exact hw'))]
    simp only [busy, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [gives_then (gives_get _), gives_then (gives_read (by exact hw'))]
    exact (gives_then run).2 ((gives_then (gives_read here)).2 (gives_pure _ _))
  · refine mk.begun l.refl (same.parts.2 p) hw' (same.ready ready) tops b' (by rw [same.parts.1, same.row]; exact nodup) (again_uses olds) ⟨?_, ?_⟩
        (fun o ho => .inl (by rw [List.append_nil, stays_again]; exact List.mem_map_of_mem ho)) (fun fate hf => ?_) (by simp)
      (fun n ne => by rw [Array.getElem?_modify, ite_eq_right (Ne.symm ne)]) here rfl fresh.1 rfl ⟨⟨rfl, rfl, rfl, rfl, .inl rfl⟩, fun _ _ => rfl⟩
    · rw [List.append_nil, stays_again, tops]; exact (nodup_of_parts (List.nodup_cons.1 nodup).2).sublist was.tops_all
    · rw [List.append_nil, stays_again]; exact fun _ h => h
    · obtain ⟨⟨_, _⟩, -, rfl⟩ := List.mem_map.1 hf; show overlaps 0 16 = false; decide

/-! ## An example -/

/-- A component (0) with an element in it, and its other fiber (2), which waits for a render. In the element a component has asked for something in the lane 2. -/
private def tree : Store Unit := { page := (), entangledRenderLanes := 2, fibers := #[{ child := some 1, childLanes := 2, alternate := some 2 },
  { tag := 5, type := .text "p", childLanes := 2, memoizedProps := .null, return_ := some 0 }, { child := some 1, childLanes := 2, alternate := some 0 }] }
private def copied (s : Store Unit) : Option (Option Nat × List (Nat × Option Nat × Lanes)) := match (bailoutOnAlreadyFinishedWork (some 0) 2).run.run s with
  | some (.ok next, s) => some (next, s.fibers.toList.map fun w => (w.tag, w.alternate, w.childLanes))
  | _ => none

-- The render goes on with a copy of the element, the fiber 3.
#guard copied tree = some (some 3, [(0, some 2, 2), (5, some 3, 2), (0, some 0, 2), (5, some 1, 2)])
-- In another lane nobody has asked for anything, and it goes past the component.
#guard copied { tree with entangledRenderLanes := 32 } = some (none, [(0, some 2, 2), (5, none, 2), (0, some 0, 2)])
-- When the lanes of the children aren't told to the fiber, the render goes past them, and the component doesn't run. So `childLanes` has to be right, and that's for somebody else to show.
#guard copied { tree with fibers := tree.fibers.modify 2 ({ · with childLanes := 0 }) } = some (none, [(0, some 2, 2), (5, none, 2), (0, some 0, 0)])

end ReactDom.Client.Tree
