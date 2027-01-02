import ReactDom.Client.Tree.Built

/-!
# What a fiber learns of those in it

`bubble_gives`: what `bubbleProperties`, line 8335, does as an equation. It goes through the children of a fiber, makes the fiber their `return_`, and gathers their flags and their lanes. Of a fiber
that was skipped it takes only the flags that stay (`staticFlags`).

`bubble_completes`: that is what the end of a fiber has to do (`Completed` in `Built.lean`). So whoever completes a fiber of another kind only has to look at what comes before.
-/

namespace ReactDom.Client.Tree

variable {R : FiberNode → FiberNode → Prop} {fs fs' : Array FiberNode}

/-- The flags and the lanes of some fibers and of all that is in them, of the flags only those in `mask` -/
def gathered (fs : Array FiberNode) (mask : Nat) : List Nat → Nat × Lanes → Nat × Lanes
  | [], all => all
  | c :: cs, (flags, lanes) =>
    let w := (fs[c]?).getD {}
    gathered fs mask cs (flags ||| (w.subtreeFlags ||| w.flags) &&& mask, lanes ||| w.lanes ||| w.childLanes)

theorem gathered_same (mask : Nat) : ∀ {cs : List Nat}, (∀ c ∈ cs, ∀ w, fs[c]? = some w → ∃ u, fs'[c]? = some { w with return_ := u }) → (∀ c ∈ cs, ∃ w, fs[c]? = some w) →
    ∀ all, gathered fs' mask cs all = gathered fs mask cs all
  | [], _, _, _ => rfl
  | c :: cs, same, here, (flags, lanes) => by
    obtain ⟨w, hw⟩ := here c List.mem_cons_self
    obtain ⟨u, hw'⟩ := same c List.mem_cons_self w hw
    simp only [gathered, hw, hw', Option.getD_some]
    exact gathered_same mask (fun c h => same c (List.mem_cons_of_mem _ h)) (fun c h => here c (List.mem_cons_of_mem _ h)) _

/-- The fibers at the top of a row have `f` as their `return_` now, and nothing else has changed. -/
structure Hangs (fs : Array FiberNode) (f : Nat) (tops : List Nat) (fs' : Array FiberNode) : Prop where
  size : fs'.size = fs.size
  these : ∀ g ∈ tops, ∀ w, fs[g]? = some w → fs'[g]? = some { w with return_ := some f }
  others : ∀ n, n ∉ tops → fs'[n]? = fs[n]?

section
variable {W : Type}

theorem sum_gives (f mask : Nat) : ∀ {r : Row} (room : Nat) (all : Nat × Lanes) (s : Store W), Stands s.fibers r → r.tops.Nodup → r.tops.length ≤ room →
    ∃ fs', Gives (bubbleProperties.sum f mask room r.first all) s (gathered s.fibers mask r.tops all) (s.put fs') ∧ Hangs s.fibers f r.tops fs'
  | .nil, room, all, s, _, _, _ => by
    refine ⟨s.fibers, ?_, ⟨rfl, fun _ h => (nomatch h), fun _ _ => rfl⟩⟩
    cases room <;> rfl
  | .node g inside behind, 0, _, _, _, _, h => by simp [Row.tops] at h
  | .node g inside behind, room + 1, (flags, lanes), s, ⟨⟨w, hw, _, hs⟩, _, st⟩, nodup, h => by
    rw [Row.tops, List.nodup_cons] at nodup
    have g₁ : (s.fibers.modify g ({ · with return_ := some f }))[g]? = some { w with return_ := some f } := by rw [Array.getElem?_modify, ite_eq_left rfl, hw]; rfl
    have o₁ : ∀ n, n ≠ g → (s.fibers.modify g ({ · with return_ := some f }))[n]? = s.fibers[n]? := fun n e => by rw [Array.getElem?_modify, ite_eq_right (Ne.symm e)]
    have st₁ : Stands (s.fibers.modify g ({ · with return_ := some f })) behind := st.keep fun n _ v hv => by
      by_cases e : n = g
      · subst e; rw [hw] at hv; cases hv; exact ⟨_, g₁, rfl, rfl⟩
      · exact ⟨v, by rw [o₁ n e, hv], rfl, rfl⟩
    obtain ⟨fs', run, hang⟩ := sum_gives f mask (r := behind) room (flags ||| (w.subtreeFlags ||| w.flags) &&& mask, lanes ||| w.lanes ||| w.childLanes)
      (s.put (s.fibers.modify g ({ · with return_ := some f }))) st₁ nodup.2 (by simpa [Row.tops] using h)
    refine ⟨fs', ?_, hang.size.trans (by simp [put_fibers]), fun n hn v hv => ?_, fun n hn => ?_⟩
    · unfold Gives at *
      rw [Row.first, bubbleProperties.sum, run_bind, write_puts]
      simp only
      rw [run_bind, show (read g : React W FiberNode).run.run (s.put (s.fibers.modify g ({ · with return_ := some f }))) = _ from run_read g₁]
      simp only
      rw [hs, run]
      simp only [Row.tops, gathered, hw, Option.getD_some, put_fibers]
      rw [gathered_same mask (fs := s.fibers) (fun c hc v hv => ⟨v.return_, by rw [o₁ c fun e => nodup.1 (e ▸ hc), hv]⟩) fun c hc => st.here c (behind.tops_all.subset hc)]
      rfl
    · rcases List.mem_cons.1 hn with rfl | hn
      · rw [hw] at hv; cases hv
        rw [hang.others n nodup.1]; exact g₁
      · have e : n ≠ g := fun e => nodup.1 (e ▸ hn)
        exact hang.these n hn v (by rw [put_fibers, o₁ n e, hv])
    · simp only [Row.tops, List.mem_cons, not_or] at hn
      rw [hang.others n hn.2, put_fibers, o₁ n hn.1]

/-- What `bubbleProperties`, line 8335, makes of a fiber -/
def bubbled (fs : Array FiberNode) (w : FiberNode) (inside : Row) : FiberNode :=
  let (flags, lanes) := gathered fs (if isShared fs w then staticFlags else allFlags) inside.tops (0, 0)
  { w with subtreeFlags := w.subtreeFlags ||| flags, childLanes := lanes }

theorem bubble_gives {f : Nat} {s : Store W} {w : FiberNode} (hw : s.fibers[f]? = some w) {inside : Row} (child : w.child = inside.first) (st : Stands s.fibers inside) (nodup : inside.all.Nodup)
    (out : f ∉ inside.all)
    (other : ∀ a, w.alternate = some a → ∃ v, s.fibers[a]? = some v) : ∃ fs₁ fs', Gives (bubbleProperties f) s () (s.put fs') ∧ Hangs s.fibers f inside.tops fs₁ ∧
      fs' = fs₁.modify f fun _ => bubbled s.fibers w inside := by
  have nt : inside.tops.Nodup := nodup.sublist inside.tops_all
  have ot : f ∉ inside.tops := fun h => out (inside.tops_all.subset h)
  have length : inside.tops.length ≤ s.nextFiber := by
    have := nt.length_le_of_subset (l₂ := List.range s.fibers.size) fun x hx => List.mem_range.2 ((st.here x (inside.tops_all.subset hx)).elim fun _ h => lt_of_some h)
    show _ ≤ s.fibers.size
    simpa using this
  have start : (bubbleProperties f).run.run s = (do
      let (flags, lanes) ← bubbleProperties.sum f (if isShared s.fibers w then staticFlags else allFlags) s.nextFiber w.child (0, 0)
      write f fun w => { w with subtreeFlags := w.subtreeFlags ||| flags, childLanes := lanes } : React W Unit).run.run s := by
    unfold bubbleProperties isShared
    rw [run_bind, run_read hw]
    simp only
    cases ha : w.alternate with
    | none => rfl
    | some a =>
      obtain ⟨v, hv⟩ := other a ha
      simp only [hv, Option.getD_some]
      rw [run_bind, run_read hv]
      rfl
  obtain ⟨fs₁, run, hang⟩ := sum_gives f (if isShared s.fibers w then staticFlags else allFlags) s.nextFiber (0, 0) s st nt length
  refine ⟨fs₁, _, ?_, hang, rfl⟩
  unfold Gives at *
  rw [start]
  rw [child, run_bind, run]
  simp only
  rw [write_puts, put_put, put_fibers]
  congr 3
  refine Array.ext_getElem? fun n => ?_
  by_cases e : f = n
  · subst e
    rw [Array.getElem?_modify, ite_eq_left rfl, Array.getElem?_modify, ite_eq_left rfl, hang.others f ot, hw]; rfl
  · rw [Array.getElem?_modify, ite_eq_right e, Array.getElem?_modify, ite_eq_right e]

theorem gathered_flags (m mask : Nat) : ∀ {cs : List Nat}, (∀ c ∈ cs, ∃ w, fs[c]? = some w) → ∀ (flags : Nat) (lanes : Lanes),
    overlaps (gathered fs m cs (flags, lanes)).1 mask = (overlaps flags mask || cs.any fun g => overlaps (flagsOf fs g) (mask &&& m))
  | [], _, flags, _ => by simp [gathered]
  | c :: cs, here, flags, lanes => by
    obtain ⟨w, hw⟩ := here c List.mem_cons_self
    have e : overlaps ((w.subtreeFlags ||| w.flags) &&& m) mask = overlaps (flagsOf fs c) (mask &&& m) := by
      simp only [overlaps, flagsOf, hw, Option.map_some, Option.getD_some]
      rw [Nat.or_comm, Nat.and_assoc, Nat.and_comm m]
    rw [gathered]
    simp only
    rw [gathered_flags m mask (fun c h => here c (List.mem_cons_of_mem _ h)), hw, Option.getD_some, overlaps_or, e, List.any_cons, Bool.or_assoc]

/-- **`bubbleProperties` does what the end of a fiber has to do.** -/
theorem bubble_completes (l : Leaves R) {f : Nat} {s : Store W} {w : FiberNode} (hw : s.fibers[f]? = some w) {inside : Row} (child : w.child = inside.first) (st : Stands s.fibers inside)
    (nodup : (partOf s.fibers f :: inside.parts s.fibers).Nodup) (p : Paired s.fibers) : ∃ fs', Gives (bubbleProperties f) s () (s.put fs') ∧ Completed R s.fibers f inside fs' := by
  obtain ⟨out, nodup⟩ := List.nodup_cons.1 nodup
  have out := not_in out
  obtain ⟨fs₁, fs', run, hang, rfl⟩ := bubble_gives hw child st (nodup_of_parts nodup) out fun a ha =>
    ⟨_, Array.getElem?_eq_getElem (alternateOf_lt (p f a ((alternateOf_some hw).trans ha)).2)⟩
  have ot : f ∉ inside.tops := fun h => out (inside.tops_all.subset h)
  have self : (fs₁.modify f fun _ => bubbled s.fibers w inside)[f]? = some (bubbled s.fibers w inside) := by rw [Array.getElem?_modify, ite_eq_left rfl, hang.others f ot, hw]; rfl
  have others : ∀ g, g ≠ f → (fs₁.modify f fun _ => bubbled s.fibers w inside)[g]? = fs₁[g]? := fun g e => by rw [Array.getElem?_modify, ite_eq_right (Ne.symm e)]
  refine ⟨_, run, by rw [Array.size_modify]; exact hang.size, fun v hv => ?_, fun g hg v hv => ?_, fun g v hv ne out' => ?_⟩
  · rw [hw] at hv; cases hv
    refine ⟨_, self, rfl, ⟨rfl, rfl, rfl, rfl, .inl rfl⟩, fun _ => ⟨⟨rfl, rfl, rfl, rfl, .inl rfl⟩, fun _ _ => rfl⟩, fun _ h => h, fun fresh mask => ?_⟩
    simp only [bubbled, fresh, Nat.zero_or]
    rw [gathered_flags _ mask fun c hc => st.here c (inside.tops_all.subset hc)]
    simp [overlaps]
  · have ne : g ≠ f := fun e => ot (e ▸ hg)
    exact ⟨_, (others g ne).trans (hang.these g hg v hv), l.refl _⟩
  · exact ⟨v, ((others g ne).trans (hang.others g out')).trans hv, l.refl _⟩

end

/-! ## An example -/

/-- A component with two elements in it. The first one has an effect, and in the second one something has to move. -/
private def busy (isShared : Bool) : Store Unit := { page := (), fibers := #[{ child := some 1, alternate := some 3 }, { tag := 5, flags := 2048 ||| 4194304, sibling := some 2, lanes := 8 },
  { tag := 5, subtreeFlags := 2, childLanes := 32 }, { child := if isShared then some 1 else none, alternate := some 0 }] }
private def learns (isShared : Bool) : Option (Nat × Lanes × List (Option Nat)) := match (bubbleProperties 0).run.run (busy isShared) with
  | some (.ok (), s) => some (s.fibers[0]!.subtreeFlags, s.fibers[0]!.childLanes, s.fibers.toList.map (·.return_))
  | _ => none

#guard learns false = some (2 ||| 2048 ||| 4194304, 40, [none, some 0, some 0, none])
-- When it was skipped, there is nothing to do in it. But it still says that there is an effect of `useLayoutEffect`.
#guard learns true = some (4194304, 40, [none, some 0, some 0, none])

end ReactDom.Client.Tree
