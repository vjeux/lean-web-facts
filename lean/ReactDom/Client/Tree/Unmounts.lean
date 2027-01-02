import ReactDom.Client.Tree.Mutation

/-!
# In which order `useEffect` is cleaned up

Before an effect of `useEffect` runs, a phase of its own cleans up what is left of earlier ones (`commitPassiveUnmountEffects`). Here, too, a fiber has two turns:

- **`unmountInto`**: what has gone from the fiber is cleaned up and detached, one after the other, parents before their children (`forget_walks`). Then the fibers that were in this one before are cut
  apart (`detachSiblings_gives`).
- **`unmountOut`**: behind all that is in it, a component cleans up its own effects that are going to run again. So children come before their parents.

**`passiveUnmount_is`** says that the phase is the list of these turns, and **`passiveUnmount_begun`** that it does the same as the turns of all fibers that the render has begun, and of no other ones.
Since a turn detaches what has gone, each fiber needs that only until its turn (`Uncleaned`, `Turns.lean`). Nothing becomes of the fibers that are there (`Unmounting`), and so `passiveMount_behind`
can come next.
-/

namespace ReactDom.Client.Tree

section
variable {W α β : Type}

/-! ## A turn -/

/-- What has gone from a fiber is cleaned up and detached, and then the fibers that it had in it before are no list any more. -/
def unmountInto (P : Page W) (f : Nat) : React W Unit := do
  let w ← Client.read f
  if overlaps w.flags 16 then
    (w.deletions.getD []).forM fun d => do commitPassiveUnmountOfDeleted P f (2 * (← get).nextFiber + 1) d
    detachAlternateSiblings f

/-- And behind all that is in it a component cleans up its own effects that are going to run again. -/
def unmountOut (P : Page W) (f : Nat) : React W Unit := do
  let w ← Client.read f
  match w.tag with
  | 0 | 11 | 15 => if overlaps w.flags 2048 then commitHookEffectListUnmount P 9 f w.return_
  | _ => return

/-- These are the parts of `commitPassiveUnmountOnFiber`, when nothing is hidden. -/
theorem unmount_body (P : Page W) {f : Nat} {s : Store W} {w : FiberNode} (hw : s.fibers[f]? = some w) (shown : w.tag ≠ 22) (x : React W Unit) :
    (commitPassiveUnmountOnFiber P f x).run.run s = (do
      (if overlaps w.flags 16 then do
        (w.deletions.getD []).forM fun d => do commitPassiveUnmountOfDeleted P f (2 * (← get).nextFiber + 1) d
        detachAlternateSiblings f
      else return)
      (if overlaps w.subtreeFlags 10256 then x else return)
      match w.tag with
      | 0 | 11 | 15 => if overlaps w.flags 2048 then commitHookEffectListUnmount P 9 f w.return_ else return
      | _ => return : React W Unit).run.run s := by
  unfold commitPassiveUnmountOnFiber
  rw [run_bind, run_read hw]
  simp only
  congr 1
  have loop := forIn_is (fun d => do commitPassiveUnmountOfDeleted P f (2 * (← get).nextFiber + 1) d) (w.deletions.getD [])
  rw [← loop]
  simp only [bind_assoc]
  split
  all_goals first
    | contradiction
    | (next h => simp only [h]; cases overlaps w.flags 16 <;> cases overlaps w.subtreeFlags 10256 <;> simp only [Bool.false_eq_true, ite_false, ite_true, bind_assoc, pure_bind, bind_unit]; done)
    | skip

variable {J : Store W → Prop}

/-- What goes in the turn of a fiber: one after the other, and in each of them parents before their children -/
theorem forget_walks (P : Page W) (g : Nat) (free : ∀ f, Keeps J (detachFiber (W := W) f)) : ∀ {ds : List (Nat × Row)} {u : Store W}, J u → Paired u.fibers → (∀ d ∈ ds, Holds u.fibers d) →
    ((fibersOf ds).map (partOf u.fibers)).Nodup → (∀ x ∈ fibersOf ds, Calmly J (goneInto P g x)) →
    Walks J (fibersOf ds) u ((ds.map (·.1)).forM fun d => do commitPassiveUnmountOfDeleted P g (2 * (← get).nextFiber + 1) d)
      (ds.forM fun d => (Row.node d.1 d.2 .nil).turns.forM (Turn.act (goneInto P g) detachFiber))
  | [], u, j, p, _, _, _ => ⟨rfl, fun _ _ h => by cases h; exact ⟨j, (AsWas.refl _).touches p⟩⟩
  | d :: ds, u, j, p, holds, nodup, calm => by
    obtain ⟨w, hw, child, st⟩ := holds d List.mem_cons_self
    have all : fibersOf (d :: ds) = (d.1 :: d.2.all) ++ fibersOf ds := by simp [fibersOf]
    rw [all, List.map_append] at nodup
    obtain ⟨n₁, n₂, apart⟩ := List.nodup_append.1 nodup
    have mem : ∀ x ∈ d.1 :: d.2.all, x ∈ fibersOf (d :: ds) := fun x hx => by rw [all]; exact List.mem_append_left _ hx
    have rowNodup := (List.nodup_cons.1 n₁).2
    have length : d.2.all.length ≤ u.fibers.size := st.length ((List.pairwise_map.1 rowNodup).imp fun ne e => ne (by rw [e]))
    have node := gone_node P g free hw child j p st rowNodup (calm d.1 (mem _ List.mem_cons_self)) (room := 2 * u.nextFiber) fun {t} jt pt stt nt =>
      gone_is P g free jt pt stt nt (fun x hx => calm x (mem x (List.mem_cons_of_mem _ hx))) _ (Nat.mul_le_mul_left 2 length)
    have first : Walks J (d.1 :: d.2.all) u (do commitPassiveUnmountOfDeleted P g (2 * (← get).nextFiber + 1) d.1) ((Row.node d.1 d.2 .nil).turns.forM (Turn.act (goneInto P g) detachFiber)) :=
      .left (by rw [run_bind, run_get]) node
    rw [List.map_cons, forM_cons, forM_cons, all]
    refine first.then fun u₁ j₁ t₁ => ?_
    have same : ∀ x ∈ fibersOf ds, ∀ v, u.fibers[x]? = some v → ∃ v', u₁.fibers[x]? = some v' ∧ Settled v v' := fun x hx v hv => by
      have out : ∀ y, partOf u.fibers y = partOf u.fibers x → y ∉ d.1 :: d.2.all := fun y e m => apart _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem hx) e
      exact t₁.others x v hv (out x rfl) fun a ha => out a (p.other ((alternateOf_some hv).trans ha))
    have here : ∀ d' ∈ ds, ∀ x ∈ d'.1 :: d'.2.all, x ∈ fibersOf ds := fun d' hd' x hx => List.mem_flatMap.2 ⟨d', hd', hx⟩
    have holds' : ∀ d' ∈ ds, Holds u₁.fibers d' := fun d' hd' => by
      obtain ⟨v, hv, c, st⟩ := holds d' (List.mem_cons_of_mem _ hd')
      obtain ⟨v', hv', e⟩ := same d'.1 (here d' hd' _ List.mem_cons_self) v hv
      refine ⟨v', hv', by rw [e.1]; exact c, st.keep fun x hx v hv => ?_⟩
      obtain ⟨v', hv', e⟩ := same x (here d' hd' x (List.mem_cons_of_mem _ hx)) v hv
      exact ⟨v', hv', by rw [e.1], by rw [e.1]⟩
    have parts : (fibersOf ds).map (partOf u₁.fibers) = (fibersOf ds).map (partOf u.fibers) := List.map_congr_left fun x hx => by
      obtain ⟨d', hd', hx'⟩ := List.mem_flatMap.1 hx
      obtain ⟨v, hv⟩ : ∃ v, u.fibers[x]? = some v := by
        obtain ⟨v, hv, _, st⟩ := holds d' (List.mem_cons_of_mem _ hd')
        rcases List.mem_cons.1 hx' with rfl | hx'
        · exact ⟨v, hv⟩
        · exact st.here x hx'
      obtain ⟨v', hv', e⟩ := same x hx v hv
      unfold partOf
      rw [alternateOf_some hv, alternateOf_some hv', e.1]
    exact forget_walks P g free j₁ t₁.paired holds' (by rw [parts]; exact n₂) fun x hx => calm x (by rw [all]; exact List.mem_append_right _ hx)

/-! ## What changes in this phase -/

/-- Nothing has become of these fibers than what may become of them in every phase. -/
def Same (l : List Nat) (fs fs' : Array FiberNode) : Prop := ∀ f ∈ l, ∀ w, fs[f]? = some w → ∃ w', fs'[f]? = some w' ∧ Settled w w'

theorem Same.trans {l : List Nat} {fs fs' fs'' : Array FiberNode} (h : Same l fs fs') (h' : Same l fs' fs'') : Same l fs fs'' := fun f hf w hw => by
  obtain ⟨w', hw', c⟩ := h f hf w hw
  obtain ⟨w'', hw'', c'⟩ := h' f hf w' hw'
  exact ⟨w'', hw'', settled_leaves.trans c c'⟩

/-- The pointers of each fiber to its child and to its sibling are as they were, or gone. -/
structure Cut (fs fs' : Array FiberNode) : Prop where
  size : fs'.size = fs.size
  same : ∀ (f : Nat) (w : FiberNode), fs[f]? = some w → ∃ w', fs'[f]? = some w' ∧ (w'.child = w.child ∨ w'.child = none) ∧ (w'.sibling = w.sibling ∨ w'.sibling = none)

theorem Cut.trans {fs fs' fs'' : Array FiberNode} (h : Cut fs fs') (h' : Cut fs' fs'') : Cut fs fs'' := ⟨h'.size.trans h.size, fun f w hw => by
  obtain ⟨w', hw', a, b⟩ := h.same f w hw
  obtain ⟨w'', hw'', a', b'⟩ := h'.same f w' hw'
  exact ⟨w'', hw'', a'.elim (fun e => a.imp e.trans e.trans) .inr, b'.elim (fun e => b.imp e.trans e.trans) .inr⟩⟩
theorem AsWas.cut {fs fs' : Array FiberNode} (h : AsWas fs fs') : Cut fs fs' := ⟨h.size, fun f w hw => by
  obtain ⟨w', hw', c⟩ := h.same f w hw
  exact ⟨w', hw', .inl (by rw [c.1]), .inl (by rw [c.1])⟩⟩
theorem cut_modify {fs : Array FiberNode} (g : Nat) {change : FiberNode → FiberNode}
    (is : ∀ w, ((change w).child = w.child ∨ (change w).child = none) ∧ ((change w).sibling = w.sibling ∨ (change w).sibling = none)) : Cut fs (fs.modify g change) :=
  ⟨Array.size_modify .., fun f w hw => by
  rw [Array.getElem?_modify, hw]
  split
  · exact ⟨change w, rfl, is w⟩
  · exact ⟨w, rfl, .inl rfl, .inl rfl⟩⟩

theorem detach_cut (fs : Array FiberNode) (f : Nat) : Cut fs (detach fs f) := by
  have one : ∀ (fs : Array FiberNode) g, Cut fs (fs.modify g FiberNode.detached) := fun fs g => cut_modify g fun w => ⟨.inr rfl, .inr rfl⟩
  unfold detach
  cases alternateOf fs f with
  | none => exact one fs f
  | some a => exact (one fs f).trans (one _ a)

/-- All of a fiber but the pointers to what is in it and behind it -/
def _root_.ReactDom.Client.FiberNode.alone (w : FiberNode) : FiberNode := { w.still with child := none, sibling := none }

theorem Settled.alone {v w : FiberNode} (h : Settled v w) : w.alone = v.alone := (congrArg (fun w : FiberNode => ({ w with child := none, sibling := none } : FiberNode)) h.still :)
theorem alone_same {v w : FiberNode} (h : w.alone = v.alone) : Alike v w ∧ w.return_ = v.return_ ∧ w.alternate = v.alternate :=
  have tag : w.tag = v.tag := (congrArg FiberNode.tag h :)
  ⟨⟨tag, (congrArg FiberNode.key h :), (congrArg FiberNode.elementType h :), fun t => by
    have e : (if w.tag = 7 then none else w.stateNode) = if v.tag = 7 then none else v.stateNode := (congrArg FiberNode.stateNode h :)
    rwa [tag, ite_eq_right t, ite_eq_right t] at e⟩, (congrArg FiberNode.return_ h :), (congrArg FiberNode.alternate h :)⟩

/-- From `fs` to `fs'` only these fibers have changed, and only by losing their child or their sibling. -/
structure Trims (l : Nat → Prop) (fs fs' : Array FiberNode) : Prop where
  cut : Cut fs fs'
  others : ∀ f, ¬l f → fs'[f]? = fs[f]?
  alone : ∀ (f : Nat) (w : FiberNode), fs[f]? = some w → ∃ w', fs'[f]? = some w' ∧ w'.alone = w.alone

theorem Trims.refl (l : Nat → Prop) (fs : Array FiberNode) : Trims l fs fs := ⟨(AsWas.refl _).cut, fun _ _ => rfl, fun _ w h => ⟨w, h, rfl⟩⟩
theorem Trims.trans {l : Nat → Prop} {fs fs' fs'' : Array FiberNode} (h : Trims l fs fs') (h' : Trims l fs' fs'') : Trims l fs fs'' :=
  ⟨h.cut.trans h'.cut, fun f no => (h'.others f no).trans (h.others f no), fun f w hw => by
    obtain ⟨w', hw', e⟩ := h.alone f w hw
    obtain ⟨w'', hw'', e'⟩ := h'.alone f w' hw'
    exact ⟨w'', hw'', e'.trans e⟩⟩
theorem Trims.alternates {l : Nat → Prop} {fs fs' : Array FiberNode} (h : Trims l fs fs') (f : Nat) : alternateOf fs' f = alternateOf fs f := by
  cases hw : fs[f]? with
  | none =>
    have : fs'[f]? = none := by have := h.cut.size; grind
    simp [alternateOf, hw, this]
  | some w => obtain ⟨w', hw', e⟩ := h.alone f w hw; rw [alternateOf_some hw, alternateOf_some hw', (alone_same e).2.2]

theorem trims_modify {fs : Array FiberNode} {l : Nat → Prop} {g : Nat} (hg : l g) {change : FiberNode → FiberNode}
    (is : ∀ w, (change w).alone = w.alone ∧ ((change w).child = w.child ∨ (change w).child = none) ∧ ((change w).sibling = w.sibling ∨ (change w).sibling = none)) :
    Trims l fs (fs.modify g change) := by
  refine ⟨cut_modify g fun w => (is w).2, fun f no => ?_, fun f w hw => ?_⟩
  · rw [Array.getElem?_modify, ite_eq_right (by rintro rfl; exact no hg)]
  · rw [Array.getElem?_modify, hw]
    split
    · exact ⟨_, rfl, (is w).1⟩
    · exact ⟨w, rfl, rfl⟩

/-- `detachAlternateSiblings` comes only to the fibers that were in this one before. -/
theorem detachSiblings_gives (free : Free J) {fs : Array FiberNode} {f : Nat} {u : Store W} (j : J u) (cut : Cut fs u.fibers) (same : alternateOf u.fibers f = alternateOf fs f)
    {r : Except Thrown Unit} {u' : Store W} (run : (detachAlternateSiblings f).run.run u = some (r, u')) : J u' ∧ Trims (fun x => Former fs f x ∨ alternateOf fs f = some x) u.fibers u'.fibers := by
  have put : ∀ {t : Store W} (g : Nat) (change : FiberNode → FiberNode), J t → J { t with fibers := t.fibers.modify g change } := fun {t} g change j =>
    free t _ t.ops t.names t.propsOfNode t.fiberOfNode j
  have loop : ∀ (room : Nat) (x : Option Nat) (t : Store W), J t → Cut fs t.fibers → (∀ y, x = some y → Former fs f y) → ∀ r t', (detachAlternateSiblings.cut room x).run.run t = some (r, t') →
      J t' ∧ Trims (fun x => Former fs f x ∨ alternateOf fs f = some x) t.fibers t'.fibers := by
    intro room
    induction room with
    | zero =>
      intro x t j _ _ r t' run
      cases x with
      | none => cases run; exact ⟨j, .refl _ _⟩
      | some y => cases run
    | succ room ih =>
      intro x t j cut old r t' run
      cases x with
      | none => cases run; exact ⟨j, .refl _ _⟩
      | some y =>
        unfold detachAlternateSiblings.cut at run
        cases hw : t.fibers[y]? with
        | none =>
          have : (Client.read y : React W FiberNode).run.run t = none := by unfold Client.read; rw [run_bind, run_get]; simp only [hw]; rfl
          rw [run_bind, this] at run; cases run
        | some w =>
          rw [run_bind, run_read hw] at run
          simp only at run
          rw [run_bind, write_puts] at run
          have step : Trims (fun x => Former fs f x ∨ alternateOf fs f = some x) t.fibers (t.fibers.modify y ({ · with sibling := none })) :=
            trims_modify (.inl (old y rfl)) fun w => ⟨rfl, .inl rfl, .inr rfl⟩
          obtain ⟨j', more⟩ := ih w.sibling { t with fibers := t.fibers.modify y ({ · with sibling := none }) } (put y _ j) (cut.trans step.cut) (fun z hz => by
            have here : y < fs.size := by rw [← cut.size]; exact lt_of_some hw
            obtain ⟨w', hw', -, s⟩ := cut.same y _ (Array.getElem?_eq_getElem here)
            cases hw.symm.trans hw'
            rcases s with s | s
            · exact .next (old y rfl) (Array.getElem?_eq_getElem here) (s.symm.trans hz)
            · rw [s] at hz; cases hz) r t' run
          exact ⟨j', step.trans more⟩
  have nowhere : ∀ {g : Nat} {t : Store W}, t.fibers[g]? = none → (Client.read g : React W FiberNode).run.run t = none := fun h => by unfold Client.read; rw [run_bind, run_get]; simp only [h]; rfl
  unfold detachAlternateSiblings at run
  cases hw : u.fibers[f]? with
  | none => rw [run_bind, nowhere hw] at run; cases run
  | some w =>
    rw [run_bind, run_read hw] at run
    simp only at run
    have alternate : w.alternate = alternateOf fs f := (alternateOf_some hw).symm.trans same
    cases ha : w.alternate with
    | none => rw [ha] at run; cases run; exact ⟨j, .refl _ _⟩
    | some c =>
      rw [ha] at run
      simp only at run
      have hc : alternateOf fs f = some c := alternate.symm.trans ha
      cases hv : u.fibers[c]? with
      | none => rw [run_bind, nowhere hv] at run; cases run
      | some v =>
        rw [run_bind, run_read hv] at run
        simp only at run
        rw [run_bind, write_puts] at run
        simp only at run
        rw [run_bind, run_get] at run
        have step : Trims (fun x => Former fs f x ∨ alternateOf fs f = some x) u.fibers (u.fibers.modify c ({ · with child := none })) := trims_modify (.inr hc) fun w => ⟨rfl, .inr rfl, .inl rfl⟩
        obtain ⟨j', more⟩ := loop _ v.child { u with fibers := u.fibers.modify c ({ · with child := none }) } (put c _ j) (cut.trans step.cut) (fun x hx => by
          have here : c < fs.size := by rw [← cut.size]; exact lt_of_some hv
          obtain ⟨v', hv', s, -⟩ := cut.same c _ (Array.getElem?_eq_getElem here)
          cases hv.symm.trans hv'
          rcases s with s | s
          · exact .first hc (Array.getElem?_eq_getElem here) (s.symm.trans hx)
          · rw [s] at hx; cases hx) r u' run
        exact ⟨j', step.trans more⟩

/-! ## The whole phase -/

/-- What is so all the time while this phase is at work, from `s` on: nothing becomes of the fibers that are there. The other fiber of such a part (`others`) has lost what was in it, or behind it. -/
structure Unmounting (J : Store W → Prop) (s : Store W) (t : Work) (u : Store W) : Prop where
  now : J u
  paired : Paired u.fibers
  cut : Cut s.fibers u.fibers
  there : Same t.row.all s.fibers u.fibers
  others : ∀ (f : Nat) (w : FiberNode), s.fibers[f]? = some w → partOf s.fibers f ∈ t.row.parts s.fibers → ∃ w', u.fibers[f]? = some w' ∧ w'.alone = w.alone

/-- What has gone from the fiber `g` is still as it was. Each fiber needs that until its turn. -/
abbrev Uncleaned (s : Store W) (t : Work) (g : Nat) (u : Store W) : Prop := Same (fibersOf (t.goneFrom g)) s.fibers u.fibers

/-- What is wanted of what happens at single fibers: it changes nothing but what may change in every phase (`Calmly`). And nothing is hidden (#46). -/
structure UnmountCalm (J : Store W → Prop) (P : Page W) (fs : Array FiberNode) (t : Work) : Prop where
  own : ∀ g ∈ t.done, Calmly J (unmountOut P g)
  gone : ∀ d ∈ t.gone, ∀ x ∈ d.1 :: d.2.all, ∀ g, Calmly J (goneInto P g x)
  shown : ∀ g ∈ t.done, ∀ w, fs[g]? = some w → w.tag ≠ 22

theorem UnmountCalm.moved {P : Page W} {fs fs' : Array FiberNode} {t : Work} (c : UnmountCalm J P fs t) (m : Moved t.row.all fs fs') : UnmountCalm J P fs' t := by
  have back : ∀ g w', fs'[g]? = some w' → ∃ w m, fs[g]? = some w ∧ Shifts m w w' := fun g w' hw' => by
    have here : g < fs.size := by rw [← m.size]; exact lt_of_some hw'
    obtain ⟨v, m, hv, e, -⟩ := m.same g _ (Array.getElem?_eq_getElem here)
    cases hw'.symm.trans hv
    exact ⟨_, m, Array.getElem?_eq_getElem here, e⟩
  refine ⟨c.own, c.gone, fun g hg w hw => ?_⟩
  obtain ⟨v, m, hv, e⟩ := back g w hw
  rw [e.tag]; exact c.shown g hg v hv

/-- A step that changes nothing else -/
theorem Unmounting.calm {s : Store W} {t : Work} {u u' : Store W} (i : Unmounting J s t u) (j : J u') (h : AsWas u.fibers u'.fibers) :
    Unmounting J s t u' ∧ ∀ l, Same l s.fibers u.fibers → Same l s.fibers u'.fibers := by
  have keep : ∀ l, Same l s.fibers u.fibers → Same l s.fibers u'.fibers := fun l sm => sm.trans fun f _ w hw => h.same f w hw
  refine ⟨⟨j, (parts_same h.alternates).2 i.paired, i.cut.trans h.cut, keep _ i.there, fun f w hw hp => ?_⟩, keep⟩
  obtain ⟨w', hw', e⟩ := i.others f w hw hp
  obtain ⟨w'', hw'', c⟩ := h.same f w' hw'
  exact ⟨w'', hw'', c.alone.trans e⟩

section
variable {P : Page W} {s : Store W} {t : Work}

theorem unmountInto_gives (free : Free J) (h : Finished s.fibers t) (calm : UnmountCalm J P s.fibers t) {g : Nat} (hg : g ∈ t.done) {u : Store W} (i : Unmounting J s t u) (ok : Uncleaned s t g u)
    {r : Except Thrown Unit} {u' : Store W} (run : (unmountInto P g).run.run u = some (r, u')) : Unmounting J s t u' ∧ ∀ k ∈ t.done, k ≠ g → Uncleaned s t k u → Uncleaned s t k u' := by
  have inRow := done_all _ g hg
  obtain ⟨w₀, hw₀, drops⟩ := h.drops g hg
  obtain ⟨w, hw, c⟩ := i.there g inRow w₀ hw₀
  obtain ⟨sub, once, there, elsewhere⟩ := h.goneApart hg
  unfold unmountInto at run
  rw [run_bind, run_read hw] at run
  simp only at run
  rw [show w.flags = w₀.flags by rw [c.1], show w.deletions = w₀.deletions by rw [c.1]] at run
  cases f16 : overlaps w₀.flags 16 with
  | false => rw [f16] at run; cases run; exact ⟨i, fun _ _ _ h => h⟩
  | true =>
    simp only [f16, ite_true] at run
    rw [Drops.these drops] at run
    have same : ∀ x ∈ fibersOf (t.goneFrom g), alternateOf u.fibers x = alternateOf s.fibers x := fun x hx => by
      obtain ⟨d, hd, hx'⟩ := List.mem_flatMap.1 hx
      obtain ⟨v, hv⟩ : ∃ v, s.fibers[x]? = some v := by
        obtain ⟨v, hv, _, st⟩ := h.gone d (sub d hd)
        rcases List.mem_cons.1 hx' with rfl | hx'
        · exact ⟨v, hv⟩
        · exact st.here x hx'
      obtain ⟨v', hv', c⟩ := ok x hx v hv
      rw [alternateOf_some hv, alternateOf_some hv', c.1]
    have parts : (fibersOf (t.goneFrom g)).map (partOf u.fibers) = (fibersOf (t.goneFrom g)).map (partOf s.fibers) := List.map_congr_left fun x hx => by unfold partOf; rw [same x hx]
    have holds : ∀ d ∈ t.goneFrom g, Holds u.fibers d := fun d hd => by
      obtain ⟨v, hv, c, st⟩ := h.gone d (sub d hd)
      have mem : ∀ x ∈ d.1 :: d.2.all, x ∈ fibersOf (t.goneFrom g) := fun x hx => List.mem_flatMap.2 ⟨d, hd, hx⟩
      obtain ⟨v', hv', e⟩ := ok d.1 (mem _ List.mem_cons_self) v hv
      refine ⟨v', hv', by rw [e.1]; exact c, st.keep fun x hx v hv => ?_⟩
      obtain ⟨v', hv', e⟩ := ok x (mem x (List.mem_cons_of_mem _ hx)) v hv
      exact ⟨v', hv', by rw [e.1], by rw [e.1]⟩
    have detaches : ∀ f, Keeps (fun v : Store W => J v ∧ Cut s.fibers v.fibers) (detachFiber f) := fun f => by
      unfold detachFiber
      refine .read fun v w i hw e v' run => ?_
      have : (detachFiber f).run.run v = some (e, v') := by unfold detachFiber; rw [run_bind, run_read hw]; exact run
      obtain ⟨names, nodes, gives⟩ := detachFiber_gives hw
      cases gives.symm.trans this
      exact ⟨free v _ v.ops v.names _ _ i.1, i.2.trans (detach_cut _ _)⟩
    have quiet : ∀ x ∈ fibersOf (t.goneFrom g), Calmly (fun v : Store W => J v ∧ Cut s.fibers v.fibers) (goneInto P g x) := fun x hx v e v' i run => by
      obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨j, as⟩ := calm.gone d (sub d hd) x hx g v e v' i.1 run
      exact ⟨⟨j, i.2.trans as.cut⟩, as⟩
    have walks := forget_walks (J := fun v : Store W => J v ∧ Cut s.fibers v.fibers) P g detaches ⟨i.now, i.cut⟩ i.paired holds (by rw [parts]; exact once) quiet
    -- Whoever is of another part isn't touched.
    have beside : ∀ {u₁ : Store W}, Touches (fibersOf (t.goneFrom g)) u.fibers u₁.fibers → ∀ l : List Nat, (∀ y ∈ l, ∀ x ∈ fibersOf (t.goneFrom g), partOf s.fibers x ≠ partOf s.fibers y) →
        Same l s.fibers u.fibers → Same l s.fibers u₁.fibers := fun touches l out sm => fun y hy v hv => by
      obtain ⟨v', hv', c⟩ := sm y hy v hv
      obtain ⟨v'', hv'', c'⟩ := touches.others y v' hv' (fun m => out y hy y m rfl) fun a ha m => by
        have : alternateOf s.fibers y = some a := by rw [alternateOf_some hv, ← ha, c.1]
        exact out y hy a m (h.paired.other this)
      exact ⟨v'', hv'', settled_leaves.trans c c'⟩
    have after : ∀ {u₁ : Store W}, (J u₁ ∧ Cut s.fibers u₁.fibers) ∧ Touches (fibersOf (t.goneFrom g)) u.fibers u₁.fibers →
        Unmounting J s t u₁ ∧ ∀ k ∈ t.done, k ≠ g → Uncleaned s t k u → Uncleaned s t k u₁ := fun ⟨⟨j, cut⟩, touches⟩ =>
      ⟨⟨j, touches.paired, cut, beside touches _ (fun y hy x hx => there x hx y hy) i.there, fun f w hw hp => by
        obtain ⟨w', hw', e⟩ := i.others f w hw hp
        obtain ⟨y, hy, part⟩ := List.mem_map.1 hp
        have out : ∀ a, partOf s.fibers a = partOf s.fibers f → a ∉ fibersOf (t.goneFrom g) := fun a e m => there a m y hy (e.trans part.symm)
        obtain ⟨w'', hw'', c⟩ := touches.others f w' hw' (out f rfl) fun a ha => out a (h.paired.other ((alternateOf_some hw).trans ((alone_same e).2.2.symm.trans ha)))
        exact ⟨w'', hw'', c.alone.trans e⟩⟩, fun k hk ne => beside touches _ fun y hy x hx => elsewhere k hk ne x hx y hy⟩
    rw [run_bind, walks.1] at run
    cases loop : ((t.goneFrom g).forM fun d => (Row.node d.1 d.2 .nil).turns.forM (Turn.act (goneInto P g) detachFiber)).run.run u with
    | none => rw [loop] at run; cases run
    | some p =>
      have after := after (walks.2 _ _ loop)
      obtain ⟨a | a, u₁⟩ := p
      · rw [loop] at run; cases run; exact after
      · rw [loop] at run
        simp only at run
        obtain ⟨i₁, ok₁⟩ := after
        obtain ⟨w₁, hw₁, c₁⟩ := i₁.there g inRow w₀ hw₀
        obtain ⟨j₂, trims⟩ := detachSiblings_gives free i₁.now i₁.cut (by rw [alternateOf_some hw₀, alternateOf_some hw₁, c₁.1]) run
        have old := h.old g hg (by simp [hasFlag, hw₀, f16])
        have keep : ∀ l : List Nat, (∀ y ∈ l, ¬(Former s.fibers g y ∨ alternateOf s.fibers g = some y)) → Same l s.fibers u₁.fibers → Same l s.fibers u'.fibers := fun l out sm y hy v hv => by
          obtain ⟨v', hv', c⟩ := sm y hy v hv
          exact ⟨v', (trims.others y (out y hy)).trans hv', c⟩
        refine ⟨⟨j₂, (parts_same trims.alternates).2 i₁.paired, i₁.cut.trans trims.cut, keep _ (fun y hy => ?_) i₁.there, fun f w hw hp => by
          obtain ⟨w', hw', e⟩ := i₁.others f w hw hp
          obtain ⟨w'', hw'', e'⟩ := trims.alone f w' hw'
          exact ⟨w'', hw'', e'.trans e⟩⟩, fun k hk ne ok => keep _ (fun y hy => ?_) (ok₁ k hk ne ok)⟩
        · rintro (o | a)
          · exact (old y o).1 hy
          · exact pairwise_two (R := fun x y => partOf s.fibers x ≠ partOf s.fibers y) Ne.symm (List.pairwise_map.1 (List.nodup_append.1 h.nodup).1) y hy g inRow (h.paired g y a).1 (h.paired.other a)
        · rintro (o | a)
          · exact (old y o).2 k hk ne hy
          · exact (h.goneApart hk).2.2.1 y hy g inRow (h.paired.other a)

theorem unmount_turned (free : Free J) (h : Finished s.fibers t) (calm : UnmountCalm J P s.fibers t) :
    ∀ g ∈ t.done, Turned (Unmounting J s t) (Uncleaned s t) (commitPassiveUnmountOnFiber P) (unmountInto P) (unmountOut P) (goesIn s.fibers 10256) g := by
  have out : ∀ g ∈ t.done, ∀ u, Unmounting J s t u → ∀ e u', (unmountOut P g).run.run u = some (e, u') → Left (Unmounting J s t) (Uncleaned s t) [] u u' := fun g hg u i e u' run => by
    obtain ⟨j, as⟩ := calm.own g hg u e u' i.now run
    obtain ⟨i', keep⟩ := i.calm j as
    exact ⟨i', fun k _ ok => keep _ ok⟩
  intro g hg
  have inRow := done_all _ g hg
  refine ⟨fun u i ok e u' run => ?_, out g hg, fun u i ok x keeps => ?_⟩
  · obtain ⟨i', rest⟩ := unmountInto_gives free h calm hg i ok run
    refine ⟨i', fun k no ok => ?_⟩
    by_cases hk : k ∈ t.done
    · exact rest k hk (fun e => no (List.mem_singleton.2 e)) ok
    · intro y hy; rw [goneFrom_none hk] at hy; cases hy
  · obtain ⟨w₀, hw₀⟩ := h.stands.here g inRow
    obtain ⟨w, hw, c⟩ := i.there g inRow w₀ hw₀
    have deep : goesIn s.fibers 10256 g = overlaps w.subtreeFlags 10256 := by rw [goesIn_is hw₀, c.1]
    rw [unmount_body P hw (by rw [c.tag]; exact calm.shown g hg w₀ hw₀)]
    unfold around
    have first : (unmountInto P g).run.run u = (if overlaps w.flags 16 then do
        (w.deletions.getD []).forM fun d => do commitPassiveUnmountOfDeleted P g (2 * (← get).nextFiber + 1) d
        detachAlternateSiblings g
      else return : React W Unit).run.run u := by unfold unmountInto; rw [run_bind, run_read hw]
    rw [run_bind, run_bind, ← first]
    cases hi : (unmountInto P g).run.run u with
    | none => rfl
    | some p =>
      obtain ⟨a | a, u₁⟩ := p
      · rfl
      · obtain ⟨i₁, -⟩ := unmountInto_gives free h calm hg i ok hi
        have last : ∀ u₂, Unmounting J s t u₂ → (match w.tag with
            | 0 | 11 | 15 => if overlaps w.flags 2048 then commitHookEffectListUnmount P 9 g w.return_ else return
            | _ => return : React W Unit).run.run u₂ = (unmountOut P g).run.run u₂ := fun u₂ i₂ => by
          obtain ⟨w₂, hw₂, c₂⟩ := i₂.there g inRow w₀ hw₀
          unfold unmountOut
          rw [run_bind, run_read hw₂, c.1, c₂.1]
        simp only
        rw [deep]
        cases hd : overlaps w.subtreeFlags 10256 with
        | false => simp only [Bool.false_eq_true, ite_false, pure_bind]; exact last u₁ i₁
        | true =>
          simp only [ite_true]
          rw [run_bind, run_bind]
          cases hx : x.run.run u₁ with
          | none => rfl
          | some q =>
            obtain ⟨b | b, u₂⟩ := q
            · rfl
            · exact last u₂ (keeps (by rw [deep, hd]) u₁ hi _ u₂ hx)

variable {fs : Array FiberNode} {f room : Nat} {inside : Row}

/-- So the next phase finds the fibers that are there as this one did. -/
theorem Unmounting.kept {u : Store W} (i : Unmounting J s t u) (moved : Moved t.row.all fs s.fibers) : Kept t.row.all fs u.fibers := moved.kept.trans fun f hf w hw => by
  obtain ⟨w', hw', c⟩ := i.there f hf w hw
  exact ⟨w', _, hw', c.shifts, by rw [c.1]⟩

theorem Unmounting.begins (h : Finished s.fibers t) (j : J s) : Unmounting J s t s := ⟨j, h.paired, (AsWas.refl _).cut, fun _ _ w hw => ⟨w, hw, settled_leaves.refl w⟩, fun _ w hw _ => ⟨w, hw, rfl⟩⟩

/-- **The phase that cleans up effects of `useEffect` is a list of turns.** In the one before what is in a fiber, all is cleaned up that has gone from it, parents before their children
(`forget_walks`). In the one behind it a component cleans up its own effects that are going to run again. So children come before their parents. `fs` are the fibers as the render has left them
(`mutation_is`). -/
theorem passiveUnmount_is (P : Page W) (free : Free J) (j : J s) (h : Rendered fs t) (moved : Moved t.row.all fs s.fibers) (top : t.row = .node f inside .nil) (calm : UnmountCalm J P fs t)
    (enough : 2 * inside.all.length < room) :
    (commitPassiveUnmountEffects P room f).run.run s = ((t.row.down (goesIn fs 10256)).turns.forM (Turn.act (unmountInto P) (unmountOut P))).run.run s ∧
      ∀ r s', (commitPassiveUnmountEffects P room f).run.run s = some (r, s') → Unmounting J s t s' := by
  have h' := h.toFinished.moved moved
  have goes : goesIn s.fibers 10256 = goesIn fs 10256 := funext (moved.goesIn 10256)
  have done := down_done (mask := 10256) (by decide) h.marked
  have turned := unmount_turned free h' (calm.moved moved)
  rw [goes] at turned
  have all := turn_from (fun u i => (top ▸ h'.stands : Stands s.fibers (.node f inside .nil)).keep fun g hg w hw => by
      obtain ⟨w', hw', c⟩ := i.there g (top ▸ hg) w hw
      exact ⟨w', hw', by rw [c.1], by rw [c.1]⟩)
    (top ▸ ((down_all _ _).nodup h.once)) (top ▸ fun g hg => turned g (done g hg)) (Unmounting.begins h' j) (fun _ _ _ _ w hw => ⟨w, hw, settled_leaves.refl w⟩) enough
  rw [← top] at all
  exact ⟨all.1, fun r s' run => (all.2 r s' (all.1.symm.trans run)).now⟩

/-- **It does the same as the turns of all fibers that the render has begun**, and of no other ones. -/
theorem passiveUnmount_begun (P : Page W) (free : Free J) (j : J s) (h : Rendered fs t) (moved : Moved t.row.all fs s.fibers) (top : t.row = .node f inside .nil) (calm : UnmountCalm J P fs t)
    (enough : 2 * inside.all.length < room) : (commitPassiveUnmountEffects P room f).run.run s = (t.begun.turns.forM (Turn.act (unmountInto P) (unmountOut P))).run.run s := by
  have h' := h.toFinished.moved moved
  have done := down_done (mask := 10256) (by decide) h.marked
  rw [(passiveUnmount_is P free j h moved top calm enough).1]
  refine (begun_from (I := Unmounting J s t) (Ok := Uncleaned s t) (by decide) (by decide) h.marked ((down_all _ _).nodup h.once) (fun g hg => ?_) (fun g hg idle u i => ?_) (Unmounting.begins h' j)
    fun _ _ _ _ w hw => ⟨w, hw, settled_leaves.refl w⟩).1.symm
  · have := unmount_turned free h' (calm.moved moved) g (done g hg)
    exact ⟨this.first, this.last⟩
  · obtain ⟨w₀, hw₀⟩ := h.stands.here g (done_all _ g hg)
    obtain ⟨w₁, m, hw₁, e, -⟩ := moved.same g w₀ hw₀
    obtain ⟨w, hw, c⟩ := i.there g (done_all _ g hg) w₁ hw₁
    have idle : overlaps w.flags 10256 = false := by rw [c.1]; exact e.less (by simpa [hasFlag, hw₀] using idle)
    constructor
    · unfold unmountInto
      rw [run_bind, run_read hw]
      simp only [overlaps_part (part := 16) (by decide) idle, Bool.false_eq_true, ite_false]
      rfl
    · unfold unmountOut
      rw [run_bind, run_read hw]
      simp only [overlaps_part (part := 2048) (by decide) idle, Bool.false_eq_true, ite_false]
      split <;> rfl

end

end

/-! ## An example -/

/-- A root with a component (1). In it was the component 2 with the component 3 in it, and now there is the component 4. -/
private def swapped : Work := .through 0 [] [] (.through 1 [(2, .node 3 .nil .nil)] [] (.skipped 4 .nil .nil) .nil) .nil

-- Each fiber has two turns: one before what is in it, which cleans up what has gone from it, and one behind that.
#guard swapped.begun.turns = [.into 0, .into 1, .into 4, .out 4, .out 1, .out 0] ∧ swapped.goneFrom 1 = [(2, .node 3 .nil .nil)]
-- In the first one of the component 1, the component 2 comes before the one that was in it. Each is detached when all in it is done.
#guard (swapped.goneFrom 1).flatMap (fun d => (Row.node d.1 d.2 .nil).turns) = [.into 2, .into 3, .out 3, .out 2]

end ReactDom.Client.Tree
