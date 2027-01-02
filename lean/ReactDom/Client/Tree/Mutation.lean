import ReactDom.Client.Tree.Rendered

/-!
# In which order the DOM changes

The first phase of a commit that changes something (`commitMutationEffects`) goes through the fibers that the render has begun, like the later ones (`Visits.lean`). But here a fiber has two turns, one
before what is in it and one behind that:

- **`mutationInto`**: an effect event gets its new function, and what has gone from the fiber is taken away, one after the other (`deletion_node`), parents before their children.
- **`mutationOut`**: the fiber gets its place. Then a component cleans up and runs its effects of `useInsertionEffect`, and cleans up those of `useLayoutEffect`. An element gets its new properties.

**`mutation_is`** says that the phase is the list of these turns. **`mutation_begun`** says that it does the same as the turns of all fibers that the render has begun, in this order, and of no other
ones. It needn't come to each of them: it doesn't go into a fiber in which nothing is to be done, and the turns of those in it would do nothing. Of a single fiber both want what `MutationCalm` says.
What is asked of the DOM in a turn isn't said here.

Behind this phase the fibers aren't quite what the render has left: they have lost some flags, and what has gone has no `return_` any more (`Moved`). **`layout_behind`** and **`passiveMount_behind`**
say that the later phases do the same as the turns of all fibers that the render has begun all the same. Children have them before their parents, and only a fragment (7) has its own first in the
layout phase.
-/

namespace ReactDom.Client.Tree

section
variable {W α β : Type}

/-! ## A turn -/

/-- What the mutation phase does at a fiber before anything else -/
def mutationBefore (P : Page W) (f : Nat) (w : FiberNode) : React W Unit := do
  match w.tag with
  | 0 | 11 | 14 | 15 => if overlaps w.flags 4 then commitEvents f
  | 7 => if overlaps w.flags 512 then commitMutationEffectsOnFiber.detachRef P w
  | 1 | 3 | 5 | 6 | 8 | 9 | 10 | 12 | 16 => return
  | _ => stops

/-- Then each fiber that has gone from it is taken away. -/
def remove (P : Page W) (f d : Nat) : React W Unit := do
  let all := (← get).nextFiber
  commitDeletion P f (2 * all + 1) (some (← nodeOf (← hostParent all (some f)))) d
  for g in d :: (← Client.read d).alternate.toList do write g ({ · with return_ := none })

/-- And what it does at a fiber behind all that are in it, when that has its place -/
def mutationAfter (P : Page W) (f : Nat) (w : FiberNode) : React W Unit := do
  match w.tag with
  | 0 | 11 | 14 | 15 => if overlaps w.flags 4 then
      commitHookEffectListUnmount P 3 f w.return_
      commitHookEffectListMount P 3 f
      commitHookEffectListUnmount P 5 f w.return_
  | 5 => do
      if overlaps w.flags 512 then commitMutationEffectsOnFiber.detachRef P w
      let node ← (w.stateNode : Option Nat)
      if overlaps (← Client.read f).flags 32 then ask [.content node []]
      if overlaps w.flags 4 then
        let old ← match w.alternate with | some c => do pure (← Client.read c).memoizedProps | none => pure w.memoizedProps
        match w.type, old, w.memoizedProps with
        | .text tag, .obj _ (.object last), .obj _ (.object next) => let (last, next) := nodesOfBoth last next; setNames (updateProperties (← get).names node tag last next)
        | _, _, _ => stops
        modify fun s => { s with propsOfNode := (node, w.memoizedProps) :: s.propsOfNode.filter (·.1 != node) }
  | 6 => if overlaps w.flags 4 then
      let .text s := w.memoizedProps | stops
      ask [.data (← (w.stateNode : Option Nat)) s]
  | 1 => if overlaps w.flags 512 then commitMutationEffectsOnFiber.detachRef P w
  | _ => return

def mutationInto (P : Page W) (f : Nat) : React W Unit := do
  let w ← Client.read f
  mutationBefore P f w
  (w.deletions.getD []).forM (remove P f)
def mutationOut (P : Page W) (f : Nat) : React W Unit := do
  let w ← Client.read f
  commitReconciliationEffects f
  mutationAfter P f w

theorem bind_unit (x : React W Unit) : (x >>= fun _ => pure ()) = x := bind_pure x

theorem forIn_is (g : α → React W PUnit) : ∀ as : List α, (forIn as PUnit.unit fun a _ => do g a; pure (ForInStep.yield PUnit.unit)) = as.forM g
  | [] => rfl
  | a :: as => by rw [List.forIn_cons, forM_cons, bind_assoc]; exact bind_congr fun _ => (pure_bind ..).trans (forIn_is g as)

theorem traverse_is (P : Page W) (f : Nat) (x : React W Unit) (w : FiberNode) : commitMutationEffectsOnFiber.traverse P f x w = (do
    (w.deletions.getD []).forM (remove P f)
    if overlaps w.subtreeFlags 13886 then x
    commitReconciliationEffects f) := by
  rw [← forIn_is]
  unfold commitMutationEffectsOnFiber.traverse remove
  simp only [bind_assoc, pure_bind]

/-- These are the parts of `commitMutationEffectsOnFiber`, when nothing is hidden. -/
theorem mutation_body (P : Page W) {f : Nat} {s : Store W} {w : FiberNode} (hw : s.fibers[f]? = some w) (shown : w.tag ≠ 13 ∧ w.tag ≠ 22 ∧ w.tag ≠ 31) (x : React W Unit) :
    (commitMutationEffectsOnFiber P f x).run.run s = (do
      mutationBefore P f w
      (w.deletions.getD []).forM (remove P f)
      if overlaps w.subtreeFlags 13886 then x
      commitReconciliationEffects f
      mutationAfter P f w : React W Unit).run.run s := by
  unfold commitMutationEffectsOnFiber
  rw [run_bind, run_read hw]
  simp only [traverse_is]
  congr 1
  generalize (w.deletions.getD []).forM (remove P f) = first
  generalize commitReconciliationEffects f = place
  obtain ⟨n13, n22, n31⟩ := shown
  split
  all_goals first
    | contradiction
    | (rw [show mutationBefore P f w = stops by unfold mutationBefore; split <;> first | rfl | contradiction]; rfl)
    | next h =>
      unfold mutationBefore mutationAfter
      simp only [h]
      cases overlaps w.flags 4 <;> cases overlaps w.flags 512 <;> cases overlaps w.subtreeFlags 13886 <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, bind_assoc, pure_bind, bind_unit] <;> rfl

/-! ## What may change in a fiber -/

/-- What may become of a fiber while the DOM changes: what may become of it in every phase (`Settled`), its `return_` can go, and so can 2 and 32 in its flags, since it has its place now or a text
in it is gone. The flags `mask` are those that it still has. -/
structure Shifts (mask : Nat) (v w : FiberNode) : Prop where
  keeps : mask &&& 4294967261 = 4294967261
  node : v.tag ≠ 7 → w.stateNode = v.stateNode
  up : w.return_ = v.return_ ∨ w.return_ = none
  is : w = { v with lanes := w.lanes, childLanes := w.childLanes, refCleanup := w.refCleanup, stateNode := w.stateNode, return_ := w.return_, flags := v.flags &&& mask }

/-- There is such a mask for a fiber that keeps all its flags. -/
theorem and_all (a : Nat) : a &&& (a ||| 4294967261) = a ∧ (a ||| 4294967261) &&& 4294967261 = 4294967261 := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;> simp only [Nat.testBit_and, Nat.testBit_or] <;> cases a.testBit i <;> simp

theorem Settled.shifts {v w : FiberNode} (h : Settled v w) : Shifts (v.flags ||| 4294967261) v w := ⟨(and_all _).2, h.2, .inl (by rw [h.1]), by rw [(and_all _).1, h.1]⟩
theorem Shifts.tag {m : Nat} {v w : FiberNode} (h : Shifts m v w) : w.tag = v.tag := by rw [h.is]
theorem Shifts.alike {m : Nat} {v w : FiberNode} (h : Shifts m v w) : Alike v w := ⟨h.tag, by rw [h.is], by rw [h.is], h.node⟩
theorem Shifts.trans {m m' : Nat} {u v w : FiberNode} (h : Shifts m u v) (h' : Shifts m' v w) : Shifts (m &&& m') u w := by
  refine ⟨by rw [Nat.and_assoc, h'.keeps, h.keeps], fun t => (h'.node (by rw [h.tag]; exact t)).trans (h.node t), h'.up.elim (fun e => h.up.imp e.trans e.trans) .inr, ?_⟩
  have flags : v.flags = u.flags &&& m := by rw [h.is]
  rw [← Nat.and_assoc, ← flags, h'.is, h.is]

/-- A flag that isn't 2 or 32 is still there, and a flag that wasn't there isn't now. -/
theorem Shifts.flags {m part : Nat} {v w : FiberNode} (h : Shifts m v w) (sub : part &&& 4294967261 = part) : overlaps w.flags part = overlaps v.flags part := by
  have : part &&& m = part := by rw [← sub, Nat.and_assoc, Nat.and_comm 4294967261 m, h.keeps]
  rw [h.is]
  unfold overlaps
  rw [Nat.and_assoc, Nat.and_comm m part, this]
theorem Shifts.less {m part : Nat} {v w : FiberNode} (h : Shifts m v w) (no : overlaps v.flags part = false) : overlaps w.flags part = false := by
  rw [h.is]
  unfold overlaps at *
  have no : v.flags &&& part = 0 := by simpa using no
  rw [Nat.and_assoc, Nat.and_comm m part, ← Nat.and_assoc, no, Nat.zero_and]; rfl

/-- From `fs` to `fs'` nothing else has become of any fiber, and there are no others. Those in `kept` still have their `return_`. -/
structure Moved (kept : List Nat) (fs fs' : Array FiberNode) : Prop where
  size : fs'.size = fs.size
  same : ∀ (f : Nat) (w : FiberNode), fs[f]? = some w → ∃ w' mask, fs'[f]? = some w' ∧ Shifts mask w w' ∧ (f ∈ kept → w'.return_ = w.return_)

theorem AsWas.moved {kept : List Nat} {fs fs' : Array FiberNode} (h : AsWas fs fs') : Moved kept fs fs' := ⟨h.size, fun f w hw => by
  obtain ⟨w', hw', c⟩ := h.same f w hw
  exact ⟨w', _, hw', c.shifts, fun _ => by rw [c.1]⟩⟩

theorem Moved.trans {kept : List Nat} {fs fs' fs'' : Array FiberNode} (h : Moved kept fs fs') (h' : Moved kept fs' fs'') : Moved kept fs fs'' := ⟨h'.size.trans h.size, fun f w hw => by
  obtain ⟨w', m, hw', e, k⟩ := h.same f w hw
  obtain ⟨w'', m', hw'', e', k'⟩ := h'.same f w' hw'
  exact ⟨w'', _, hw'', e.trans e', fun i => (k' i).trans (k i)⟩⟩

section
variable {kept : List Nat} {fs fs' : Array FiberNode}

theorem Moved.stands (h : Moved kept fs fs') {r : Row} (st : Stands fs r) : Stands fs' r := st.keep fun f _ w hw => by
  obtain ⟨w', m, hw', e, -⟩ := h.same f w hw
  exact ⟨w', hw', by rw [e.is], by rw [e.is]⟩
theorem Moved.returns (h : Moved kept fs fs') {r : Row} {up : Option Nat} (rt : Returns fs up r) (sub : ∀ f ∈ r.all, f ∈ kept) : Returns fs' up r := rt.keep fun f hf w hw => by
  obtain ⟨w', m, hw', -, k⟩ := h.same f w hw
  exact ⟨w', hw', k (sub f hf)⟩
theorem Moved.holds (h : Moved kept fs fs') {d : Nat × Row} (hd : Holds fs d) : Holds fs' d := by
  obtain ⟨w, hw, c, st⟩ := hd
  obtain ⟨w', m, hw', e, -⟩ := h.same d.1 w hw
  exact ⟨w', hw', by rw [e.is]; exact c, h.stands st⟩
theorem Moved.alternates (h : Moved kept fs fs') (f : Nat) : alternateOf fs' f = alternateOf fs f := by
  cases hw : fs[f]? with
  | none =>
    have : fs'[f]? = none := by have := h.size; grind
    simp [alternateOf, hw, this]
  | some w => obtain ⟨w', m, hw', e, -⟩ := h.same f w hw; rw [alternateOf_some hw, alternateOf_some hw', e.is]

/-- One step: a fiber gets another `return_`, or loses flags. -/
theorem moved_modify {g : Nat} {change : FiberNode → FiberNode} (is : ∀ w, ∃ mask, Shifts mask w (change w)) (ret : g ∈ kept → ∀ w, (change w).return_ = w.return_) :
    Moved kept fs (fs.modify g change) := by
  refine ⟨Array.size_modify .., fun f w hw => ?_⟩
  rw [Array.getElem?_modify, hw]
  by_cases e : g = f
  · subst e
    obtain ⟨m, is⟩ := is w
    exact ⟨change w, m, by simp, is, fun k => ret k w⟩
  · exact ⟨w, _, by simp [e], (settled_leaves.refl w).shifts, fun _ => rfl⟩

end

/-! ## The search for a place only looks -/

/-- As long as `I` holds, it changes nothing. -/
def Looks (I : Store W → Prop) (x : React W α) : Prop := ∀ s r s', I s → x.run.run s = some (r, s') → s' = s

variable {I : Store W → Prop}

theorem Looks.keeps {x : React W α} (h : Looks I x) : Keeps I x := fun s r s' i e => h s r s' i e ▸ i
theorem Looks.pure (a : α) : Looks I (pure a : React W α) := fun _ _ _ _ e => by cases e; rfl
theorem Looks.get : Looks I (get : React W (Store W)) := fun _ _ _ _ e => by cases e; rfl
theorem Looks.stops : Looks I (stops : React W α) := fun _ _ _ _ e => nomatch e
theorem Looks.lift (o : Option α) : Looks I (liftM o : React W α) := fun _ _ _ _ e => by cases o <;> cases e; rfl
theorem Looks.bind {x : React W α} {g : α → React W β} (h : Looks I x) (h' : ∀ a, Looks I (g a)) : Looks I (x >>= g) := fun s r s' i e => by
  rw [run_bind] at e
  cases hx : x.run.run s with
  | none => rw [hx] at e; cases e
  | some p =>
    obtain ⟨a | a, s₁⟩ := p <;> rw [hx] at e
    · cases e; exact h _ _ _ i hx
    · cases h _ _ _ i hx; exact h' a _ _ _ i e
theorem Looks.read (f : Nat) : Looks I (Client.read f) := .bind .get fun _ => .lift _

theorem looks_hostParent : ∀ (room : Nat) (f : Option Nat), Looks I (hostParent room f : React W Nat)
  | room, none => by unfold hostParent; exact .stops
  | 0, some _ => by unfold hostParent; exact .stops
  | room + 1, some f => by
    unfold hostParent
    refine .bind (.read f) fun w => ?_
    split
    · exact .pure _
    · exact looks_hostParent room w.return_

theorem looks_nodeOf (f : Nat) : Looks I (nodeOf f : React W Nat) := .bind (.read f) fun w => by split <;> first | exact .pure _ | exact .lift _

/-- Where a fiber of a row can get to by its pointers -/
theorem row_links {fs : Array FiberNode} : ∀ {r : Row} {up : Option Nat}, Stands fs r → Returns fs up r → ∀ f ∈ r.all, ∀ w, fs[f]? = some w →
    (∀ n, w.sibling = some n → n ∈ r.all ∧ ∀ v, fs[n]? = some v → v.return_ = w.return_) ∧ (∀ c, w.child = some c → c ∈ r.all ∧ ∀ v, fs[c]? = some v → v.return_ = some f) ∧
      (w.return_ = up ∨ ∃ u ∈ r.all, w.return_ = some u)
  | .node g inside behind, up, ⟨⟨w, hw, child, sibling⟩, st₁, st₂⟩, ⟨⟨w', hw', ret⟩, rt₁, rt₂⟩, f, hf, v, hv => by
    cases hw.symm.trans hw'
    have head : ∀ {r : Row} {up : Option Nat}, Returns fs up r → ∀ n, r.first = some n → n ∈ r.all ∧ ∀ v, fs[n]? = some v → v.return_ = up := by
      intro r up rt n hn
      cases r with
      | nil => cases hn
      | node m _ _ => cases hn; obtain ⟨⟨x, hx, e⟩, -⟩ := rt; exact ⟨List.mem_cons_self, fun v hv => by cases hx.symm.trans hv; exact e⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · cases hw.symm.trans hv
      refine ⟨fun n hn => ?_, fun c hc => ?_, .inl ret⟩
      · obtain ⟨m, e⟩ := head rt₂ n (sibling ▸ hn)
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ m), fun v hv => (e v hv).trans ret.symm⟩
      · obtain ⟨m, e⟩ := head rt₁ c (child ▸ hc)
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ m), e⟩
    · rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨a, b, c⟩ := row_links st₁ rt₁ f hf v hv
        have sub : ∀ {x}, x ∈ inside.all → x ∈ (Row.node g inside behind).all := fun m => List.mem_cons_of_mem _ (List.mem_append_left _ m)
        exact ⟨fun n hn => ⟨sub (a n hn).1, (a n hn).2⟩, fun n hn => ⟨sub (b n hn).1, (b n hn).2⟩, .inr (c.elim (fun e => ⟨g, List.mem_cons_self, e⟩) fun ⟨u, m, e⟩ => ⟨u, sub m, e⟩)⟩
      · obtain ⟨a, b, c⟩ := row_links st₂ rt₂ f hf v hv
        have sub : ∀ {x}, x ∈ behind.all → x ∈ (Row.node g inside behind).all := fun m => List.mem_cons_of_mem _ (List.mem_append_right _ m)
        exact ⟨fun n hn => ⟨sub (a n hn).1, (a n hn).2⟩, fun n hn => ⟨sub (b n hn).1, (b n hn).2⟩, c.elim .inl fun ⟨u, m, e⟩ => .inr ⟨u, sub m, e⟩⟩

/-- Where every `return_` is right, `getHostSibling` only looks. -/
theorem looks_getHostSibling {r : Row} (stands : ∀ s, I s → Stands s.fibers r ∧ Returns s.fibers none r) : ∀ room f, f ∈ r.all →
    Looks I (getHostSibling room f : React W (Option Nat)) ∧ Looks I (getHostSibling.down room f : React W (Option Nat)) := by
  have sets : ∀ (n : Nat) (u : Option Nat) (s : Store W), (∀ v, s.fibers[n]? = some v → v.return_ = u) →
      (write n ({ · with return_ := u }) : React W Unit).run.run s = some (.ok (), s) := by
    intro n u s h
    have : s.fibers.modify n ({ · with return_ := u }) = s.fibers := by
      apply Array.ext_getElem?
      intro j
      rw [Array.getElem?_modify]
      split
      · next e =>
        subst e
        cases hv : s.fibers[n]? with
        | none => rfl
        | some v => show some { v with return_ := u } = some v; rw [← h v hv]
      · rfl
    show some (_, { s with fibers := s.fibers.modify n ({ · with return_ := u }) }) = _
    rw [this]
  intro room
  induction room with
  | zero => intro f _; constructor <;> (first | unfold getHostSibling | unfold getHostSibling.down) <;> exact .stops
  | succ room ih =>
    intro f hf
    have at_ : ∀ s, I s → ∃ w, s.fibers[f]? = some w ∧ (∀ n, w.sibling = some n → n ∈ r.all ∧ ∀ v, s.fibers[n]? = some v → v.return_ = w.return_) ∧
        (∀ c, w.child = some c → c ∈ r.all ∧ ∀ v, s.fibers[c]? = some v → v.return_ = some f) ∧ (w.return_ = none ∨ ∃ u ∈ r.all, w.return_ = some u) := fun s i => by
      obtain ⟨st, rt⟩ := stands s i
      obtain ⟨w, hw⟩ := st.here f hf
      exact ⟨w, hw, row_links st rt f hf w hw⟩
    constructor
    · intro s e s' i run
      obtain ⟨w, hw, sibling, -, up⟩ := at_ s i
      unfold getHostSibling at run
      rw [run_bind, run_read hw] at run
      simp only at run
      cases hs : w.sibling with
      | none =>
        rw [hs] at run
        rcases up with up | ⟨u, hu, up⟩ <;> rw [up] at run
        · cases run; rfl
        · refine (Looks.read u).bind (fun v => ?_) s e s' i run
          split
          · exact .pure _
          · exact (ih u hu).1
      | some n =>
        rw [hs] at run
        obtain ⟨hn, same⟩ := sibling n hs
        simp only at run
        rw [run_bind, sets n _ s same] at run
        exact (ih n hn).2 s e s' i run
    · intro s e s' i run
      obtain ⟨w, hw, -, child, -⟩ := at_ s i
      unfold getHostSibling.down at run
      rw [run_bind, run_read hw] at run
      simp only at run
      split at run
      · split at run
        · cases run; rfl
        · exact (ih f hf).1 s e s' i run
      · split at run
        · exact (ih f hf).1 s e s' i run
        · cases hc : w.child with
          | none => rw [hc] at run; exact (ih f hf).1 s e s' i run
          | some c =>
            rw [hc] at run
            obtain ⟨hn, same⟩ := child c hc
            simp only at run
            rw [run_bind, sets c _ s same] at run
            exact (ih c hn).2 s e s' i run

theorem looks_hostNodes : ∀ (room : Nat) (f : Option Nat), Looks I (hostNodes room f : React W (List Nat))
  | room, none => by unfold hostNodes; exact .pure _
  | 0, some _ => by unfold hostNodes; exact .stops
  | room + 1, some f => by
    unfold hostNodes
    refine .bind (.read f) fun w => ?_
    split
    · exact .bind (.bind (.lift _) fun _ => .pure _) fun _ => .bind (looks_hostNodes room w.sibling) fun _ => .pure _
    · exact .bind (looks_hostNodes room w.child) fun _ => .bind (looks_hostNodes room w.sibling) fun _ => .pure _

/-- `J` says nothing of the fibers and of what is asked of the DOM. -/
def Free (J : Store W → Prop) : Prop := ∀ (s : Store W) fibers ops names propsOfNode fiberOfNode, J s → J { s with fibers, ops, names, propsOfNode, fiberOfNode }

/-- **A fiber gets its place**, and of all fibers that are there only their flags change. -/
theorem place_keeps {J : Store W → Prop} (free : Free J) {fs : Array FiberNode} {r : Row} (stands : Stands fs r) (returns : Returns fs none r) {f : Nat} (hf : f ∈ r.all) :
    Keeps (fun s => J s ∧ Moved r.all fs s.fibers) (commitReconciliationEffects f) := by
  have flags : ∀ g m, m &&& 4294967261 = 4294967261 → Keeps (fun s => J s ∧ Moved r.all fs s.fibers) (write g fun w => { w with flags := w.flags &&& m }) := fun g m hm s e s' i h => by
    cases h
    exact ⟨free s _ s.ops s.names s.propsOfNode s.fiberOfNode i.1,
      i.2.trans (moved_modify (change := fun w => { w with flags := w.flags &&& m }) (fun w => ⟨m, hm, fun _ => rfl, .inl rfl, rfl⟩) fun _ _ => rfl)⟩
  have asks : ∀ ops, Keeps (fun s => J s ∧ Moved r.all fs s.fibers) (ask ops) := fun ops s e s' i h => by
    cases h; exact ⟨free s s.fibers _ s.names s.propsOfNode s.fiberOfNode i.1, i.2⟩
  unfold commitReconciliationEffects
  refine .bind (Looks.read f).keeps fun w => ?_
  split
  · refine .bind Looks.get.keeps fun s => .bind (looks_hostParent _ _).keeps fun parent => .bind (looks_nodeOf _).keeps fun node => ?_
    refine .bind (Looks.read _).keeps fun _ => .bind (Looks.read _).keeps fun _ => ?_
    have rest : Keeps (fun s => J s ∧ Moved r.all fs s.fibers) (do
        insertOrAppend (← getHostSibling (2 * s.nextFiber * s.nextFiber + 2) f) node f
        write f fun w => { w with flags := w.flags &&& (4294967295 - 2) } : React W Unit) := by
      refine .bind (looks_getHostSibling (fun s i => ⟨i.2.stands stands, i.2.returns returns fun _ h => h⟩) _ f hf).1.keeps fun before => .bind ?_ fun _ => flags f _ (by decide)
      unfold insertOrAppend
      refine .bind (Looks.read f).keeps fun w => ?_
      split
      · exact .bind (Looks.bind (.lift _) fun _ => .pure _).keeps fun _ => asks _
      · exact .bind Looks.get.keeps fun _ => .bind (looks_hostNodes _ _).keeps fun _ => asks _
    split
    · exact .bind (asks _) fun _ => .bind (flags parent _ (by decide)) fun _ => rest
    · exact rest
  · exact .pure _

/-! ## What goes -/

variable {J : Store W → Prop}

/-- `deletion_is` for one fiber with all that is in it -/
theorem deletion_node (P : Page W) (ancestor : Nat) {fs : Array FiberNode} (free : Free J) {d : Nat × Row} (holds : Holds fs d)
    (no : ∀ f ∈ d.1 :: d.2.all, ∀ w, fs[f]? = some w → w.tag ≠ 4 ∧ w.tag ≠ 22) (calm : ∀ f ∈ d.1 :: d.2.all, Calmly J (deletionInto P ancestor f)) (parent : Option Nat) {room : Nat}
    (enough : 2 * d.2.all.length < room) :
    Agree (fun t => J t ∧ AsWas fs t.fibers) (commitDeletion P ancestor room parent d.1) (((Row.node d.1 d.2 .nil).leaves (isNode fs) parent).forM (leave P ancestor)) ∧
      Keeps (fun t => J t ∧ AsWas fs t.fibers) (((Row.node d.1 d.2 .nil).leaves (isNode fs) parent).forM (leave P ancestor)) := by
  obtain ⟨f, inside⟩ := d
  obtain ⟨w, hw, child, st⟩ := holds
  obtain ⟨room, rfl⟩ : ∃ k, room = k + 1 := ⟨room - 1, by omega⟩
  have asks : ∀ s ops, J s → J { s with ops := s.ops ++ ops } := fun s ops j => free s s.fibers _ s.names s.propsOfNode s.fiberOfNode j
  obtain ⟨a, k₁⟩ := deletion_is P ancestor asks st (fun g h => no g (List.mem_cons_of_mem _ h)) (fun g h => calm g (List.mem_cons_of_mem _ h)) (if isNode fs f then none else parent)
  have a := a room (by omega)
  have k := (calm f List.mem_cons_self).keeps fs
  have into : Agree (fun t => J t ∧ AsWas fs t.fibers) (deletionInto P ancestor f) _ := .read hw fun _ _ _ _ _ => rfl
  have out : Agree (fun t => J t ∧ AsWas fs t.fibers) (deletionOut (W := W) parent f) _ := .read hw fun _ _ _ n node => by
    dsimp only
    split
    · next t => rw [node (by rcases t with t | t <;> rw [t] <;> decide)]
    · rfl
  have k' : Keeps (fun t => J t ∧ AsWas fs t.fibers) (deletionOut (W := W) parent f) := by
    refine .bind (Looks.read f).keeps fun w => ?_
    split
    · cases parent with
      | none => exact .pure _
      | some p => exact .bind (Looks.lift _).keeps fun n => fun t r t' i e => by cases e; exact ⟨asks _ _ i.1, i.2⟩
    · exact .pure _
  have tags := no f List.mem_cons_self w hw
  have whole : ((Row.node f inside .nil).leaves (isNode fs) parent).forM (leave P ancestor) = (do
      deletionInto P ancestor f
      (inside.leaves (isNode fs) (if isNode fs f then none else parent)).forM (leave P ancestor)
      deletionOut parent f) := by
    simp only [Row.leaves, forM_cons, forM_append, leave]
    exact bind_congr fun _ => bind_congr fun _ => bind_unit _
  rw [whole]
  refine ⟨?_, .bind k fun _ => .bind k₁ fun _ => k'⟩
  refine .trans (.read hw (g := fun w => _) fun _ _ _ n node => ?_) (.trans ?_ (.bind into.symm (into.keeps k) fun _ => .bind a (a.symm.keeps k₁) fun _ => out.symm))
  · dsimp only
    split <;> first | rfl | (rename_i t; rw [node (by rw [t]; decide)])
  rw [child, show isNode fs f = (w.tag == 5 || w.tag == 6) by simp [isNode, hw]]
  refine .of_eq ?_
  split <;> simp_all <;> split <;> simp_all

/-- What is read is what is there. -/
theorem Keeps.read {f : Nat} {g : FiberNode → React W α} (h : ∀ s w, I s → s.fibers[f]? = some w → ∀ r s', (g w).run.run s = some (r, s') → I s') :
    Keeps I (do g (← Client.read f)) := fun s r s' i e => by
  cases hw : s.fibers[f]? with
  | none =>
    have : (Client.read f : React W FiberNode).run.run s = none := by unfold Client.read; rw [run_bind, run_get]; simp only [hw]; rfl
    rw [run_bind, this] at e; cases e
  | some w => rw [run_bind, run_read hw] at e; exact h s w i hw r s' e

/-- When it's taken away, no fiber changes that is still there. -/
theorem remove_keeps (P : Page W) {f : Nat} (free : Free J) {fs : Array FiberNode} {kept : List Nat} {d : Nat × Row} (holds : Holds fs d) (nodup : (d.1 :: d.2.all).Nodup)
    (no : ∀ g ∈ d.1 :: d.2.all, ∀ w, fs[g]? = some w → w.tag ≠ 4 ∧ w.tag ≠ 22) (calm : ∀ g ∈ d.1 :: d.2.all, Calmly J (deletionInto P f g))
    (out : d.1 ∉ kept ∧ ∀ a, alternateOf fs d.1 = some a → a ∉ kept) :
    Keeps (fun s => J s ∧ Moved kept fs s.fibers) (remove P f d.1) := fun s r s' i run => by
  have length : d.2.all.length ≤ fs.size := by
    obtain ⟨w, hw, -, st⟩ := holds
    exact st.length (List.nodup_cons.1 nodup).2
  have deletes : ∀ parent, Keeps (fun s => J s ∧ Moved kept fs s.fibers) (commitDeletion P f (2 * s.nextFiber + 1) parent d.1) := fun parent t r t' i' run => by
    have no' : ∀ g ∈ d.1 :: d.2.all, ∀ w, t.fibers[g]? = some w → w.tag ≠ 4 ∧ w.tag ≠ 22 := fun g hg w hw => by
      have here : g < fs.size := by rw [← i'.2.size]; exact lt_of_some hw
      obtain ⟨w', m, hw', e, -⟩ := i'.2.same g _ (Array.getElem?_eq_getElem here)
      cases hw.symm.trans hw'
      rw [e.tag]; exact no g hg _ (Array.getElem?_eq_getElem here)
    obtain ⟨a, k⟩ := deletion_node P f free (i'.2.holds holds) no' calm parent (room := 2 * s.nextFiber + 1) (by rw [show s.nextFiber = fs.size from i.2.size]; omega)
    obtain ⟨j, as⟩ := a.symm.keeps k t r t' ⟨i'.1, .refl _⟩ run
    exact ⟨j, i'.2.trans as.moved⟩
  have hangs : ∀ g, g ∉ kept → Keeps (fun s => J s ∧ Moved kept fs s.fibers) (write g ({ · with return_ := none })) := fun g hg t r t' i' run => by
    cases run
    have step := moved_modify (kept := kept) (fs := t.fibers) (g := g) (change := ({ · with return_ := none })) (fun w => ⟨_, (and_all w.flags).2, fun _ => rfl, .inr rfl, by rw [(and_all w.flags).1]⟩)
      fun k => absurd k hg
    exact ⟨free t _ t.ops t.names t.propsOfNode t.fiberOfNode i'.1, i'.2.trans step⟩
  unfold remove at run
  rw [run_bind, run_get] at run
  refine Keeps.bind (looks_hostParent _ _).keeps (fun _ => .bind (looks_nodeOf _).keeps fun _ => .bind (deletes _) fun _ => .read fun t w i' hw r t' run => ?_) s r s' i run
  have alternate : w.alternate = alternateOf fs d.1 := (alternateOf_some hw).symm.trans (i'.2.alternates d.1)
  rw [alternate] at run
  have loop := forIn_is (W := W) (fun g => write g ({ · with return_ := none })) (d.1 :: (alternateOf fs d.1).toList)
  refine Keeps.bind (I := fun s => J s ∧ Moved kept fs s.fibers) (loop ▸ Keeps.forM fun g hg => hangs g ?_) (fun _ => .pure _) t r t' i' run
  rcases List.mem_cons.1 hg with rfl | hg
  · exact out.1
  · exact out.2 g (Option.mem_toList.1 hg)

/-! ## The whole phase -/

theorem Moved.goesIn {kept : List Nat} {fs fs' : Array FiberNode} (h : Moved kept fs fs') (mask f : Nat) : goesIn fs' mask f = goesIn fs mask f := by
  unfold Tree.goesIn
  cases hw : fs[f]? with
  | none => rw [show fs'[f]? = none by have := h.size; grind]
  | some w => obtain ⟨w', m, hw', e, -⟩ := h.same f w hw; rw [hw', e.is]; rfl

/-- The same fibers were there before, when only the fibers of the page have changed. -/
theorem Former.moved {kept : List Nat} {fs fs' : Array FiberNode} (h : Moved kept fs fs') {f x : Nat} (o : Former fs' f x) : Former fs f x := by
  have back : ∀ g w', fs'[g]? = some w' → ∃ w m, fs[g]? = some w ∧ Shifts m w w' := fun g w' hw' => by
    have here : g < fs.size := by rw [← h.size]; exact lt_of_some hw'
    obtain ⟨v, m, hv, e, -⟩ := h.same g _ (Array.getElem?_eq_getElem here)
    cases hw'.symm.trans hv
    exact ⟨_, m, Array.getElem?_eq_getElem here, e⟩
  induction o with
  | first a hv c =>
    obtain ⟨v, m, hv, e⟩ := back _ _ hv
    exact .first ((h.alternates _).symm.trans a) hv (by rw [← c, e.is])
  | next _ hw c ih =>
    obtain ⟨w, m, hw, e⟩ := back _ _ hw
    exact .next ih hw (by rw [← c, e.is])

/-- What a render has left is still so behind this phase, as far as the later ones need it. -/
theorem Finished.moved {fs fs' : Array FiberNode} {t : Work} (h : Finished fs t) (m : Moved t.row.all fs fs') : Finished fs' t := by
  have parts := (parts_same m.alternates).1
  refine ⟨m.stands h.stands, (parts_same m.alternates).2 h.paired, ?_, fun d hd => m.holds (h.gone d hd), fun f hf => ?_, fun g hg flag x o => h.old g hg ?_ x (o.moved m)⟩
  · have : t.row.parts fs' ++ partsOf fs' t.gone = t.row.parts fs ++ partsOf fs t.gone := by
      rw [partsOf_fibers, partsOf_fibers]
      unfold Row.parts
      rw [List.map_congr_left fun f _ => parts f, List.map_congr_left fun f _ => parts f]
    rw [this]; exact h.nodup
  · obtain ⟨w, hw, drops⟩ := h.drops f hf
    obtain ⟨w', m, hw', e, -⟩ := m.same f w hw
    exact ⟨w', hw', by rw [e.is]; exact drops.1, (e.flags rfl).trans drops.2⟩
  · obtain ⟨w, hw⟩ := h.stands.here g (done_all _ g hg)
    obtain ⟨w', m, hw', e, -⟩ := m.same g w hw
    simp only [hasFlag, hw', Option.map_some, Option.getD_some, e.flags (part := 16) rfl] at flag
    simpa only [hasFlag, hw, Option.map_some, Option.getD_some] using flag

/-- Behind what is in a fiber, a turn looks at nothing that has changed since. -/
theorem after_same (P : Page W) (f : Nat) {v w : FiberNode} {m : Nat} (h : Shifts m v w) (ret : w.return_ = v.return_) : mutationAfter P f w = mutationAfter P f v := by
  have f4 := h.flags (part := 4) rfl
  have f512 := h.flags (part := 512) rfl
  have node := h.node
  have e := h.is
  unfold mutationAfter
  rw [f4, f512, h.tag, ret, show w.alternate = v.alternate by rw [e], show w.memoizedProps = v.memoizedProps by rw [e], show w.type = v.type by rw [e],
    show commitMutationEffectsOnFiber.detachRef P w = commitMutationEffectsOnFiber.detachRef P v by unfold commitMutationEffectsOnFiber.detachRef; rw [e]]
  split <;> first | rfl | (rename_i t; rw [node (by rw [t]; decide)])

/-- What is wanted of what happens at single fibers: it changes nothing but what may change in every phase (`Calmly`), as all that a page can do in a commit. And nothing is hidden (#46). -/
structure MutationCalm (J : Store W → Prop) (P : Page W) (fs : Array FiberNode) (t : Work) : Prop where
  before : ∀ g ∈ t.done, ∀ w, Calmly J (mutationBefore P g w)
  after : ∀ g ∈ t.done, ∀ w, Calmly J (mutationAfter P g w)
  gone : ∀ d ∈ t.gone, ∀ g ∈ d.1 :: d.2.all, ∀ ancestor, Calmly J (deletionInto P ancestor g)
  shown : ∀ g ∈ t.done, ∀ w, fs[g]? = some w → w.tag ≠ 13 ∧ w.tag ≠ 22 ∧ w.tag ≠ 31
  shownGone : ∀ d ∈ t.gone, ∀ g ∈ d.1 :: d.2.all, ∀ w, fs[g]? = some w → w.tag ≠ 4 ∧ w.tag ≠ 22

theorem Calmly.moves {kept : List Nat} {fs : Array FiberNode} {x : React W α} (h : Calmly J x) : Keeps (fun s => J s ∧ Moved kept fs s.fibers) x := fun s r s' i e =>
  have h := h s r s' i.1 e
  ⟨h.1, i.2.trans h.2.moved⟩

section
variable {P : Page W} {fs : Array FiberNode} {t : Work}

theorem mutation_turned (free : Free J) (h : Rendered fs t) (calm : MutationCalm J P fs t) : ∀ g ∈ t.done,
    Turned (fun u => J u ∧ Moved t.row.all fs u.fibers) (fun _ _ => True) (commitMutationEffectsOnFiber P) (mutationInto P) (mutationOut P) (goesIn fs 13886) g := by
  have sub := done_all t
  have into : ∀ g ∈ t.done, Keeps (fun u => J u ∧ Moved t.row.all fs u.fibers) (mutationInto P g) := fun g hg => by
    obtain ⟨w₀, hw₀, drops⟩ := h.drops g hg
    refine .read fun u w i hw r u' run => ?_
    obtain ⟨w', m, hw', e, -⟩ := i.2.same g w₀ hw₀
    cases hw.symm.trans hw'
    rw [(by rw [e.is] : w.deletions.getD [] = w₀.deletions.getD []).trans (Drops.these drops)] at run
    refine Keeps.bind (I := fun u => J u ∧ Moved t.row.all fs u.fibers) (calm.before g hg w).moves (fun _ => .forM fun a ha => ?_) u r u' i run
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
    obtain ⟨n, o⟩ := h.apart hg hd
    have hd := (h.goneApart hg).1 d hd
    exact remove_keeps P free (h.gone d hd) n (calm.shownGone d hd) (fun x hx => calm.gone d hd x hx g) o
  have out : ∀ g ∈ t.done, Keeps (fun u => J u ∧ Moved t.row.all fs u.fibers) (mutationOut P g) := fun g hg =>
    .bind (Looks.read g).keeps fun w => .bind (place_keeps free h.stands h.returns (sub g hg)) fun _ => (calm.after g hg w).moves
  intro g hg
  refine ⟨fun u i _ e u' run => ⟨into g hg u e u' i run, fun _ _ _ => trivial⟩, fun u i e u' run => ⟨out g hg u e u' i run, fun _ _ _ => trivial⟩, fun u i _ x keeps => ?_⟩
  obtain ⟨w₀, hw₀⟩ := h.stands.here g (sub g hg)
  obtain ⟨w, m, hw, e, ret⟩ := i.2.same g w₀ hw₀
  have deep : goesIn fs 13886 g = overlaps w.subtreeFlags 13886 := by rw [goesIn_is hw₀, e.is]
  rw [mutation_body P hw (by rw [e.tag]; exact calm.shown g hg w₀ hw₀)]
  unfold around
  have first : (mutationInto P g).run.run u = (do mutationBefore P g w; (w.deletions.getD []).forM (remove P g) : React W Unit).run.run u := by
    unfold mutationInto; rw [run_bind, run_read hw]
  have assoc : ∀ y : React W Unit, (do mutationBefore P g w; (w.deletions.getD []).forM (remove P g); y : React W Unit).run.run u = (do mutationInto P g; y).run.run u := fun y => by
    rw [run_bind (mutationInto P g), first, ← run_bind, bind_assoc]
  rw [assoc, run_bind, run_bind]
  cases hi : (mutationInto P g).run.run u with
  | none => rfl
  | some p =>
    obtain ⟨a | a, u₁⟩ := p
    · rfl
    · have i₁ := into g hg u _ u₁ i hi
      have last : ∀ u₂, (J u₂ ∧ Moved t.row.all fs u₂.fibers) → (do commitReconciliationEffects g; mutationAfter P g w : React W Unit).run.run u₂ = (mutationOut P g).run.run u₂ := fun u₂ i₂ => by
        obtain ⟨w₂, m₂, hw₂, e₂, ret₂⟩ := i₂.2.same g w₀ hw₀
        unfold mutationOut
        rw [run_bind (Client.read g), run_read hw₂]
        simp only
        rw [after_same P g e (ret (sub g hg)), after_same P g e₂ (ret₂ (sub g hg))]
      simp only
      rw [deep]
      cases hd : overlaps w.subtreeFlags 13886 with
      | false => simp only [Bool.false_eq_true, ite_false]; exact last u₁ i₁
      | true =>
        simp only [ite_true]
        rw [run_bind, run_bind]
        cases hx : x.run.run u₁ with
        | none => rfl
        | some q =>
          obtain ⟨b | b, u₂⟩ := q
          · rfl
          · exact last u₂ (keeps (by rw [deep, hd]) u₁ hi _ u₂ hx)

variable {s : Store W} {f room : Nat} {inside : Row}

/-- **The mutation phase is a list of turns.** In the one before what is in a fiber, all goes that has gone from it. In the one behind it the fiber gets its place, and then a component runs its
effects of `useInsertionEffect` and cleans up those of `useLayoutEffect`. Behind the phase `J` still holds, and nothing else has become of the fibers than `Moved` says. -/
theorem mutation_is (P : Page W) (free : Free J) (j : J s) (h : Rendered s.fibers t) (top : t.row = .node f inside .nil) (calm : MutationCalm J P s.fibers t) (enough : 2 * inside.all.length < room) :
    (commitMutationEffects P room f).run.run s = ((t.row.down (goesIn s.fibers 13886)).turns.forM (Turn.act (mutationInto P) (mutationOut P))).run.run s ∧
      ∀ r s', (commitMutationEffects P room f).run.run s = some (r, s') → J s' ∧ Moved t.row.all s.fibers s'.fibers := by
  have done := down_done (mask := 13886) (by decide) h.marked
  have all := turn_from (fun u i => i.2.stands (top ▸ h.stands)) (top ▸ ((down_all _ _).nodup h.once)) (top ▸ fun g hg => mutation_turned free h calm g (done g hg)) (s := s)
    ⟨j, AsWas.moved (.refl _)⟩ (fun _ _ => trivial) enough
  rw [← top] at all
  exact ⟨all.1, fun r s' run => (all.2 r s' (all.1.symm.trans run)).now⟩

/-- **It does the same as the turns of all fibers that the render has begun**, and of no other ones. Where it doesn't come to one of them, its turns would do nothing. Each element has its node by
then. -/
theorem mutation_begun (P : Page W) (free : Free J) (j : J s) (h : Rendered s.fibers t) (top : t.row = .node f inside .nil) (calm : MutationCalm J P s.fibers t)
    (known : ∀ g ∈ t.done, ∀ w, s.fibers[g]? = some w → w.tag ∈ [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] ∧ (w.tag = 5 → w.stateNode.isSome)) (enough : 2 * inside.all.length < room) :
    (commitMutationEffects P room f).run.run s = (t.begun.turns.forM (Turn.act (mutationInto P) (mutationOut P))).run.run s := by
  have done := down_done (mask := 13886) (by decide) h.marked
  rw [(mutation_is P free j h top calm enough).1]
  refine (begun_from (I := fun u => J u ∧ Moved t.row.all s.fibers u.fibers) (Ok := fun _ _ => True) (by decide) (by decide) h.marked ((down_all _ _).nodup h.once) (fun g hg => ?_)
    (fun g hg idle u i => ?_) ⟨j, AsWas.moved (.refl _)⟩ fun _ _ => trivial).1.symm
  · have := mutation_turned free h calm g (done g hg)
    exact ⟨this.first, this.last⟩
  · obtain ⟨w₀, hw₀, drops⟩ := h.drops g hg
    obtain ⟨w, m, hw, e, -⟩ := i.2.same g w₀ hw₀
    obtain ⟨known, node⟩ := known g hg w₀ hw₀
    have idle : overlaps w₀.flags 13886 = false := by simpa [hasFlag, hw₀] using idle
    have no : ∀ part, part &&& 13886 = part → overlaps w.flags part = false := fun part is => e.less (overlaps_part is idle)
    have none_ : t.goneFrom g = [] := by simpa [overlaps_part (part := 16) (by decide) idle] using drops.2
    have deletions : w.deletions.getD [] = [] := (by rw [e.is] : w.deletions.getD [] = w₀.deletions.getD []).trans ((Drops.these drops).trans (by rw [none_]; rfl))
    have place : w.flags &&& 2 = 0 := by simpa [overlaps] using no 2 (by decide)
    rw [← e.tag] at known node
    constructor
    · unfold mutationInto
      rw [run_bind, run_read hw]
      simp only [deletions, mutationBefore, no 4 (by decide), no 512 (by decide), Bool.false_eq_true, ite_false]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at known
      rcases known with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp only [h] <;> rfl
    · unfold mutationOut commitReconciliationEffects
      rw [run_bind, run_read hw]
      simp only
      rw [run_bind, run_bind, run_read hw]
      simp only [place, ne_eq, not_true_eq_false, ite_false, run_pure]
      unfold mutationAfter
      simp only [no 4 (by decide), no 512 (by decide), Bool.false_eq_true, ite_false]
      split <;> first | rfl | skip
      next five =>
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (node five)
        rw [show w.stateNode = some n by rw [e.node (by rw [← e.tag, five]; decide)]; exact hn]
        show ((do if overlaps (← Client.read g).flags 32 then ask [.content n []] : React W Unit)).run.run u = _
        rw [run_bind, run_read hw]
        simp only [no 32 (by decide), Bool.false_eq_true, ite_false]
        rfl

end

/-! ## The later phases -/

/-- These fibers as a later phase finds them: nothing else has become of them than in the mutation phase (`Moved`). -/
def Kept (l : List Nat) (fs fs' : Array FiberNode) : Prop := ∀ f ∈ l, ∀ w, fs[f]? = some w → ∃ w' mask, fs'[f]? = some w' ∧ Shifts mask w w' ∧ w'.return_ = w.return_

theorem Moved.kept {l : List Nat} {fs fs' : Array FiberNode} (h : Moved l fs fs') : Kept l fs fs' := fun f hf w hw => by
  obtain ⟨w', m, hw', e, k⟩ := h.same f w hw
  exact ⟨w', m, hw', e, k hf⟩
theorem Kept.trans {l : List Nat} {fs fs' fs'' : Array FiberNode} (h : Kept l fs fs') (h' : Kept l fs' fs'') : Kept l fs fs'' := fun f hf w hw => by
  obtain ⟨w', m, hw', e, k⟩ := h f hf w hw
  obtain ⟨w'', m', hw'', e', k'⟩ := h' f hf w' hw'
  exact ⟨w'', _, hw'', e.trans e', k'.trans k⟩

theorem down_same {deep deep' : Nat → Bool} : ∀ {r : Row}, (∀ f ∈ r.all, deep f = deep' f) → r.down deep = r.down deep'
  | .nil, _ => rfl
  | .node f inside behind, h => by
    rw [Row.down, Row.down, h f List.mem_cons_self, down_same fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_left _ hg)),
      down_same fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_right _ hg))]

section
variable {fs : Array FiberNode} {t : Work} {s : Store W} {f room : Nat} {inside : Row}

/-- The way of a phase through the fibers is the one that the render has written down, and behind the mutation phase that's still so. -/
theorem Kept.way (kept : Kept t.row.all fs s.fibers) (h : Rendered fs t) (mask : Nat) :
    Stands s.fibers t.row ∧ t.row.down (goesIn s.fibers mask) = t.row.down (goesIn fs mask) ∧ ∀ tag, ∀ g ∈ t.row.all, hasTag s.fibers tag g = hasTag fs tag g := by
  refine ⟨h.stands.keep fun g hg w hw => ?_, down_same fun g hg => ?_, fun tag g hg => ?_⟩
  · obtain ⟨w', m, hw', e, -⟩ := kept g hg w hw
    exact ⟨w', hw', by rw [e.is], by rw [e.is]⟩
  · obtain ⟨w, hw⟩ := h.stands.here g hg
    obtain ⟨w', m, hw', e, -⟩ := kept g hg w hw
    rw [goesIn_is hw, goesIn_is hw', e.is]
  · obtain ⟨w, hw⟩ := h.stands.here g hg
    obtain ⟨w', m, hw', e, -⟩ := kept g hg w hw
    simp [hasTag, hw, hw', e.tag]

theorem Kept.idle (kept : Kept t.row.all fs s.fibers) (h : Rendered fs t) {mask g : Nat} (hg : g ∈ t.done) (idle : hasFlag fs mask g = false) :
    ∃ w, s.fibers[g]? = some w ∧ overlaps w.flags mask = false := by
  obtain ⟨w, hw⟩ := h.stands.here g (done_all _ g hg)
  obtain ⟨w', m, hw', e, -⟩ := kept g (done_all _ g hg) w hw
  exact ⟨w', hw', e.less (by simpa [hasFlag, hw] using idle)⟩

/-- **The layout phase does the same as the turns of all fibers that the render has begun**, children before their parents, and only a fragment (7) before those in it. `fs` are the fibers as the
render has left them. -/
theorem layout_behind (P : Page W) (j : J s) (h : Rendered fs t) (kept : Kept t.row.all fs s.fibers) (top : t.row = .node f inside .nil)
    (shown : ∀ g ∈ t.row.all, ∀ w, fs[g]? = some w → w.tag ≠ 22) (calm : ∀ g ∈ t.row.all, Calmly J (commitLayoutEffectOnFiber P g (return))) (enough : 2 * inside.all.length < room) :
    (commitLayoutEffects P room f).run.run s = ((t.begun.order (hasTag fs 7)).forM fun g => commitLayoutEffectOnFiber P g (return)).run.run s := by
  obtain ⟨stands, way, tags⟩ := kept.way h 8772
  have all : t.row.all = f :: inside.all := by rw [top]; simp [Row.all]
  have shown' : ∀ g ∈ t.row.all, ∀ w, s.fibers[g]? = some w → w.tag ≠ 22 := fun g hg w hw => by
    obtain ⟨v, hv⟩ := h.stands.here g hg
    obtain ⟨w', m, hw', e, -⟩ := kept g hg v hv
    cases hw.symm.trans hw'
    rw [e.tag]; exact shown g hg v hv
  rw [layout_is P j (top ▸ stands) (all ▸ shown') (all ▸ calm) enough, ← top, way, order_congr (first' := hasTag fs 7) fun g hg => tags 7 g ((down_all _ _).subset hg)]
  refine down_begun (I := fun u => J u ∧ AsWas s.fibers u.fibers) (by decide) (by decide) _ h.marked (fun g hg => (calm g (done_all _ g hg)).keeps _) (fun g hg idle => ?_) s ⟨j, .refl _⟩
  obtain ⟨w, hw, idle⟩ := kept.idle h hg idle
  have no := shown' g (done_all _ g hg) w hw
  have h₁ := overlaps_part (part := 4) (by decide) idle
  have h₂ := overlaps_part (part := 64) (by decide) idle
  have h₃ := overlaps_part (part := 512) (by decide) idle
  refine .trans (.read hw (g := fun w => _) fun _ _ _ _ _ => rfl) (.of_eq ?_)
  split <;> simp_all <;> split <;> simp_all

/-- **The effects of `useEffect`** run for each component that the render has begun, and children come before their parents. -/
theorem passiveMount_behind (P : Page W) (lanes : Lanes) (j : J s) (h : Rendered fs t) (kept : Kept t.row.all fs s.fibers) (top : t.row = .node f inside .nil)
    (shown : ∀ g ∈ t.row.all, ∀ w, fs[g]? = some w → w.tag ≠ 22) (calm : ∀ g ∈ t.row.all, Calmly J (commitPassiveMountOnFiber P lanes g (return))) (enough : 2 * inside.all.length < room) :
    (commitPassiveMountEffects P lanes room f).run.run s = (t.begun.outward.forM fun g => commitPassiveMountOnFiber P lanes g (return)).run.run s := by
  obtain ⟨stands, way, -⟩ := kept.way h (passiveMask lanes)
  have all : t.row.all = f :: inside.all := by rw [top]; simp [Row.all]
  have shown' : ∀ g ∈ t.row.all, ∀ w, s.fibers[g]? = some w → w.tag ≠ 22 := fun g hg w hw => by
    obtain ⟨v, hv⟩ := h.stands.here g hg
    obtain ⟨w', m, hw', e, -⟩ := kept g hg v hv
    cases hw.symm.trans hw'
    rw [e.tag]; exact shown g hg v hv
  rw [passiveMount_is P lanes j (top ▸ stands) (all ▸ shown') (all ▸ calm) enough, ← top, way]
  have masks : passiveMask lanes &&& allFlags = passiveMask lanes ∧ passiveMask lanes &&& staticFlags = 0 ∧ 2048 &&& passiveMask lanes = 2048 := by unfold passiveMask; split <;> decide
  refine down_begun (I := fun u => J u ∧ AsWas s.fibers u.fibers) masks.1 masks.2.1 _ h.marked (fun g hg => (calm g (done_all _ g hg)).keeps _) (fun g hg idle => ?_) s ⟨j, .refl _⟩
  obtain ⟨w, hw, idle⟩ := kept.idle h hg idle
  have no := shown' g (done_all _ g hg) w hw
  have h₁ := overlaps_part masks.2.2 idle
  refine .trans (.read hw (g := fun w => _) fun _ _ _ _ _ => rfl) (.of_eq ?_)
  split <;> simp_all <;> split <;> simp_all

end

end

/-! ## An example -/

/-- A root with a component (1), in which the element 2 is new and has to get its place, and from which the element 3 has gone, with another element (4) in it. -/
private def changing : Store Unit where
  page := ()
  fibers := #[{ tag := 3, child := some 1, subtreeFlags := 18 }, { return_ := some 0, child := some 2, flags := 16, deletions := some [3], subtreeFlags := 2 },
    { tag := 5, return_ := some 1, flags := 2, stateNode := some 12 }, { tag := 5, return_ := some 1, child := some 4, stateNode := some 13 }, { tag := 5, return_ := some 3, stateNode := some 14 }]

-- What has gone from a fiber leaves the page before what is in the fiber gets its place. Only the topmost node of it is taken away.
#guard match (commitMutationEffects { call := fun _ _ => stops } 9 0).run.run changing with
  | some (.ok (), s) => s.ops.map (fun op => match op with | .remove parent n => (parent, n) | .append parent n => (n, parent) | _ => (9, 9)) = [(0, 13), (12, 0)]
  | _ => false

end ReactDom.Client.Tree
