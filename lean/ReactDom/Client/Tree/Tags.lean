import ReactDom.Client.Tree.Bailout

/-!
# How a component, the root, an element, a text and a fragment begin

`beginWork`, line 7768, has two halves. First React finds out what is in the fiber now (`look`), and it does that by the tag. A fiber with the very properties of before, in which nobody has asked for
anything, isn't looked into at all (`look_skips`). Otherwise `text_looks`, `fragment_looks`, `element_looks`, `root_looks` and `component_looks` say what comes out. Then it goes on with the fibers
that are in it (`enter`), and that is the same for every tag:

- **`begins_children`**: the new children are compared with the fibers of before. `fatesOf` says what becomes of each of them.
- **`begins_copies`**: the fiber itself has nothing to do, and something below it has. So the fibers in it get copies.
- **`begins_skipped`**: nothing below it has anything to do, either.
- **`begins_empty`**: nothing is in it, as in a text.

Each of these says what `beginFiber` gives, that it's what a render needs (`Begun`), and what is in the fiber then (`Filled`). Another kind of component needs a theorem about its `look`, and has the
rest. `Pages.lean` says the same the other way round, for every page: whatever comes out is `Begun`.
-/

namespace ReactDom.Client.Tree

variable {R : FiberNode → FiberNode → Prop} {W : Type}

/-! ## The two halves of `beginWork` -/

/-- The first half of `beginWork`, line 7768: what is in the fiber `f` now, or that it's skipped. `current` is its other fiber. -/
def look (P : Page W) (current : Option Nat) (f : Nat) : React W Next := do
  let w ← read f
  let (received, skips) ← match current with
    | none => pure (false, false)
    | some c => do
      let old ← read c
      if !isEqual old.memoizedProps w.pendingProps then pure (true, false)
      else if !(← checkScheduledUpdateOrContext c) && !overlaps w.flags 128 then pure (false, true)
      else pure (overlaps old.flags 131072, false)
  modify ({ · with didReceiveUpdate := received })
  match skips, current with
  | true, some c => skip c f
  | _, _ => do write f ({ · with lanes := 0 }); updateFiber P current f

/-- The second half: what becomes of the fibers in it. What comes back is the first one. -/
def enter (P : Page W) (current : Option Nat) (f : Nat) : Next → React W (Option Nat)
  | .children v => do reconcileChildren P current f v; return (← read f).child
  | .anew v => do
    if let some c := current then deleteRemainingChildren true f (← get).nextFiber (← read c).child
    let child ← reconcileChildFibers P true f none v
    write f ({ · with child })
    return child
  | .bailout => bailoutOnAlreadyFinishedWork current f
  | .fiber next => return next

theorem beginWork_is (P : Page W) (current : Option Nat) (f : Nat) : beginWork P current f = (do enter P current f (← look P current f)) := by
  unfold beginWork look
  have rest : ∀ {α : Type} {x y : React W α} {g h : α → React W (Option Nat)}, x = y → (∀ a, g a = h a) → x >>= g = y >>= h := fun e e' => by rw [e, funext e']
  cases current with
  | none =>
    simp only [bind_assoc, pure_bind]
    exact rest rfl fun w => rest rfl fun _ => rest rfl fun _ => rest rfl fun next => by cases next <;> rfl
  | some c =>
    simp only [bind_assoc]
    refine rest rfl fun w => rest rfl fun old => ?_
    split
    · simp only [bind_assoc, pure_bind]
      exact rest rfl fun _ => rest rfl fun _ => rest rfl fun next => by cases next <;> rfl
    · simp only [bind_assoc, pure_bind]
      refine rest rfl fun waits => ?_
      split <;> simp only [bind_assoc] <;> refine rest rfl fun _ => ?_
      · exact rest rfl fun next => by cases next <;> rfl
      · exact rest rfl fun _ => rest rfl fun next => by cases next <;> rfl

/-! ## Whether React looks into a fiber -/

/-- React looks into the fiber `w`, line 7773: it's a new one, or it has other properties than before (`received`), or something was asked for in it. -/
inductive Enters (s : Store W) (w : FiberNode) : (received : Bool) → Prop where
  | new : w.alternate = none → Enters s w false
  | changed {c : Nat} {v : FiberNode} : w.alternate = some c → s.fibers[c]? = some v → isEqual v.memoizedProps w.pendingProps = false → Enters s w true
  | asked {c : Nat} {v : FiberNode} {waits : Bool} : w.alternate = some c → s.fibers[c]? = some v → isEqual v.memoizedProps w.pendingProps = true →
      Gives (checkScheduledUpdateOrContext c) s waits s → (waits = true ∨ overlaps w.flags 128 = true) → Enters s w (overlaps v.flags 131072)

/-- And this is so then, before it goes on by its tag. -/
def entered (s : Store W) (f : Nat) (received : Bool) : Store W := { s with didReceiveUpdate := received, fibers := s.fibers.modify f ({ · with lanes := 0 }) }

theorem look_enters (P : Page W) {s : Store W} {f : Nat} {w : FiberNode} {received : Bool} (hw : s.fibers[f]? = some w) (h : Enters s w received) :
    (look P w.alternate f).run.run s = (updateFiber P w.alternate f).run.run (entered s f received) := by
  have last : ∀ current : Option Nat, (do write f ({ · with lanes := 0 }); updateFiber P current f : React W Next).run.run { s with didReceiveUpdate := received } =
      (updateFiber P current f).run.run (entered s f received) := fun _ => by rw [run_bind, write_puts]; rfl
  unfold look
  rw [run_bind, run_read hw]
  cases h with
  | new no => rw [no]; simp only [pure_bind]; rw [run_bind, run_modify]; exact last none
  | changed other hv props => rw [other]; simp only; rw [run_bind, run_read hv]; simp only [props, Bool.not_false, ite_true, pure_bind]; rw [run_bind, run_modify]; exact last _
  | asked other hv props asks has =>
    rw [other]; simp only; rw [run_bind, run_read hv]; simp only [props, Bool.not_true, Bool.false_eq_true, ite_false]; rw [run_bind, asks]
    have : (!‹Bool› && !overlaps w.flags 128) = false := by rcases has with h | h <;> simp [h]
    simp only [this, Bool.false_eq_true, ite_false, pure_bind]; rw [run_bind, run_modify]; exact last _

/-- **React doesn't look into a fiber** that has the very properties of before when nothing was asked for in it. -/
theorem look_skips (P : Page W) {s : Store W} {c f : Nat} {w v : FiberNode} (hw : s.fibers[f]? = some w) (other : w.alternate = some c) (hv : s.fibers[c]? = some v)
    (props : isEqual v.memoizedProps w.pendingProps = true) (asks : Gives (checkScheduledUpdateOrContext c) s false s) (no : overlaps w.flags 128 = false) (tag : w.tag ∉ [10, 13, 22, 31]) :
    Gives (look P w.alternate f) s .bailout { s with didReceiveUpdate := false } := by
  unfold Gives look
  rw [run_bind, run_read hw, other]
  simp only
  rw [run_bind, run_read hv]
  simp only [props, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [run_bind, asks]
  simp only [no, Bool.not_false, Bool.and_self, ite_true, pure_bind]
  rw [run_bind, run_modify]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at tag
  simp only [skip, run_bind, run_read (s := { s with didReceiveUpdate := false }) hw]
  split <;> first | rfl | (next e => simp [e] at tag)

/-- Whether something was asked for in a fiber that has read no context -/
theorem asks_lanes {s : Store W} {c : Nat} {v : FiberNode} (hv : s.fibers[c]? = some v) (alone : v.dependencies = []) :
    Gives (checkScheduledUpdateOrContext c) s (overlaps v.lanes s.entangledRenderLanes) s := by
  unfold checkScheduledUpdateOrContext
  rw [gives_then (gives_read hv), gives_then (gives_get s)]
  cases overlaps v.lanes s.entangledRenderLanes with
  | true => exact gives_pure _ _
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    unfold checkIfContextChanged
    rw [gives_then (gives_read hv)]
    simp only [alone, List.isEmpty_nil, ite_true]; exact gives_pure _ _

theorem entered_still (l : Leaves R) (s : Store W) (f : Nat) (received : Bool) : Still R f s.fibers (entered s f received).fibers :=
  .write (change := fun w => { w with lanes := 0 }) l (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩) _

/-! ## What is in it, by its tag -/

section
variable (P : Page W) {s s₁ : Store W} {f : Nat} {w : FiberNode} {received : Bool}

theorem entered_at (hw : s.fibers[f]? = some w) (received : Bool) : (entered s f received).fibers[f]? = some { w with lanes := 0 } := modify_self hw ({ · with lanes := 0 })

/-- **A text** (6): nothing is in it. -/
theorem text_looks (hw : s.fibers[f]? = some w) (tag : w.tag = 6) (h : Enters s w received) : Gives (look P w.alternate f) s (.fiber none) (entered s f received) := by
  unfold Gives
  rw [look_enters P hw h, updateFiber, run_bind, run_read (entered_at hw received)]
  simp only [tag]; rfl

/-- **A fragment** (7): the content that it was made with -/
theorem fragment_looks (hw : s.fibers[f]? = some w) (tag : w.tag = 7) (h : Enters s w received) (ref : Gives (markRef w.alternate f) (entered s f received) () s₁) :
    Gives (look P w.alternate f) s (.children w.pendingProps) s₁ := by
  unfold Gives
  rw [look_enters P hw h, updateFiber, run_bind, run_read (entered_at hw received)]
  simp only [tag]; rw [run_bind, ref]; rfl

/-- **A component** (0): what it returns, or that it's skipped after all. -/
theorem component_looks (hw : s.fibers[f]? = some w) (tag : w.tag = 0) (h : Enters s w received) {next : Next}
    (runs : Gives (updateFunctionComponent P w.alternate f w.type w.pendingProps) (entered s f received) next s₁) : Gives (look P w.alternate f) s next s₁ := by
  unfold Gives
  rw [look_enters P hw h, updateFiber, run_bind, run_read (entered_at hw received)]
  simp only [tag]; exact runs

/-- Whether a text or a Number was all that an element had -/
def wasText (s : Store W) (w : FiberNode) : Bool := match w.alternate.bind (s.fibers[·]?) with
  | some v => shouldSetTextContent v.memoizedProps
  | none => false

/-- **An element** (5): its children. A text or a Number that is all that it has is no fiber. When it was that before, and is no more, the commit takes it away (32 in the flags). -/
theorem element_looks (p : Paired s.fibers) (hw : s.fibers[f]? = some w) (tag : w.tag = 5) (h : Enters s w received)
    (ref : Gives (markRef w.alternate f) (if wasText s w && !shouldSetTextContent w.pendingProps then (entered s f received).put ((entered s f received).fibers.modify f fun w =>
      { w with flags := w.flags ||| 32 }) else entered s f received) () s₁) :
    Gives (look P w.alternate f) s (.children (if shouldSetTextContent w.pendingProps then .null else w.pendingProps.get children)) s₁ := by
  have last : ∀ b, b = wasText s w → (do
      if b && !shouldSetTextContent w.pendingProps then addFlags f 32
      markRef w.alternate f
      return .children (if shouldSetTextContent w.pendingProps then .null else w.pendingProps.get children) : React W Next).run.run (entered s f received) =
        some (.ok (.children (if shouldSetTextContent w.pendingProps then .null else w.pendingProps.get children)), s₁) := fun b e => by
    subst e
    split at ref
    · next e => rw [ite_eq_left e, run_bind, addFlags, write_puts]; simp only; rw [run_bind, ref]; rfl
    · next e => rw [ite_eq_right e]; simp only; rw [run_bind, ref]; rfl
  unfold Gives
  rw [look_enters P hw h, updateFiber, run_bind, run_read (entered_at hw received)]
  simp only [tag]
  unfold updateHostComponent
  rw [run_bind, run_read (entered_at hw received)]
  simp only
  cases ha : w.alternate with
  | none => rw [ha] at last; exact last false (by unfold wasText; rw [ha]; rfl)
  | some c =>
    obtain ⟨ne, back⟩ := p f c ((alternateOf_some hw).trans ha)
    obtain ⟨v, hv⟩ : ∃ v, s.fibers[c]? = some v := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt back)⟩
    have here : (entered s f received).fibers[c]? = some v := by unfold entered; rw [modify_others ne, hv]
    rw [ha] at last
    simp only
    rw [run_bind, run_read here]
    exact last _ (by unfold wasText; rw [ha, Option.bind_some, hv])

/-- **The root** (3): what `root.render` was called with last. When that's what was there before, the root is skipped after all. Another lane that waits (#46) isn't described. -/
theorem root_looks (l : Leaves R) (p : Paired s.fibers) (hw : s.fibers[f]? = some w) (tag : w.tag = 3) (h : Enters s w received) {c : Nat} {v : FiberNode} {q : Queue} (other : w.alternate = some c)
    (hv : s.fibers[c]? = some v) (hq : s.queues[0]? = some q) (now : ((w.baseUpdates ++ q.pending).all fun u => isWithin u.lane s.entangledRenderLanes) = true) {next : Val}
    (last : next = ((w.baseUpdates ++ q.pending).getLast?.map (·.action)).getD w.state) :
    ∃ s₁, Gives (look P w.alternate f) s (if isEqual next w.state then .bailout else .children next) s₁ ∧ Still R f s.fibers s₁.fibers ∧
      s₁ = { entered s f received with queues := s.queues.modify 0 ({ · with pending := [] }), fibers := s₁.fibers } ∧
      s₁.fibers[f]? = some { w with lanes := 0, state := next, baseUpdates := [] } ∧ s₁.fibers[c]? = some { v with baseUpdates := v.baseUpdates ++ q.pending } ∧
      ∀ n, n ≠ f → n ≠ c → s₁.fibers[n]? = s.fibers[n]? := by
  obtain ⟨ne, back⟩ := p f c ((alternateOf_some hw).trans other)
  have part := p.other ((alternateOf_some hw).trans other)
  -- the three writes
  obtain ⟨add, hadd⟩ : ∃ add : FiberNode → FiberNode, add = fun w => { w with baseUpdates := w.baseUpdates ++ q.pending } := ⟨_, rfl⟩
  obtain ⟨set, hset⟩ : ∃ set : FiberNode → FiberNode, set = fun w => { w with state := next, baseUpdates := [] } := ⟨_, rfl⟩
  obtain ⟨fs₁, e₁⟩ : ∃ fs₁, fs₁ = (((entered s f received).fibers.modify c add).modify f add).modify f set := ⟨_, rfl⟩
  have at_f : (((entered s f received).fibers.modify c add).modify f add)[f]? = some { w with lanes := 0, baseUpdates := w.baseUpdates ++ q.pending } := by
    rw [modify_self (by rw [modify_others (Ne.symm ne)]; exact entered_at hw received), hadd]
  refine ⟨{ entered s f received with queues := s.queues.modify 0 ({ · with pending := [] }), fibers := fs₁ }, ?_, ?_, rfl, ?_, ?_, fun n nf nc => ?_⟩
  · unfold Gives
    rw [look_enters P hw h, updateFiber, run_bind, run_read (entered_at hw received)]
    simp only [tag, other]
    unfold updateHostRoot
    simp only
    rw [run_bind, run_read (entered_at hw received)]
    simp only
    have process : Gives (processUpdateQueue c f) (entered s f received) () { entered s f received with queues := s.queues.modify 0 ({ · with pending := [] }), fibers := fs₁ } := by
      unfold processUpdateQueue
      have readQ : Gives (readQueue 0) (entered s f received) q (entered s f received) := (gives_then (gives_get _)).2 (gives_lift hq _)
      rw [gives_then readQ]
      simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
      rw [gives_then (show Gives (writeQueue 0 _) _ () _ from rfl), gives_then (gives_write c _ _), gives_then (gives_write f _ _), ← hadd, gives_then (gives_read (by exact at_f)), gives_then
          (gives_get _)]
      dsimp only
      rw [show ((w.baseUpdates ++ q.pending).all fun u => isWithin u.lane (entered s f received).entangledRenderLanes) = true from now]
      simp only [ite_true]
      rw [e₁, hset, last]
      have same : ∀ {fs : Array FiberNode} {u : FiberNode} {g h : FiberNode → FiberNode}, fs[f]? = some u → g u = h u → fs.modify f g = fs.modify f h := fun {fs u g h} hu e => by
        refine Array.ext_getElem? fun n => ?_
        rw [Array.getElem?_modify, Array.getElem?_modify]
        split
        · next e' => subst e'; rw [hu]; exact congrArg some e
        · rfl
      show some _ = some _
      congr 2
      exact congrArg (fun fs => ({ entered s f received with queues := s.queues.modify 0 ({ · with pending := [] }), fibers := fs } : Store W)) (same at_f rfl)
    rw [run_bind, process]
    simp only
    have at_f₁ : fs₁[f]? = some { w with lanes := 0, state := next, baseUpdates := [] } := by rw [e₁, modify_self at_f, hset]
    rw [run_bind, run_read (by exact at_f₁)]
    rfl
  · show Still R f s.fibers fs₁
    have calm : ∀ w, (add w).links = w.links ∧ Grows w (add w) ∧ (add w).shown = w.shown := fun w => by rw [hadd]; exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
    have adds : ∀ {g : Nat} {fs : Array FiberNode}, Still R f s.fibers fs → partOf s.fibers g = partOf s.fibers f → Still R f s.fibers (fs.modify g add) := fun h part =>
      h.change l part (fun w => (calm w).1) (fun w => (calm w).2.1) (.inr fun w => (calm w).2.2)
    rw [e₁]
    exact (adds (adds (entered_still l s f received) part) rfl).change l rfl (fun w => by rw [hset]; rfl) (fun w => by rw [hset]; exact ⟨rfl, rfl, rfl⟩)
      (.inl ⟨rfl, fun w _ => by rw [hset]; exact ⟨⟨rfl, rfl, rfl, rfl, .inl rfl⟩, fun _ _ => rfl⟩⟩)
  · rw [e₁]; show (Array.modify _ _ _)[f]? = _; rw [modify_self at_f, hset]
  · show fs₁[c]? = _
    rw [e₁, modify_others ne, modify_others ne, modify_self (by unfold entered; rw [modify_others ne]; exact hv), hadd]
  · show fs₁[n]? = _
    rw [e₁, modify_others nf, modify_others nf, modify_others nc]
    unfold entered; rw [modify_others nf]

end

/-! ## What becomes of the fibers in it -/

/-- At the end of its beginning a fiber has its properties. -/
def ended (f : Nat) (fs : Array FiberNode) : Array FiberNode := fs.modify f fun w => { w with memoizedProps := w.pendingProps }

theorem ended_still (l : Leaves R) (f : Nat) (fs : Array FiberNode) : Still R f fs (ended f fs) :=
  .write (change := fun w => { w with memoizedProps := w.pendingProps }) l (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩) fs

theorem ended_parts (f : Nat) (fs : Array FiberNode) : ∀ n, partOf (ended f fs) n = partOf fs n := (modify_parts (h := fun w => { w with memoizedProps := w.pendingProps }) (fun _ => rfl) fs).1

/-- These fibers are in `f` now. `w` is what `f` was when React knew its children, `fates` says what has become of each of them, and `gone` which fibers have to go. -/
structure Filled (fs : Array FiberNode) (f : Nat) (w : FiberNode) (lanes : Lanes) (fates : List Fate) (gone : List Nat) (child : Option Nat) (fs' : Array FiberNode) : Prop where
  here : fs'[f]? = some { w.lose gone with child, memoizedProps := w.pendingProps }
  row : ∃ gs, MadeRow fs fs' f lanes child gs fates
  /-- Only the fibers of those parts have changed that stay. So what is in them, and what has gone, is as it was. -/
  others : ∀ n, n < fs.size → n ≠ f → (∀ fate ∈ fates, ∀ c v, fate.old = some (c, v) → partOf fs n ≠ partOf fs c) → fs'[n]? = fs[n]?

/-- What is in a fiber doesn't depend on what else happens to the fiber itself. -/
theorem MadeRow.around {fs fs₀ fs₁ fs' : Array FiberNode} {f : Nat} {lanes : Lanes} {olds : List Old} (b : Before fs f none olds) (same₀ : ∀ n, n ≠ f → fs₀[n]? = fs[n]?) (size : fs₀.size = fs.size)
    (parts₀ : ∀ n, partOf fs₀ n = partOf fs n) (same : ∀ n, n ≠ f → fs'[n]? = fs₁[n]?) (parts : ∀ n, partOf fs' n = partOf fs₁ n) : ∀ {first : Option Nat} {gs : List Nat} {fates : List Fate},
      (∀ fate ∈ fates, ∀ o, fate.old = some o → o ∈ olds) → MadeRow fs₀ fs₁ f lanes first gs fates → MadeRow fs fs' f lanes first gs fates
  | _, [], [], _, h => h
  | _, g :: gs, fate :: fates, uses, ⟨e, part, next, at_, row⟩ => by
    obtain ⟨_, hf⟩ := b.up
    have lt := lt_of_some hf
    refine ⟨e, ?_, next, ?_, row.around b same₀ size parts₀ same parts fun fate h => uses fate (List.mem_cons_of_mem _ h)⟩
    · rw [parts, part]; unfold Fate.part; split
      · exact parts₀ _
      · rfl
    · unfold Fate.At at at_ ⊢
      cases ho : fate.old with
      | none =>
        simp only [ho] at at_ ⊢
        exact ⟨size ▸ at_.1, by rw [same g (by have := at_.1; omega)]; exact at_.2⟩
      | some o =>
        obtain ⟨c, v⟩ := o
        have far := (b.apart.2.1 _ (uses fate List.mem_cons_self _ ho)).1
        have nc : c ≠ f := fun e => far (by rw [e])
        simp only [ho] at at_ ⊢
        obtain ⟨hv, hc, own, which, hg⟩ := at_
        rw [same₀ c nc] at hv
        have ng : g ≠ f := by
          rcases which with ⟨a, -⟩ | ⟨-, le, -⟩
          · exact fun e => far (by rw [← e, b.paired.other ((alternateOf_some hv).trans a)])
          · omega
        exact ⟨hv, by rw [same c nc]; exact hc, own, which.imp (fun h => ⟨h.1, by rw [← same₀ g ng]; exact h.2⟩) fun h => ⟨h.1, size ▸ h.2.1, h.2.2⟩, by rw [same g ng]; exact hg⟩
  | _, [], _ :: _, _, h => h.elim
  | _, _ :: _, [], _, h => h.elim

section
variable (P : Page W) {s s₁ : Store W} {f : Nat} {w w₁ : FiberNode} {was : Row}

theorem beginFiber_is (hw : s.fibers[f]? = some w) : (beginFiber P f).run.run s = (do
    let next ← look P w.alternate f
    let child ← enter P w.alternate f next
    write f fun w => { w with memoizedProps := w.pendingProps }
    return child : React W (Option Nat)).run.run { s with workInProgress := some f } := by
  unfold beginFiber
  rw [run_bind, run_modify]
  simp only
  rw [run_bind, run_read (by exact hw)]
  simp only [beginWork_is, bind_assoc]

theorem begins_by (hw : s.fibers[f]? = some w) {next : Next} (looks : Gives (look P w.alternate f) { s with workInProgress := some f } next s₁) {child : Option Nat} {fs' : Array FiberNode}
    (enters : Gives (enter P w.alternate f next) s₁ child (s₁.put fs')) : Gives (beginFiber P f) s child (s₁.put (ended f fs')) := by
  unfold Gives
  rw [beginFiber_is P hw]
  exact (gives_then looks).2 ((gives_then enters).2 ((gives_then (gives_write _ _ _)).2 (gives_pure _ _)))

/-- React compares the children `v` with the fibers of before, `olds`. -/
theorem begins_children (l : Leaves R) (p : Paired s.fibers) (hw : s.fibers[f]? = some w) (ready : Ready s.fibers f was) (nodup : (partOf s.fibers f :: was.parts s.fibers).Nodup) {v : Val}
    (looks : Gives (look P w.alternate f) { s with workInProgress := some f } (.children v) s₁) (still : Still R f s.fibers s₁.fibers) (hw₁ : s₁.fibers[f]? = some w₁) {olds : List Old}
    (line : Line was.first olds) (tops : olds.map (·.1) = was.tops) (b : Before s₁.fibers f none olds) {made : List Fate × List Nat}
    (says : fatesOf w.alternate.isSome olds (contentIn v) = some made) :
    ∃ child fs', Gives (beginFiber P f) s child (s₁.put fs') ∧ Begun R s.fibers f was child fs' ∧ Filled s₁.fibers f w₁ s₁.entangledRenderLanes made.1 made.2 child fs' := by
  obtain ⟨w', hw', -, -, -, alt, -⟩ := still.link hw
  rw [hw₁] at hw'; cases hw'
  have nodup₁ : (partOf s₁.fibers f :: was.parts s₁.fibers).Nodup := by rw [still.parts.1, still.row]; exact nodup
  obtain ⟨first, fs₂, gs, run, mk, bg⟩ := reconcile_begun l.refl P (still.parts.2 p) hw₁ (still.ready ready) nodup₁ line tops b (v := v) (made := made) (by rw [alt]; exact says)
  have at_ : (fs₂.modify f ({ · with child := first }))[f]? = some { w₁.lose made.2 with child := first } := modify_self (mk.up w₁ hw₁) _
  refine ⟨first, ended f (fs₂.modify f ({ · with child := first })), begins_by P hw looks ?_,
    still.begun l p ready.here.2 (bg.still l (lt_of_some hw₁) (ended_still l f _)), ?_, ⟨gs, ?_⟩, fun n lt ne far => ?_⟩
  · unfold enter
    rw [← alt]
    exact (gives_then run).2 ((gives_then (gives_read at_)).2 (gives_pure _ _))
  · rw [ended, modify_self at_]; simp only; rw [show (w₁.lose made.2).pendingProps = w₁.pendingProps by rw [lose_is]]
  · refine mk.row.around b (fun _ _ => rfl) rfl (fun _ => rfl) (fun n ne => ?_) (fun n => ?_) (fatesOf_uses says)
    · rw [ended, modify_others ne, modify_others ne]
    · exact (ended_parts f _ n).trans ((modify_parts (h := ({ · with child := first })) (fun _ => rfl) fs₂).1 n)
  · rw [ended, modify_others ne, modify_others ne]; exact mk.others n lt ne (fun e => nomatch e) far

/-- The fiber itself has nothing to do, and something in it has: the fibers in it get copies. -/
theorem begins_copies (l : Leaves R) (p : Paired s.fibers) (hw : s.fibers[f]? = some w) (ready : Ready s.fibers f was) (nodup : (partOf s.fibers f :: was.parts s.fibers).Nodup)
    (looks : Gives (look P w.alternate f) { s with workInProgress := some f } .bailout s₁) (still : Still R f s.fibers s₁.fibers) (hw₁ : s₁.fibers[f]? = some w₁) {c : Nat} {v₁ : FiberNode}
    (other : w.alternate = some c) (hv₁ : s₁.fibers[c]? = some v₁) (busy : overlaps w₁.childLanes s₁.entangledRenderLanes = true) {olds : List Old} (line : Line was.first olds)
    (tops : olds.map (·.1) = was.tops) (b : Before s₁.fibers f none olds) :
    ∃ child fs', Gives (beginFiber P f) s child (s₁.put fs') ∧ Begun R s.fibers f was child fs' ∧
      Filled s₁.fibers f { w₁ with dependencies := v₁.dependencies } s₁.entangledRenderLanes (olds.map again) [] child fs' := by
  have nodup₁ : (partOf s₁.fibers f :: was.parts s₁.fibers).Nodup := by rw [still.parts.1, still.row]; exact nodup
  obtain ⟨fs₂, gs, first, run, at_, mk, bg⟩ := skips_one l (still.parts.2 p) (still.ready ready) hw₁ hv₁ busy nodup₁ line tops b
  refine ⟨first, ended f fs₂, begins_by P hw looks (by rw [other]; exact run), still.begun l p ready.here.2 (bg.still l (lt_of_some hw₁) (ended_still l f _)), ?_,
    ⟨gs, ?_⟩, fun n lt ne far => ?_⟩
  · rw [ended, modify_self at_]; rfl
  · refine mk.row.around b (fun n ne => ?_) Array.size_modify (fun n => ?_) (fun n ne => ?_) (fun n => ?_) (again_uses olds)
    · exact modify_others ne
    · exact (modify_parts (h := ({ · with dependencies := v₁.dependencies })) (fun _ => rfl) s₁.fibers).1 n
    · rw [ended, modify_others ne, modify_others ne]
    · exact (ended_parts f fs₂ n).trans ((modify_parts (h := ({ · with child := w₁.child })) (fun _ => rfl) fs₂).1 n).symm
  · have same := mk.others n (by rw [depends, Array.size_modify]; exact lt) ne (fun e => nomatch e) fun fate hf c v ho => by
      have parts := (modify_parts (f := f) (h := ({ · with dependencies := v₁.dependencies })) (fun _ => rfl) s₁.fibers).1
      rw [show partOf (depends f v₁ s₁.fibers) n = partOf s₁.fibers n from parts n, show partOf (depends f v₁ s₁.fibers) c = partOf s₁.fibers c from parts c]; exact far fate hf c v ho
    rw [modify_others ne, depends, modify_others ne] at same
    rw [ended, modify_others ne, same]

/-- As long as nothing is said of contexts, none has changed. -/
theorem no_context (c f : Nat) (s : Store W) : NoneChanged c f s := ⟨_, rfl, .inl rfl⟩

/-- Nobody has anything to do here, and the render goes past all that is in the fiber. -/
theorem begins_skipped (l : Leaves R) (p : Paired s.fibers) (hw : s.fibers[f]? = some w) (ready : Ready s.fibers f was)
    (looks : Gives (look P w.alternate f) { s with workInProgress := some f } .bailout s₁) (still : Still R f s.fibers s₁.fibers) (hw₁ : s₁.fibers[f]? = some w₁) {c : Nat} {v₁ : FiberNode}
    (other : w.alternate = some c) (hv₁ : s₁.fibers[c]? = some v₁) (calm : overlaps w₁.childLanes s₁.entangledRenderLanes = false) :
    ∃ fs', Gives (beginFiber P f) s none (s₁.put fs') ∧ Begun R s.fibers f was none fs' ∧
      (∃ more ∈ [0, 262144], fs'[f]? = some { w₁ with dependencies := v₁.dependencies, memoizedProps := w₁.pendingProps, flags := w₁.flags ||| more }) ∧
        ∀ n, n ≠ f → fs'[n]? = s₁.fibers[n]? := by
  obtain ⟨fs₂, run, is, bg⟩ := skips_all l (still.parts.2 p) (still.ready ready) hw₁ hv₁ calm (no_context c f _)
  refine ⟨ended f fs₂, begins_by P hw looks (by rw [other]; exact run), still.begun l p ready.here.2 (bg.still l (lt_of_some hw₁) (ended_still l f _)), ?_, fun n ne => ?_⟩ <;> rcases is with rfl | rfl
  · exact ⟨0, List.mem_cons_self, by rw [Nat.or_zero]; exact modify_self (depends_at v₁ hw₁) _⟩
  · exact ⟨262144, List.mem_cons_of_mem _ List.mem_cons_self, modify_self (looked_at (depends_at v₁ hw₁)) _⟩
  · rw [ended, modify_others ne, depends, modify_others ne]
  · rw [ended, modify_others ne, looked, modify_others ne, depends, modify_others ne]

/-- Nothing is in the fiber, and nothing comes into it. -/
theorem begins_empty (l : Leaves R) (p : Paired s.fibers) (hw : s.fibers[f]? = some w) (ready : Ready s.fibers f was)
    (looks : Gives (look P w.alternate f) { s with workInProgress := some f } (.fiber none) s₁) (still : Still R f s.fibers s₁.fibers) :
    Gives (beginFiber P f) s none (s₁.put (ended f s₁.fibers)) ∧ Begun R s.fibers f was none (ended f s₁.fibers) :=
  ⟨begins_by P hw looks rfl, (still.trans l (ended_still l f _)).skipped p ready⟩

end

/-! ## An example -/

/-- A paragraph that is shown (0), and its other fiber, which a render has come to. They have these children. -/
private def paragraph (before now : Val) : Store Unit := { page := (), fibers := #[
  { tag := 5, memoizedProps := .obj 0 (.object [("children", before)]), alternate := some 1 }, { tag := 5, pendingProps := .obj 1 (.object [("children", now)]), alternate := some 0 }] }
/-- Whether React has children to compare, and the flags of the paragraph then -/
private def found (s : Store Unit) : Option (Bool × Option Nat) := match (look { call := fun _ _ => stops } (some 0) 1).run.run s with
  | some (.ok (.children v), s) => some (!v matches .null, s.fibers[1]?.map (·.flags))
  | _ => none

-- A text that is all that an element has is no child. When it goes, and something else comes, the commit takes it away.
#guard found (paragraph (.text "a") (.text "b")) = some (false, some 0)
#guard found (paragraph (.text "a") (.obj 2 (.list [.text "b"]))) = some (true, some 32)

end ReactDom.Client.Tree
