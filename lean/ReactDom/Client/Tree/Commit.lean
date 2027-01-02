import ReactDom.Client.Tree.Shown
import ReactDom.Client.Root

/-!
# A commit puts the new tree in the place of the old one

When a render is through, its tree is there beside the one that is shown (`Built.shown`), and `root.current` still is the root of the old one. `commitRoot` makes it the one that is shown, and goes
through the fibers in four phases on its way.

- **`commitRoot_shown`**: behind a commit `root.current` is the root of the tree that the render has made, and that tree is as it has to be between two events (`Shown`). Each fiber of it is as the
  render has left it, but for its lanes, two flags, and what a ref leaves there (`Kept`). So its state, its properties, its type, its key and its node are those that the render has made.
- **`commitRoot_rests`** is the same where React renders again at the end of a commit. Effects of `useEffect` can still have to run behind a commit. `Rest` says all of this.
- **`flushPassiveEffects_rests`**: so it's still when they have run, later or at once.
- **`Rest.asWas`**: and for all that changes no fiber in between (`Calmly`).
- **`Rest.next`**: a render and its commit in one piece, from one page at rest to the next. `lean/Example/ReactCounter.lean` goes through two of them, and a click between them.

React can render again at the end of a commit, when the page has asked for it in the meantime. That's what these functions get as their argument `flush`. The theorems want of it only that it leaves
the page at rest, too. A render that is still to be made isn't spoken of here.

Of the functions of the page they want what `CommitCalm` says: whatever they do in a phase, the fibers stay as they are. `J` is what else is known of the page, and it can't speak of what a commit
writes itself (`AboutPage`). As long as nothing is said of effects and refs, every page keeps to it (`commit_calm`).
-/

namespace ReactDom.Client.Tree

variable {W α : Type}

/-! ## What is known in a commit -/

/-- A store without what a commit writes itself: the fibers, the DOM, and what is to be done when. What is left is the page, with its objects, its functions and its states. -/
def _root_.ReactDom.Client.Store.outsideCommit (s : Store W) : Store W := { s with
  fibers := #[], ops := [], names := [], propsOfNode := [], fiberOfNode := [], root := {}, tasks := [], nextTask := 0, needsPaint := false, executionContext := 0, updatePriority :=
    0, isInTransition := false
  pendingEffectsStatus := 0, pendingEffectsLanes := 0, isScheduled := false, didScheduleMicrotask := false, mightHavePendingSyncWork := false, microtasks := [], hasNestedUpdates :=
    false, nestedUpdateCount := 0 }

/-- `J` speaks of the page, and not of what a commit writes itself. -/
def AboutPage (J : Store W → Prop) : Prop := ∀ s s' : Store W, s'.outsideCommit = s.outsideCommit → J s → J s'

/-- In a phase of a commit, while `root` is the root that is shown. React knows that a commit is at work (4), so nothing is rendered now, whatever the page asks for. -/
structure InPhase (J : Store W → Prop) (root : Nat) (s : Store W) : Prop where
  page : J s
  atWork : overlaps s.executionContext 4 = true
  current : s.root.current = root
  effects : s.pendingEffectsStatus = 0

theorem InPhase.free {J : Store W → Prop} (about : AboutPage J) (root : Nat) : Free (InPhase J root) := fun s _ _ _ _ _ h => ⟨about s _ rfl h.page, h.atWork, h.current, h.effects⟩

/-- What is wanted of the functions of a page: whatever they do in a phase of the commit of the tree `t`, no fiber changes but for its lanes and what a ref leaves there (`Calmly`), and what `InPhase`
says stays true. And nothing in it is hidden (#46). -/
structure CommitCalm (J : Store W → Prop) (P : Page W) (lanes : Lanes) (fs : Array FiberNode) (t : Work) : Prop where
  mutation : ∀ root, MutationCalm (InPhase J root) P fs t
  layout : ∀ root, ∀ g ∈ t.row.all, Calmly (InPhase J root) (commitLayoutEffectOnFiber P g (return))
  unmount : ∀ root, UnmountCalm (InPhase J root) P fs t
  mount : ∀ root, ∀ g ∈ t.row.all, Calmly (InPhase J root) (commitPassiveMountOnFiber P lanes g (return))
  visible : ∀ g ∈ t.row.all, ∀ w, fs[g]? = some w → w.tag ≠ 22

/-- Between two steps of a commit, when the fibers are as `F` says -/
structure Between (J : Store W → Prop) (root : Nat) (F : Array FiberNode → Prop) (s : Store W) : Prop where
  page : J s
  current : s.root.current = root
  effects : s.pendingEffectsStatus = 0
  fibers : F s.fibers

/-! ## Steps with a priority of their own -/

/-- What is thrown is thrown again. So when this comes to its end, nothing was. -/
theorem gives_rethrow {x : React W α} {back : React W Unit} {s s' : Store W} {a : α} : Gives (tryCatch x fun thrown => do back; throw thrown) s a s' ↔ Gives x s a s' := by
  unfold Gives
  rw [run_tryCatch]
  cases hx : x.run.run s with
  | none => exact Iff.rfl
  | some p =>
    obtain ⟨e | b, u⟩ := p
    · refine ⟨fun h => ?_, fun h => nomatch h⟩
      obtain ⟨_, _, -, h⟩ := gives_bind.1 h
      cases h
    · exact Iff.rfl

theorem gives_withPriority {priority : Lanes} {x : React W α} {s s' : Store W} {a : α} : Gives (withPriority priority x) s a s' ↔
    ∃ u, Gives x { s with updatePriority := priority, isInTransition := false } a u ∧ s' = { u with updatePriority := s.updatePriority, isInTransition := s.isInTransition } := by
  unfold withPriority
  rw [gives_then (gives_get s)]
  dsimp only
  rw [gives_then (gives_modify _ _), gives_bind]
  constructor
  · rintro ⟨b, u, h, h'⟩
    cases h'
    exact ⟨u, gives_rethrow.1 h, rfl⟩
  · rintro ⟨u, h, rfl⟩
    exact ⟨a, u, gives_rethrow.2 h, rfl⟩

/-- **A phase** does `x`, while React knows that a commit is at work. -/
theorem gives_phase {priority : Lanes} {x : React W Unit} {s s' : Store W} : Gives (phase priority x) s () s' ↔
    ∃ u, Gives x { s with updatePriority := priority, isInTransition := false, executionContext := s.executionContext ||| 4 } () u ∧
      s' = { u with updatePriority := s.updatePriority, isInTransition := s.isInTransition, executionContext := s.executionContext } := by
  unfold phase
  rw [gives_withPriority]
  constructor
  · rintro ⟨u, h, rfl⟩
    rw [gives_then (gives_get _)] at h
    dsimp only at h
    rw [gives_then (gives_modify _ _), gives_bind] at h
    obtain ⟨_, v, h, h'⟩ := h
    cases h'
    exact ⟨v, h, rfl⟩
  · rintro ⟨u, h, rfl⟩
    refine ⟨{ u with executionContext := s.executionContext }, ?_, rfl⟩
    rw [gives_then (gives_get _)]
    dsimp only
    rw [gives_then (gives_modify _ _)]
    exact gives_bind.2 ⟨(), u, h, rfl⟩

section
variable {J : Store W → Prop} {root : Nat} {F F' : Array FiberNode → Prop}

/-- So in a phase all is known that is known in a commit, and behind it again. -/
theorem phase_brings (about : AboutPage J) {x : React W Unit} (priority : Lanes) (h : Brings (fun s => InPhase J root s ∧ F s.fibers) x fun _ s => InPhase J root s ∧ F' s.fibers) :
    Brings (Between J root F) (phase priority x) fun _ => Between J root F' := fun s _ s' i run => by
  obtain ⟨u, whole, rfl⟩ := gives_phase.1 run
  have does := fun start => h _ _ _ start whole
  obtain ⟨j, f⟩ := does ⟨⟨about s _ rfl i.page, by rw [overlaps_or]; simp [overlaps], i.current, i.effects⟩, i.fibers⟩
  exact ⟨about u _ rfl j.page, j.current, j.effects, f⟩

/-- A step that changes only React's own variables -/
theorem Between.own (about : AboutPage J) {g : Store W → Store W} (out : ∀ s, (g s).outsideCommit = s.outsideCommit) (fibers : ∀ s, (g s).fibers = s.fibers)
    (current : ∀ s, (g s).root.current = s.root.current) (effects : ∀ s, (g s).pendingEffectsStatus = s.pendingEffectsStatus) :
    Brings (Between J root F) (modify g : React W Unit) fun _ => Between J root F :=
  .modify fun s i => ⟨about _ _ (out s) i.page, (current s).trans i.current, (effects s).trans i.effects, by rw [fibers]; exact i.fibers⟩

end

/-! ## The four phases -/

section
variable {J : Store W → Prop} {P : Page W} {lanes : Lanes} {fs : Array FiberNode} {t : Work} {f root : Nat} {r : Row}

/-- There is room for the way down to each fiber. -/
theorem enough_room {gs : Array FiberNode} (h : Rendered fs t) (top : t.row = .node f r .nil) (size : gs.size = fs.size) : 2 * r.all.length < 3 * gs.size + 3 := by
  have := h.stands.length h.once
  rw [top] at this
  simp only [Row.all, List.append_nil, List.length_cons] at this
  omega

/-- While the DOM changes, nothing else becomes of the fibers than `Moved` says. -/
theorem mutation_brings (about : AboutPage J) (h : Rendered fs t) (top : t.row = .node f r .nil) (calm : CommitCalm J P lanes fs t) :
    Brings (fun s => InPhase J root s ∧ s.fibers = fs) (do commitMutationEffects P (← depth) f) fun _ s => InPhase J root s ∧ Moved t.row.all fs s.fibers := fun s _ s' ⟨j, e⟩ run => by
  subst e
  rw [gives_then (show Gives depth s _ s from rfl)] at run
  exact (mutation_is P (InPhase.free about root) j h top (calm.mutation root) (enough_room h top rfl)).2 _ _ run

theorem Kept.visible {gs : Array FiberNode} (kept : Kept t.row.all fs gs) (h : Rendered fs t) (visible : ∀ g ∈ t.row.all, ∀ w, fs[g]? = some w → w.tag ≠ 22) :
    ∀ g ∈ t.row.all, ∀ w, gs[g]? = some w → w.tag ≠ 22 := fun g hg w hw => by
  obtain ⟨v, hv⟩ := h.stands.here g hg
  obtain ⟨w', m, hw', e, -⟩ := kept g hg v hv
  cases hw.symm.trans hw'
  rw [e.tag]; exact visible g hg v hv

/-- In the phase of `useLayoutEffect` they stay as they are. -/
theorem layout_brings (h : Rendered fs t) (top : t.row = .node f r .nil) (calm : CommitCalm J P lanes fs t) :
    Brings (fun s => InPhase J root s ∧ Moved t.row.all fs s.fibers) (do commitLayoutEffects P (← depth) f) fun _ s => InPhase J root s ∧ Moved t.row.all fs s.fibers := fun s _ s' ⟨j, m⟩ run => by
  have all : t.row.all = f :: r.all := by rw [top]; simp [Row.all]
  have all' : (Row.node f r .nil).all = t.row.all := by rw [top]
  rw [gives_then (show Gives depth s _ s from rfl)] at run
  have same := layout_is P j (top ▸ m.stands h.stands) (all ▸ m.kept.visible h calm.visible) (all ▸ calm.layout root) (enough_room h top m.size)
  obtain ⟨j', same⟩ := Calmly.forM (fun g hg => calm.layout root g (all' ▸ (down_all _ _).subset ((order_perm _ _).mem_iff.1 hg))) s _ s' j (same.symm.trans run)
  exact ⟨j', m.trans same.moved⟩

/-- While effects of `useEffect` are cleaned up and run, what has gone is taken apart. What is shown stays. -/
theorem passive_brings (about : AboutPage J) (h : Rendered fs t) (top : t.row = .node f r .nil) (shown : Shown fs f r) (calm : CommitCalm J P lanes fs t) :
    Brings (fun s => InPhase J root s ∧ Moved t.row.all fs s.fibers) (do
      commitPassiveUnmountEffects P (← depth) f
      commitPassiveMountEffects P lanes (← depth) f) fun _ s => InPhase J root s ∧ Shown s.fibers f r ∧ Kept t.row.all fs s.fibers := fun s _ s'' ⟨j, m⟩ run => by
  have all : t.row.all = f :: r.all := by rw [top]; simp [Row.all]
  have all' : (Row.node f r .nil).all = t.row.all := by rw [top]
  rw [gives_then (show Gives depth s _ s from rfl)] at run
  obtain ⟨_, s', clean, run⟩ := gives_bind.1 run
  have i := (passiveUnmount_is P (InPhase.free about root) j h m top (calm.unmount root) (enough_room h top m.size)).2 _ _ clean
  have kept := i.kept m
  have shown' := (shown.moved (top ▸ m)).unmounted top i
  rw [gives_then (show Gives depth s' _ s' from rfl)] at run
  have same := passiveMount_is P lanes i.now shown'.stands (all ▸ kept.visible h calm.visible) (all ▸ calm.mount root) (enough_room h top (i.cut.size.trans m.size))
  obtain ⟨j', same⟩ := Calmly.forM (fun g hg => calm.mount root g (all' ▸ (down_all _ _).subset ((order_perm _ _).mem_iff.1 hg))) s' _ s'' i.now (same.symm.trans run)
  exact ⟨j', shown'.asWas same, kept.trans same.moved.kept⟩

end

/-! ## Between two events -/

/-- The page between two events: the row `r` is shown in the root `f`, and that is `root.current`. `fs` are the fibers as the last render has left them. Each one that is shown is still as it was
there (`left`). Either all is done, or effects of `useEffect` still have to run (5). Then all is there that they need: what the render has made and what it has taken away. -/
structure Rest (J : Store W → Prop) (P : Page W) (f : Nat) (r : Row) (fs : Array FiberNode) (s : Store W) : Prop where
  page : J s
  current : s.root.current = f
  shown : Shown s.fibers f r
  left : Kept (Row.node f r .nil).all fs s.fibers
  effects : s.pendingEffectsStatus = 0 ∨
    s.pendingEffectsStatus = 5 ∧ ∃ t, Rendered fs t ∧ t.row = .node f r .nil ∧ Shown fs f r ∧ Moved t.row.all fs s.fibers ∧ CommitCalm J P s.pendingEffectsLanes fs t

section
variable {J : Store W → Prop} {P : Page W} {f root : Nat} {r : Row} {fs : Array FiberNode} {s s' : Store W} {G : Nat → Row → Array FiberNode → Prop} {flush : React W Unit}

/-- A page that is at rest, when nobody asks what the last render has left -/
theorem Shown.rest (h : Shown s.fibers f r) (page : J s) (current : s.root.current = f) (done : s.pendingEffectsStatus = 0) : Rest J P f r s.fibers s :=
  ⟨page, current, h, (AsWas.refl _).moved.kept, .inl done⟩

/-- **Nothing becomes of it while only lanes change**, and what a ref leaves in a fiber. That's so for all that a page does between two renders (`Calmly`). -/
theorem Rest.asWas (h : Rest J P f r fs s) (page : J s') (same : AsWas s.fibers s'.fibers) (current : s'.root.current = s.root.current)
    (effects : s'.pendingEffectsStatus = s.pendingEffectsStatus ∧ s'.pendingEffectsLanes = s.pendingEffectsLanes) : Rest J P f r fs s' := by
  refine ⟨page, current.trans h.current, h.shown.asWas same, h.left.trans same.moved.kept, ?_⟩
  rw [effects.1, effects.2]
  exact h.effects.imp_right fun ⟨five, t, h, top, shown, m, calm⟩ => ⟨five, t, h, top, shown, m.trans same.moved, calm⟩

/-- The page is at rest, and `G` says which tree is shown, and what the render has left. -/
def Rests (J : Store W → Prop) (P : Page W) (G : Nat → Row → Array FiberNode → Prop) (s : Store W) : Prop := ∃ f r fs, G f r fs ∧ Rest J P f r fs s

/-- Steps that change only React's own variables -/
theorem Rests.own (about : AboutPage J) {g : Store W → Store W} (out : ∀ s, (g s).outsideCommit = s.outsideCommit) (fibers : ∀ s, (g s).fibers = s.fibers)
    (current : ∀ s, (g s).root.current = s.root.current) (effects : ∀ s, (g s).pendingEffectsStatus = s.pendingEffectsStatus ∧ (g s).pendingEffectsLanes = s.pendingEffectsLanes) :
    Brings (Rests J P G) (modify g : React W Unit) fun _ => Rests J P G :=
  .modify fun s ⟨f, r, fs, is, h⟩ => ⟨f, r, fs, is, h.asWas (about s _ (out s) h.page) (by rw [fibers]; exact .refl _) (current s) (effects s)⟩

/-- **When the effects of `useEffect` have run**, the page is at rest as before, and when they had to run, they don't have to any more. -/
theorem flushPassiveEffects_rests (about : AboutPage J) (again : Brings (Rests J P G) flush fun _ => Rests J P G) :
    Brings (Rests J P G) (flushPassiveEffects P flush) fun done s => Rests J P G s ∧ (done = false → s.pendingEffectsStatus = 0) := fun s done s' ⟨f, r, fs, is, h⟩ run => by
  unfold flushPassiveEffects at run
  rw [gives_then (gives_get s)] at run
  dsimp only at run
  split at run
  · next no => cases run; exact ⟨⟨f, r, fs, is, h⟩, fun _ => h.effects.resolve_right fun h => no h.1⟩
  obtain ⟨-, t, rendered, top, shown, moved, calm⟩ := h.effects.resolve_left (by omega)
  split at run
  · obtain ⟨_, _, stop, -⟩ := gives_bind.1 run; exact (never_throws _ _ _ _ stop).elim
  rw [gives_then (gives_modify _ _), h.current] at run
  obtain ⟨_, s₁, passive, run⟩ := gives_bind.1 run
  obtain ⟨u, whole, rfl⟩ := gives_phase.1 passive
  have phase := fun start => passive_brings (root := f) about rendered top shown calm _ _ _ start whole
  obtain ⟨j, shown', kept⟩ := phase ⟨⟨about s _ rfl h.page, by rw [overlaps_or]; simp [overlaps], h.current, rfl⟩, moved⟩
  obtain ⟨_, s₂, flushes, run⟩ := gives_bind.1 run
  obtain ⟨v, inner, rfl⟩ := gives_withPriority.1 flushes
  cases run
  have after := fun start => again _ _ _ start inner
  obtain ⟨f', r', fs', is', h'⟩ := after ⟨f, r, fs, is, about u _ rfl j.page, j.current, shown', top ▸ kept, .inl j.effects⟩
  exact ⟨⟨f', r', fs', is', h'.asWas (about v _ rfl h'.page) (.refl _) rfl ⟨rfl, rfl⟩⟩, fun h => nomatch h⟩

variable {t : Work} {lanes : Lanes}

/-- The end of a commit -/
theorem flushSpawnedWork_rests (about : AboutPage J) (again : Brings (Rests J P G) flush fun _ => Rests J P G) (h : Rendered fs t) (top : t.row = .node f r .nil) (shown : Shown fs f r)
    (calm : CommitCalm J P lanes fs t) (is : G f r fs) (hasPassiveEffects : Bool) :
    Brings (Between J f fun gs => Moved t.row.all fs gs) (flushSpawnedWork P flush hasPassiveEffects lanes) fun _ => Rests J P G := by
  have begins : Brings (Between J f fun gs => Moved t.row.all fs gs)
      (modify ({ · with needsPaint := true, pendingEffectsStatus := if hasPassiveEffects then 5 else 0, pendingEffectsLanes := lanes }) : React W Unit) fun _ => Rests J P G := .modify fun s i => by
    refine ⟨f, r, fs, is, about s _ rfl i.page, i.current, shown.moved (top ▸ i.fibers), top ▸ i.fibers.kept, ?_⟩
    cases hasPassiveEffects with
    | false => exact .inl rfl
    | true => exact .inr ⟨rfl, t, h, top, shown, i.fibers, calm⟩
  have schedules : Brings (Rests J P G) (ensureRootIsScheduled : React W Unit) fun _ => Rests J P G := by
    unfold ensureRootIsScheduled
    refine .bind (Rests.own about (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => ⟨rfl, rfl⟩) fun _ => .bind (.reads reads_get) fun _ => ?_
    split
    · exact Rests.own about (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
    · exact .pure fun _ i => i
  have last : Brings (Rests J P G) (do
      ensureRootIsScheduled
      modify fun s =>
        let isNested := overlaps lanes 261930 && overlaps s.root.pendingLanes 42
        { s with hasNestedUpdates := isNested, nestedUpdateCount := if isNested && s.hasNestedUpdates then s.nestedUpdateCount + 1 else 0 }
      flush : React W Unit) fun _ => Rests J P G :=
    .bind schedules fun _ => .bind (Rests.own about (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => ⟨rfl, rfl⟩) fun _ => again
  unfold flushSpawnedWork
  refine .bind begins fun _ => ?_
  split
  · exact .bind ((flushPassiveEffects_rests about again).mono fun _ _ h => h.1) fun _ => last
  · exact last

/-- spec 031 FR9: **a commit puts the tree that a render has made in the place of the one that was shown**, and it's shown then as it has to be between two events (`Rest`). `fs` are the fibers as the
render has left them, `t` is what it has done, and `f` the root of its tree, with the row `r` in it. Where `flush` renders again, another tree is shown in the end: `G` says what is known of both. -/
theorem commitRoot_rests (about : AboutPage J) (again : Brings (Rests J P G) flush fun _ => Rests J P G) (h : Rendered fs t) (top : t.row = .node f r .nil) (shown : Shown fs f r)
    (calm : CommitCalm J P lanes fs t) (is : G f r fs) : Brings (Between J root (· = fs)) (commitRoot P flush f lanes) fun _ => Rests J P G := by
  have own {F : Array FiberNode → Prop} {root : Nat} : ∀ {g : Store W → Store W}, (∀ s, (g s).outsideCommit = s.outsideCommit) → (∀ s, (g s).fibers = s.fibers) →
      (∀ s, (g s).root.current = s.root.current) → (∀ s, (g s).pendingEffectsStatus = s.pendingEffectsStatus) → Brings (Between J root F) (modify g : React W Unit) fun _ => Between J root F :=
    Between.own about
  -- the DOM changes, and then the new tree is the one that is shown
  have second (hasPassiveEffects : Bool) (flags : Nat) : Brings (Between J root fun gs => Moved t.row.all fs gs) (do
      modify fun s => { s with root := { s.root with current := f } }
      if overlaps flags 8772 then phase 2 do commitLayoutEffects P (← depth) f
      flushSpawnedWork P flush hasPassiveEffects lanes : React W Unit) fun _ => Rests J P G := by
    have spawned := flushSpawnedWork_rests about again h top shown calm is hasPassiveEffects
    dsimp only
    refine .bind (J := fun _ => Between J f fun gs => Moved t.row.all fs gs) (.modify fun s i => ⟨about s _ rfl i.page, rfl, i.effects, i.fibers⟩) fun _ => ?_
    split
    · exact .bind (phase_brings about 2 (layout_brings h top calm)) fun _ => spawned
    · exact spawned
  have first (hasPassiveEffects : Bool) (flags : Nat) : Brings (Between J root (· = fs)) (do
      if overlaps flags 13878 then
        phase 2 (commitBeforeMutationEffects f)
        phase 2 do commitMutationEffects P (← depth) f
      modify fun s => { s with root := { s.root with current := f } }
      if overlaps flags 8772 then phase 2 do commitLayoutEffects P (← depth) f
      flushSpawnedWork P flush hasPassiveEffects lanes : React W Unit) fun _ => Rests J P G := by
    have second := second hasPassiveEffects flags
    dsimp only at second ⊢
    split
    · refine .bind (J := fun _ => Between J root (· = fs)) (phase_brings about 2 ?_) fun _ => .bind (phase_brings about 2 (mutation_brings about h top calm)) fun _ => second
      unfold commitBeforeMutationEffects
      refine .bind (.reads (reads_read f)) fun w => ?_
      split
      · exact .modify fun s i => ⟨InPhase.free about root s s.fibers _ s.names s.propsOfNode s.fiberOfNode i.1, i.2⟩
      · exact .pure fun _ i => i
    · exact fun s a s' i => second s a s' ⟨i.page, i.current, i.effects, by rw [i.fibers]; exact (AsWas.refl fs).moved⟩
  unfold commitRoot markRootFinished
  refine .bind (.reads (reads_read f)) fun w => .bind (.reads reads_get) fun _ => .bind (own (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) fun _ =>
    .bind (own (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) fun _ => ?_
  dsimp only
  split
  · refine .bind (J := fun _ => Between J root (· = fs)) (fun s _ _ i run => ?_) fun _ => first _ _
    cases run
    exact ⟨about s _ rfl i.page, i.current, i.effects, i.fibers⟩
  · exact first _ _

/-- spec 031 FR9: so when nothing is rendered again at its end, **the tree that is shown is the one of `root.current`**, and it's the one that the render has made. Each of its fibers is as the render
has left it, but for its lanes, for 2 and 32 in its flags, and for what a ref leaves there. -/
theorem commitRoot_shown (about : AboutPage J) (h : Rendered fs t) (top : t.row = .node f r .nil) (shown : Shown fs f r) (calm : CommitCalm J P lanes fs t) (i : Between J root (· = fs) s)
    (run : Gives (commitRoot P (return) f lanes) s () s') : s'.root.current = f ∧ Shown s'.fibers s'.root.current r ∧ Kept (f :: r.all) fs s'.fibers := by
  obtain ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rest⟩ := commitRoot_rests (G := fun f' r' fs' => f' = f ∧ r' = r ∧ fs' = fs) about (.pure fun _ i => i) h top shown calm ⟨rfl, rfl, rfl⟩ _ _ _ i run
  exact ⟨rest.current, by rw [rest.current]; exact rest.shown, by have := rest.left; rwa [Row.all, Row.all, List.append_nil] at this⟩

end

/-! ## From one tree to the next -/

/-- spec 031 FR9: **from one page at rest to the next.** In `s` the tree of `c` is shown. A render makes the first fiber of the next one (`wip`), and begins with it in `s₁`. In between only lanes
change. Then it does its work, up to `s₂`. The commit begins in `s₃`, where the fibers are the same, and it puts the new tree in the place of the old one. `G` says which tree that is. -/
theorem Rest.next {J : Store W → Prop} {P : Page W} {R : FiberNode → FiberNode → Prop} {B : Nat → Store W → Option Nat → Store W → Prop} {C : Nat → Store W → Store W → Prop} (l : Leaves R)
    (hB : ∀ {f s child s' was}, B f s child s' → Paired s.fibers → Ready s.fibers f was → (partOf s.fibers f :: was.parts s.fibers).Nodup → Begun R s.fibers f was child s'.fibers)
    (hC : ∀ {f s s' inside w}, C f s s' → Paired s.fibers → s.fibers[f]? = some w → w.child = inside.first → Stands s.fibers inside → (partOf s.fibers f :: inside.parts s.fibers).Nodup →
      Completed R s.fibers f inside s'.fibers)
    (about : AboutPage J) {G : Nat → Row → Array FiberNode → Prop} {flush : React W Unit} (again : Brings (Rests J P G) flush fun _ => Rests J P G) {s s₁ s₂ s₃ s' : Store W} {c g : Nat} {r : Row}
    {fs fs₁ : Array FiberNode} {done : List Nat} {lanes : Lanes} (rest : Rest J P c r fs s) (wip : Gives (createWorkInProgress c .null) s g (s.put fs₁)) (same : AsWas fs₁ s₁.fibers)
    (work : Works B C none done (some g) s₁ s₂) (nodes : ∀ f ∈ done, ∀ w, s₂.fibers[f]? = some w → w.HasNode) (calm : ∀ t, CommitCalm J P lanes s₂.fibers t)
    (is : ∀ r', Shown s₂.fibers g r' → G g r' s₂.fibers) (start : Between J c (· = s₂.fibers) s₃) (run : Gives (commitRoot P flush g lanes) s₃ () s') : Rests J P G s' := by
  obtain ⟨g', fs', wip', -, begins⟩ := rest.shown.begins
  obtain ⟨rfl, e⟩ := gives_unique wip wip'
  cases (congrArg Store.fibers e : fs' = fs₁)
  obtain begins := begins.only settled_leaves (same.only begins.shown.paired) fun _ _ => List.not_mem_nil
  obtain ⟨waits, p, n, fine, -⟩ := begins.ready
  obtain ⟨t, rfl, b, -⟩ := work.built l hB hC (Q := fun _ _ _ => True) ⟨fun _ _ => trivial, fun _ => trivial⟩ (fun _ _ _ _ _ _ _ _ _ => trivial) waits p n fine
  obtain ⟨r', top, rendered, shown, -⟩ := b.shown begins nodes
  exact commitRoot_rests about again rendered top shown (calm t) (is r' shown) _ _ _ start run

/-! ## As long as nothing is said of effects and refs -/

section
variable {J : Store W → Prop}

theorem Calmly.looks {x : React W α} (h : Looks J x) : Calmly J x := fun s r s' j e => by rw [h s r s' j e]; exact ⟨j, .refl _⟩
/-- A step that changes no fiber -/
theorem Calmly.modify {g : Store W → Store W} (h : ∀ s, J s → J (g s)) (same : ∀ s, (g s).fibers = s.fibers) : Calmly J (modify g : React W Unit) := fun s _ _ j e => by
  cases e; exact ⟨h s j, by rw [same]; exact .refl _⟩

/-- A step that is only made in some cases, and then the rest -/
theorem Calmly.when {β : Type} {c : Prop} [Decidable c] {x : React W Unit} {k : Unit → React W β} (h : Calmly J x) (h' : ∀ u, Calmly J (k u)) : Calmly J (if c then x >>= k else k ()) := by
  split
  · exact .bind h h'
  · exact h' ()

section
variable (P : Page W)

theorem effects_look (I : Store W → Prop) (flags f : Nat) (ancestor : Option Nat) : Looks I (commitHookEffectListUnmount P flags f ancestor) ∧ Looks I (commitHookEffectListMount P flags f) := by
  unfold commitHookEffectListUnmount commitHookEffectListMount hasEffects
  refine ⟨?_, ?_⟩ <;> refine .bind (.bind (.read f) fun _ => .pure _) fun has => ?_ <;> split <;> first | exact .stops | exact .pure _
theorem refs_look (I : Store W → Prop) (w : FiberNode) (f : Nat) (ancestor : Option Nat) :
    Looks I (commitMutationEffectsOnFiber.detachRef P w) ∧ Looks I (safelyDetachRef P f ancestor) ∧ Looks I (safelyAttachRef P f ancestor) := by
  have one (g : Nat) : Looks I (do if (← Client.read g).ref.isNothing then return else stops : React W Unit) := .bind (.read g) fun w => by split <;> first | exact .stops | exact .pure _
  unfold commitMutationEffectsOnFiber.detachRef safelyDetachRef safelyAttachRef
  exact ⟨by split <;> first | exact .pure _ | exact .bind (.read _) fun _ => one _, one f, one f⟩

/-- **No function of a page runs in a commit as yet**, so every page is calm there. Whoever describes effects (#41) and refs (#42) has to show it of them. -/
theorem commit_calm (about : AboutPage J) (lanes : Lanes) {fs : Array FiberNode} (t : Work) (seen : ∀ (g : Nat) (w : FiberNode), fs[g]? = some w → w.tag ∉ [4, 13, 22, 31]) :
    CommitCalm J P lanes fs t := by
  have own (root : Nat) {g : Store W → Store W} (out : ∀ s, (g s).outsideCommit = s.outsideCommit ∧ (g s).fibers = s.fibers ∧ (g s).executionContext = s.executionContext ∧ (g s).root = s.root ∧
      (g s).pendingEffectsStatus = s.pendingEffectsStatus) : Calmly (InPhase J root) (modify g : React W Unit) :=
    .modify (fun s i => by
      obtain ⟨a, -, b, c, d⟩ := out s
      exact ⟨about s _ a i.page, by rw [b]; exact i.atWork, by rw [c]; exact i.current, d.trans i.effects⟩) fun s => (out s).2.1
  have asks (root : Nat) (ops : List Page.Op) : Calmly (InPhase J root) (ask ops) := own root fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  have unmounts (root flags f : Nat) (ancestor : Option Nat) : Calmly (InPhase J root) (commitHookEffectListUnmount P flags f ancestor) := .looks (effects_look P _ flags f ancestor).1
  have mounts (root flags f : Nat) : Calmly (InPhase J root) (commitHookEffectListMount P flags f) := .looks (effects_look P _ flags f none).2
  have detaches (root f : Nat) (ancestor : Option Nat) : Calmly (InPhase J root) (safelyDetachRef P f ancestor) := .looks (refs_look P _ {} f ancestor).2.1
  have attaches (root f : Nat) (ancestor : Option Nat) : Calmly (InPhase J root) (safelyAttachRef P f ancestor) := .looks (refs_look P _ {} f ancestor).2.2
  have old (root : Nat) (w : FiberNode) : Calmly (InPhase J root) (commitMutationEffectsOnFiber.detachRef P w) := .looks (refs_look P _ w 0 none).1
  have names (root : Nat) (r : Option (List Page.Op × Names)) : Calmly (InPhase J root) (setNames r) :=
    .bind (.looks (.lift _)) fun _ => .bind (own root fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) fun _ => asks root _
  have props (root node : Nat) (v : Val) : Calmly (InPhase J root) (modify fun s => { s with propsOfNode := (node, v) :: s.propsOfNode.filter (·.1 != node) } : React W Unit) :=
    own root fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  have tags : ∀ (g : Nat) (w : FiberNode), fs[g]? = some w → w.tag ≠ 4 ∧ w.tag ≠ 13 ∧ w.tag ≠ 22 ∧ w.tag ≠ 31 := fun g w hw => by simpa using seen g w hw
  refine ⟨fun root => ⟨fun g _ w => ?_, fun g _ w => ?_, fun _ _ g _ ancestor => ?_, fun g _ w hw => (tags g w hw).2, fun _ _ g _ w hw => ⟨(tags g w hw).1, (tags g w hw).2.2.1⟩⟩, fun root g _ => ?_,
    fun root => ⟨fun g _ => ?_, fun _ _ x _ g => ?_, fun g _ w hw => (tags g w hw).2.2.1⟩, fun root g _ => ?_, fun g _ w hw => (tags g w hw).2.2.1⟩
  · unfold mutationBefore commitEvents
    split <;> first | exact .pure _ | exact .looks .stops | skip
    all_goals split <;> first | exact .pure _ | exact old root w | skip
    all_goals exact .bind (.looks (.read _)) fun _ => by split <;> first | exact .pure _ | exact .looks .stops
  · unfold mutationAfter
    split <;> first | exact .pure _ | skip
    all_goals first
      | (split <;> first | exact .pure _ | exact old root w | exact .bind (unmounts _ _ _ _) fun _ => .bind (mounts _ _ _) fun _ => unmounts _ _ _ _)
      | skip
    · dsimp only
      refine .when (old root w) fun _ => .bind (.looks (.lift _)) fun node => .bind (.looks (.read g)) fun _ => .when (asks root _) fun _ => ?_
      split
      · have tail (old : Val) : Calmly (InPhase J root) (do
            match w.type, old, w.memoizedProps with
            | .text tag, .obj _ (.object last), .obj _ (.object next) => let (last, next) := nodesOfBoth last next; setNames (updateProperties (← get).names node tag last next)
            | _, _, _ => stops
            modify fun s => { s with propsOfNode := (node, w.memoizedProps) :: s.propsOfNode.filter (·.1 != node) } : React W Unit) := by
          dsimp only
          split
          · exact .bind (.looks .get) fun _ => .bind (names root _) fun _ => props root _ _
          · exact .bind (.looks .stops) fun _ => props root _ _
        split
        · exact .bind (.looks (.read _)) fun _ => .bind (.pure _) tail
        · exact .bind (.pure _) tail
      · exact .pure _
    · split
      · split
        · exact .bind (.looks (.lift _)) fun _ => asks root _
        · exact .looks .stops
      · exact .pure _
  · unfold deletionInto
    refine .bind (.looks (.read _)) fun _ => ?_
    split <;> first | exact .pure _ | exact detaches _ _ _ | exact .bind (unmounts _ _ _ _) fun _ => unmounts _ _ _ _
  · unfold commitLayoutEffectOnFiber commitCallbacks commitOffscreenLayout
    refine .bind (.looks (.read _)) fun w => ?_
    dsimp only
    rw [show (if overlaps w.subtreeFlags 8772 then (return : React W Unit) else return) = (return : React W Unit) by split <;> rfl]
    split <;> first | exact .pure _ | exact .looks .stops | skip
    all_goals first
      | (refine .bind (.pure _) fun _ => ?_; split <;> first | exact .pure _ | exact mounts _ _ _ | exact .looks .stops)
      | skip
    · refine .bind (.pure _) fun _ => .when (.looks .stops) fun _ => ?_
      split <;> first | exact .pure _ | exact attaches _ _ _
    · exact .when (attaches _ _ _) fun _ => .pure _
  · unfold unmountOut
    refine .bind (.looks (.read _)) fun _ => ?_
    split <;> first | exact .pure _ | skip
    all_goals split <;> first | exact .pure _ | exact unmounts _ _ _ _
  · unfold goneInto
    refine .bind (.looks (.read _)) fun _ => ?_
    split <;> first | exact .pure _ | exact unmounts _ _ _ _
  · unfold commitPassiveMountOnFiber commitOffscreenPassiveMount
    refine .bind (.looks (.read _)) fun w => ?_
    dsimp only
    rw [show (if overlaps w.subtreeFlags (passiveMask lanes) then (return : React W Unit) else return) = (return : React W Unit) by split <;> rfl]
    split <;> first | exact .pure _ | exact .looks .stops | skip
    all_goals refine .bind (.pure _) fun _ => ?_; split <;> first | exact .pure _ | exact mounts _ _ _

end

end

end ReactDom.Client.Tree
