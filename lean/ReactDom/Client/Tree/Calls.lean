import ReactDom.Client.Root
import ReactDom.Client.Tree.Pages

/-!
# What a page does while it renders leaves the tree alone

`begun` asks of a component that it leaves the tree alone while it renders (`CalmIn`). Here is where that comes from.

- **`Quiet f context x`**: while the component in `f` renders, `x` leaves the tree alone, however it ends. Of the fibers only that component changes, with the hooks in both of its fibers, and the
  lanes of others.
- The functions of React that a component can call are quiet: `quiet_useState`, `quiet_useReducer`, `quiet_flushSync`, and in `quiet_made` what React has made, such as a setter of any component.
- **`quiet_page`**: when what a page says is made of such calls, all its functions are quiet, however deep they call each other. It doesn't matter which function a number belongs to, since that holds
  for all of them. **`calm_page`**: so each component of the page is calm. `lean/Example/ReactCounter.lean` has such a page.

## Another function of React

Whoever describes another function that can be called in a render adds its case here, such as `quiet_useMemo`:

1. Unfold it, and go through it with `quiet_steps`. In the brackets come the facts about what it calls. That's `h` for the functions of the page, and for a hook `quiet_dispatch`, `quiet_mountHook`,
`quiet_updateHook`, `quiet_readHook` and `quiet_writeHook`. 2. In a step all but the fibers can change (`Quiet.modify`), of the component that renders all but its links, what has gone from it, and
what it is for (`Quiet.own`), and of any fiber its lanes (`Quiet.lanes`). Another kind of step needs its own lemma, as `quiet_base` is one for the updates that come into the hook of before. 3. What
React makes for it (`Made`) has its case in `quiet_made`.

A page that calls it takes `quiet_useMemo` into the brackets, where it shows that it's calm.
-/

namespace ReactDom.Client.Tree

variable {W α β : Type} {P : Page W} {f context : Nat}

/-- While the component in `f` renders, `x` leaves the tree alone, however it ends. -/
def Quiet (f context : Nat) (x : React W α) : Prop := ∀ s r s', Paired s.fibers → s.currentlyRenderingFiber = some f → s.executionContext = context → x.run.run s = some (r, s') →
  Still Calm f s.fibers s'.fibers ∧ s'.currentlyRenderingFiber = some f ∧ s'.executionContext = context

/-- So is each function of a page. -/
abbrev QuietPage (P : Page W) (f context : Nat) : Prop := ∀ v args, Quiet f context (P.callVal v args)

/-! ## Steps -/

theorem Quiet.bind {x : React W α} {g : α → React W β} (h : Quiet f context x) (h' : ∀ a, Quiet f context (g a)) : Quiet f context (x >>= g) := fun s r s'' p hf hc e => by
  rw [run_bind] at e
  cases hx : x.run.run s with
  | none => rw [hx] at e; cases e
  | some q =>
    obtain ⟨a | a, s'⟩ := q <;> rw [hx] at e <;> obtain ⟨still, hf', hc'⟩ := h _ _ _ p hf hc hx
    · cases e; exact ⟨still, hf', hc'⟩
    · obtain ⟨b, last⟩ := h' a _ _ _ (still.parts.2 p) hf' hc' e
      exact ⟨still.trans calm_leaves b, last⟩

theorem Quiet.tryCatch {x : React W α} {k : Thrown → React W α} (h : Quiet f context x) (h' : ∀ e, Quiet f context (k e)) : Quiet f context (tryCatch x k) := fun s r s'' p hf hc e => by
  rw [run_tryCatch] at e
  cases hx : x.run.run s with
  | none => rw [hx] at e; cases e
  | some q =>
    obtain ⟨a | a, s'⟩ := q <;> rw [hx] at e <;> obtain ⟨still, hf', hc'⟩ := h _ _ _ p hf hc hx
    · obtain ⟨b, last⟩ := h' a _ _ _ (still.parts.2 p) hf' hc' e
      exact ⟨still.trans calm_leaves b, last⟩
    · cases e; exact ⟨still, hf', hc'⟩

/-- A change of something else than the fibers, such as the variables of the page -/
theorem Quiet.modify {g : Store W → Store W} (h : ∀ s, (g s).fibers = s.fibers ∧ (g s).currentlyRenderingFiber = s.currentlyRenderingFiber ∧ (g s).executionContext = s.executionContext := by
    exact fun _ => ⟨rfl, rfl, rfl⟩) : Quiet f context (modify g : React W Unit) := fun s _ _ _ hf hc e => by
  cases e
  obtain ⟨a, b, c⟩ := h s
  exact ⟨by rw [a]; exact .refl calm_leaves f _, b.trans hf, c.trans hc⟩

theorem Quiet.pure (a : α) : Quiet f context (pure a : React W α) := fun _ _ _ _ hf hc e => by cases e; exact ⟨.refl calm_leaves f _, hf, hc⟩
theorem Quiet.throws (e : Thrown) : Quiet f context (throw e : React W α) := fun _ _ _ _ hf hc e => by cases e; exact ⟨.refl calm_leaves f _, hf, hc⟩
theorem Quiet.stops : Quiet f context (stops : React W α) := fun _ _ _ _ _ _ e => nomatch e
theorem Quiet.get : Quiet f context (get : React W (Store W)) := fun _ _ _ _ hf hc e => by cases e; exact ⟨.refl calm_leaves f _, hf, hc⟩
theorem Quiet.lift (o : Option α) : Quiet f context (liftM o : React W α) := fun _ _ _ _ hf hc e => by cases o <;> cases e; exact ⟨.refl calm_leaves f _, hf, hc⟩
theorem Quiet.read (g : Nat) : Quiet f context (read g : React W FiberNode) := .bind .get fun _ => .lift _
theorem Quiet.readQueue (q : Nat) : Quiet f context (readQueue q : React W Queue) := .bind .get fun _ => .lift _
theorem Quiet.writeQueue (q : Nat) (change : Queue → Queue) : Quiet f context (writeQueue q change : React W Unit) := .modify
theorem Quiet.newObject (what : What) (fields : List (Units × Val)) : Quiet f context (newObject what fields : React W Val) := fun _ _ _ _ hf hc e => by
  cases e; exact ⟨.refl calm_leaves f _, hf, hc⟩
theorem Quiet.newFunction (made : Made) : Quiet f context (newFunction made : React W Val) := .bind .get fun _ => .bind .modify fun _ => .newObject _ _
theorem Quiet.throwReactError (code : Nat) : Quiet f context (throwReactError code : React W α) := .bind (.newObject _ _) fun _ => .throws _

/-- Any fiber can get other lanes. -/
theorem Quiet.lanes (g : Nat) {change : FiberNode → FiberNode} (h : ∀ w, Calm w (change w)) : Quiet f context (write g change : React W Unit) := fun s _ _ _ hf hc e => by
  cases e
  refine ⟨⟨Array.size_modify, fun n w hw => ?_⟩, hf, hc⟩
  by_cases e : n = g
  · subst e
    exact ⟨_, modify_self hw change, calm_leaves.links (h w), .of_marks (calm_leaves.marks (h w)), calm_leaves.remains (h w), fun _ => calm_leaves.shown (h w), fun _ => h w⟩
  · exact ⟨w, by rw [modify_others e, hw], rfl, .refl w, .of rfl rfl, fun _ => rfl, fun _ => rfl⟩

/-- The component that renders can change in all but its links, what has gone from it, and what it is for. -/
theorem Quiet.own {change : FiberNode → FiberNode} (links : ∀ w, (change w).links = w.links) (grows : ∀ w, Grows w (change w)) (keeps : ∀ w, Remains w (change w)) :
    Quiet f context (write f change : React W Unit) := fun s _ _ _ hf hc e => by
  cases e
  exact ⟨.write calm_leaves links grows _ fun w _ => keeps w, hf, hc⟩

/-- The component that renders is the one in `f`. -/
theorem Quiet.rendering {g : Nat → React W β} (h : Quiet f context (g f)) : Quiet f context (renderingFiber >>= g) := fun s r s' p hf hc e => by
  have run : (renderingFiber : React W Nat).run.run s = some (.ok f, s) := by unfold renderingFiber; rw [run_bind, run_get]; simp only [hf]; rfl
  rw [run_bind, run] at e
  exact h _ _ _ p hf hc e

/-- A loop over a list -/
theorem Quiet.each {body : α → PUnit → React W (ForInStep PUnit)} (h : ∀ a u, Quiet f context (body a u)) : ∀ (as : List α) (u : PUnit), Quiet f context (forIn as u body : React W PUnit)
  | [], _ => .pure _
  | a :: as, u => by rw [List.forIn_cons]; exact .bind (h a u) fun | .done _ => .pure _ | .yield _ => each h as _

/-- Goes through a function of React step by step. In the brackets are the facts about what it calls. -/
syntax "quiet_steps" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| quiet_steps) => `(tactic| quiet_steps [])
  | `(tactic| quiet_steps [$hs,*]) => `(tactic| repeat' with_reducible first
      $[| apply $hs]*
      | exact Quiet.pure _ | exact Quiet.stops | exact Quiet.get | exact Quiet.lift _ | exact Quiet.read _ | exact Quiet.readQueue _ | exact Quiet.writeQueue _ _
      | exact Quiet.newObject _ _ | exact Quiet.newFunction _ | exact Quiet.throwReactError _ | exact Quiet.throws _
      | refine Quiet.rendering ?_ | refine Quiet.bind ?_ fun _ => ?_ | refine Quiet.tryCatch ?_ fun _ => ?_ | refine Quiet.each (fun _ _ => ?_) _ _
      | (refine Quiet.modify ?_; with_unfolding_all exact fun _ => ⟨rfl, rfl, rfl⟩)
      | (refine Quiet.own ?_ ?_ ?_ <;> with_unfolding_all first
          | exact fun _ => rfl | exact fun _ => ⟨rfl, rfl, rfl⟩ | exact fun _ => ⟨rfl, overlaps_more (by decide), rfl⟩ | exact fun _ => ⟨⟨rfl, rfl, rfl, rfl, .inl rfl⟩, fun _ _ => rfl⟩)
      | (refine Quiet.lanes _ ?_; with_unfolding_all exact fun _ => rfl)
      | split | dsimp only)

/-! ## Hooks -/

theorem quiet_mountHook : Quiet f context (mountWorkInProgressHook : React W Nat) := by unfold mountWorkInProgressHook; quiet_steps
theorem quiet_updateHook : Quiet f context (updateWorkInProgressHook : React W Nat) := by unfold updateWorkInProgressHook; quiet_steps
theorem quiet_readHook (i : Nat) : Quiet f context (readHook i : React W Hook) := by unfold readHook; quiet_steps
theorem quiet_writeHook (i : Nat) (change : Hook → Hook) : Quiet f context (writeHook i change : React W Unit) := by unfold writeHook; quiet_steps
theorem quiet_dispatch {mount update rerender : React W α} (h : Quiet f context mount) (h' : Quiet f context update) (h'' : Quiet f context rerender) :
    Quiet f context (dispatch mount update rerender) := by unfold dispatch; quiet_steps [h, h', h'']

/-! ## States -/

theorem quiet_reduce (h : QuietPage P f context) (r : Reducer) (state action : Val) : Quiet f context (r.reduce P state action) := by unfold Reducer.reduce; quiet_steps [h]
theorem quiet_mountQueue (i : Nat) (state : Val) (r : Reducer) (made : (fiber queue : Nat) → Made) : Quiet f context (mountQueue i state r made : React W (Val × Val)) := by
  unfold mountQueue; quiet_steps [quiet_writeHook]

theorem quiet_runUpdates (h : QuietPage P f context) (r : Reducer) : ∀ (us : List Update) (state : Val) (left : Option (Val × List Update)), Quiet f context (runUpdates P r us state left)
  | [], _, _ => .pure _
  | u :: us, state, left => by unfold runUpdates; quiet_steps [quiet_reduce h, quiet_runUpdates h r us]

theorem base_shown (i : Nat) (updates : List Update) (w : FiberNode) : ({ w with hooks := w.hooks.modify i ({ · with baseQueue := updates }) } : FiberNode).shown = w.shown := by
  have same : ∀ (hooks : List Hook) (i : Nat), (hooks.modify i ({ · with baseQueue := updates })).map (fun h : Hook => { h with baseQueue := [] }) = hooks.map fun h => { h with baseQueue := [] } := by
    intro hooks
    induction hooks with
    | nil => intro i; cases i <;> rfl
    | cons h hooks ih => intro i; cases i with
      | zero => rfl
      | succ i => rw [List.modify_succ_cons, List.map_cons, List.map_cons, ih]
  unfold FiberNode.shown FiberNode.still
  dsimp only
  rw [same]

/-- The updates that wait come into the hook of before, too, in the other fiber of the component (line 4864). -/
theorem quiet_base {updates : List Update} {k : React W β} (h : Quiet f context k) : Quiet f context (do
    if let (some c, some old) := ((← read (← renderingFiber)).alternate, (← get).currentHook) then write c fun w => { w with hooks := w.hooks.modify old ({ · with baseQueue := updates }) }
    k) := .rendering fun s r s' p hf hc e => by
  obtain ⟨w, hw, e⟩ : ∃ w, s.fibers[f]? = some w ∧ (do
      if let (some c, some old) := (w.alternate, (← (get : React W (Store W))).currentHook) then write c fun w => { w with hooks := w.hooks.modify old ({ · with baseQueue := updates }) }
      k).run.run s = some (r, s') := by
    unfold read at e
    rw [bind_assoc, run_bind, run_get] at e
    dsimp only at e
    rw [run_bind, run_lift] at e
    cases hw : s.fibers[f]? with
    | none => rw [hw] at e; cases e
    | some w => rw [hw] at e; exact ⟨w, rfl, e⟩
  rw [run_bind, run_get] at e
  dsimp only at e
  split at e
  · next c old same =>
    have step : Still Calm f s.fibers (s.fibers.modify c fun w => { w with hooks := w.hooks.modify old ({ · with baseQueue := updates }) }) :=
      .change calm_leaves (.refl calm_leaves _ _) (p.other ((alternateOf_some hw).trans (congrArg Prod.fst same))) (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩) (.inr (base_shown _ _))
    obtain ⟨still, last⟩ := h { s with fibers := s.fibers.modify c fun w => { w with hooks := w.hooks.modify old ({ · with baseQueue := updates }) } } _ _ (step.parts.2 p) hf hc e
    exact ⟨step.trans calm_leaves still, last⟩
  · exact h _ _ _ p hf hc e

theorem quiet_updateReducer (h : QuietPage P f context) (i : Nat) (r : Reducer) : Quiet f context (updateReducerImpl P i r) := by
  have rest : ∀ (hook : Hook) (q : Nat) (queue : Queue) (updates : List Update), Quiet f context (do
      if updates.isEmpty then
        writeHook i fun hook => { hook with memoizedState := .value hook.baseState }
        writeQueue q ({ · with lanes := 0 })
        return (hook.baseState, queue.dispatch)
      let (state, left) ← runUpdates P r updates hook.baseState none
      if !objectIs state hook.state then modify ({ · with didReceiveUpdate := true })
      let (baseState, baseQueue) := left.getD (state, [])
      writeHook i ({ · with memoizedState := .value state, baseState, baseQueue })
      writeQueue q ({ · with lastRenderedState := state })
      return (state, queue.dispatch)) := fun hook q queue updates => by quiet_steps [quiet_writeHook, quiet_runUpdates h]
  unfold updateReducerImpl
  refine .bind (quiet_readHook _) fun hook => ?_
  dsimp only
  split
  · next q _ => exact .bind (.readQueue _) fun queue => .bind (.writeQueue _ _) fun _ => quiet_base (rest hook q queue _)
  · quiet_steps

theorem quiet_useState (h : QuietPage P f context) (initialState : Val) : Quiet f context (useState P initialState) := by
  unfold useState rerenderReducer; quiet_steps [quiet_dispatch, h, quiet_mountHook, quiet_mountQueue, quiet_updateHook, quiet_updateReducer h]
theorem quiet_useReducer (h : QuietPage P f context) (reducer initialArg init : Val) : Quiet f context (useReducer P reducer initialArg init) := by
  unfold useReducer rerenderReducer; quiet_steps [quiet_dispatch, h, quiet_mountHook, quiet_mountQueue, quiet_updateHook, quiet_updateReducer h]

/-! ## Setters -/

theorem quiet_addLanes (g : Nat) (lanes : Lanes) : Quiet f context (addLanes g lanes : React W Unit) := by unfold addLanes; quiet_steps
theorem quiet_enqueue (g : Nat) (queue : Option Nat) (update : Option Update) (lane : Lanes) : Quiet f context (enqueueConcurrentUpdate g queue update lane : React W Unit) := by
  unfold enqueueConcurrentUpdate; quiet_steps [quiet_addLanes]

theorem quiet_mark (g : Nat) (lane : Lanes) : Quiet f context (markUpdateLaneFromFiberToRoot g lane : React W Unit) := by
  have up : ∀ (room : Nat) (p : Option Nat), Quiet f context (markUpdateLaneFromFiberToRoot.up lane room p : React W Unit) := fun room => by
    induction room with
    | zero => intro p; cases p <;> exact (by unfold markUpdateLaneFromFiberToRoot.up; quiet_steps)
    | succ room ih => intro p; cases p with
      | none => unfold markUpdateLaneFromFiberToRoot.up; quiet_steps
      | some p => unfold markUpdateLaneFromFiberToRoot.up; quiet_steps [ih]
  unfold markUpdateLaneFromFiberToRoot; quiet_steps [quiet_addLanes, up]

theorem quiet_finish : Quiet f context (finishQueueingConcurrentUpdates : React W Unit) := by
  unfold finishQueueingConcurrentUpdates; quiet_steps [quiet_mark]

theorem quiet_root (g : Nat) : Quiet f context (getRootForUpdatedFiber g : React W Bool) := by
  have up : ∀ room g, Quiet f context (getRootForUpdatedFiber.up room g : React W Bool) := fun room => by
    induction room with
    | zero => intro g; unfold getRootForUpdatedFiber.up; quiet_steps
    | succ room ih => intro g; unfold getRootForUpdatedFiber.up; quiet_steps [ih]
  unfold getRootForUpdatedFiber; quiet_steps [up]

theorem quiet_lane : Quiet f context (requestUpdateLane : React W Lanes) := by unfold requestUpdateLane requestTransitionLane; quiet_steps
theorem quiet_schedule (lane : Lanes) : Quiet f context (scheduleUpdateOnFiber lane : React W Unit) := by
  unfold scheduleUpdateOnFiber markRootUpdated ensureRootIsScheduled; quiet_steps
theorem quiet_entangle (q : Nat) (lane : Lanes) : Quiet f context (entangleTransitionUpdate q lane : React W Unit) := by unfold entangleTransitionUpdate; quiet_steps
theorem quiet_enqueueUpdate (g q : Nat) (update : Update) : Quiet f context (enqueueUpdate g q update : React W Unit) := by
  unfold enqueueUpdate; quiet_steps [quiet_enqueue, quiet_root, quiet_schedule, quiet_entangle]
theorem quiet_isRenderPhase (g : Nat) : Quiet f context (isRenderPhaseUpdate g : React W Bool) := by unfold isRenderPhaseUpdate; quiet_steps
theorem quiet_ownUpdate (q : Nat) (update : Update) : Quiet f context (enqueueRenderPhaseUpdate q update : React W Unit) := by unfold enqueueRenderPhaseUpdate; quiet_steps
theorem quiet_eager (h : QuietPage P f context) (g q : Nat) (action : Val) : Quiet f context (computeEagerState P g q action) := by unfold computeEagerState; quiet_steps [quiet_reduce h]

theorem quiet_setState (h : QuietPage P f context) (g q : Nat) (action : Val) : Quiet f context (dispatchSetState P g q action) := by
  unfold dispatchSetState; quiet_steps [quiet_lane, quiet_isRenderPhase, quiet_ownUpdate, quiet_eager h, quiet_enqueue, quiet_finish, quiet_enqueueUpdate]
theorem quiet_dispatchAction (g q : Nat) (action : Val) : Quiet f context (dispatchReducerAction g q action : React W Unit) := by
  unfold dispatchReducerAction; quiet_steps [quiet_lane, quiet_isRenderPhase, quiet_ownUpdate, quiet_enqueueUpdate]

/-! ## Pages -/

/-- What the functions do that React has made -/
theorem quiet_made (h : QuietPage P f context) (args : List Val) (made : Made) : Quiet f context (callMade P args made) := by
  cases made <;> unfold callMade
  case setState g q => quiet_steps [quiet_setState h]
  case dispatch g q => quiet_steps [quiet_dispatchAction]
  case start => unfold callStart; quiet_steps
  case setOptimistic => unfold dispatchOptimisticSetState; quiet_steps
  case act => unfold dispatchActionState; quiet_steps
  case effectEvent => unfold callEffectEvent; quiet_steps
  case storeChanged => unfold storeChanged; quiet_steps
  case setCaught => unfold setCaught; quiet_steps
  case ping => unfold pingSuspendedRoot; quiet_steps
  case retry => unfold resolveRetryWakeable; quiet_steps

/-- While a render is at work `flushSync` only calls its function. -/
theorem quiet_flushSync (atWork : overlaps context 6 = true) {x : React W α} (h : Quiet f context x) : Quiet f context (flushSync P x) := by
  have now : Quiet f context (flushSyncWorkNow P) := fun s r s' p hf hc e => by
    unfold flushSyncWorkNow at e
    rw [run_bind, run_get] at e
    simp only [hc, atWork, Bool.not_true, Bool.false_eq_true, ite_false] at e
    cases e; exact ⟨.refl calm_leaves f _, hf, hc⟩
  unfold flushSync withPriority; quiet_steps [now, h]

/-- **When what a page says is made of such calls, all its functions leave the tree alone,** however deep they call each other. -/
theorem quiet_page {says : Page W → (f : Nat) → List Val → React W Val} {report : Report → Val → React W Unit} (h : ∀ P, QuietPage P f context → ∀ g args, Quiet f context (says P g args)) :
    ∀ calls, QuietPage (pageOf says report calls) f context := fun calls => by
  induction calls with
  | zero => intro v args; unfold Page.callVal pageOf; quiet_steps
  | succ calls ih =>
    intro v args
    unfold Page.callVal pageOf
    quiet_steps [quiet_made ih, h _ ih]

theorem QuietPage.calm (h : QuietPage P f context) (v : Val) : CalmIn Calm P f v context := fun _ _ _ _ p hf hc e => h v _ _ _ _ p hf hc e

/-- **So each component of it is calm.** That's what `begun` asks for. -/
theorem calm_page {says : Page W → (f : Nat) → List Val → React W Val} {report : Report → Val → React W Unit} (h : ∀ P, QuietPage P f context → ∀ g args, Quiet f context (says P g args)) (calls : Nat)
    (v : Val) : CalmIn Calm (pageOf says report calls) f v context := (quiet_page h calls).calm v

theorem CalmIn.mono {R R' : FiberNode → FiberNode → Prop} {v : Val} (h : ∀ v w, R v w → R' v w) (calm : CalmIn R P f v context) : CalmIn R' P f v context := fun s args r s' p hf hc e =>
  let ⟨still, last⟩ := calm s args r s' p hf hc e
  ⟨⟨still.size, fun n w hw => let ⟨w', hw', a, b, c, d, e⟩ := still.same n w hw; ⟨w', hw', a, b, c, d, fun ne => h _ _ (e ne)⟩⟩, last⟩

/-! ## An example -/

/-- A page with one component: `() => useState(null)[0]` -/
private def one : Page Unit := pageOf (fun P _ _ => do return (← useState P .null).1) (fun _ _ => return) 1

example (f : Nat) (v : Val) (context : Nat) : CalmIn Calm one f v context := calm_page (fun P h _ _ => by quiet_steps [quiet_useState h]) 1 v

/-- Two fibers that don't have each other: the alternate of 0 is 1, but that one is for another part of the page. An update waits for the component in 0. -/
private def unpaired : Store Unit := {
  page := (), currentlyRenderingFiber := some 0, executionContext := 2, dispatcher := .onUpdate
  fibers := #[{ alternate := some 1 }, { hooks := [{ queue := some 0 }] }]
  queues := #[{ lastRenderedReducer := some .basic, pending := [{ lane := 32, action := .null }] }] }

/-- The component writes that update into the other part. So `CalmIn` has to ask that the fibers are paired. -/
example : ∃ r s' w, Gives (one.callVal (.obj 0 .function) []) unpaired r s' ∧ s'.fibers[1]? = some w ∧ (w.hooks.map (·.baseQueue.length)) = [1] := ⟨_, _, _, rfl, rfl, rfl⟩

end ReactDom.Client.Tree
