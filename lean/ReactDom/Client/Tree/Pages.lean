import ReactDom.Client.Tree.Complete
import ReactDom.Client.Tree.Tags

/-!
# For every page

Of the functions of a page nothing is known but this: while a component renders, it leaves the tree alone (`CalmIn`). It can call hooks and set states, and that changes lanes. Then whatever
`beginWork` and `completeWork` do with a component, the root, an element, a text or a fragment (the tags 0, 3, 5, 6 and 7) is what a render needs: **`begun`** and **`completed`**. These are the two
conditions of `Works.built`. So for a page that has only such fibers a render makes a tree of a tree.

- `Brings I x J`: from `I` on `x` leads to `J`, when it comes to its end. So one goes through a function of React step by step, and doesn't have to know what comes out.
- `children_known`: when React has compared some children, each of them was described. So `fatesOf` says what has become of it.

Another kind of fiber needs a case in `look_still`, and one in `completed`. Where more is to be known of it than its tag, it has a theorem of its own, which ends with `known_begun`.
-/

namespace ReactDom.Client.Tree

variable {R : FiberNode → FiberNode → Prop} {W : Type}

/-! ## What a program leads to -/

section
variable {α β : Type} {I : Store W → Prop} {J : α → Store W → Prop} {K : β → Store W → Prop}

/-- From `I` on `x` leads to `J`, when it comes to its end. -/
def Brings (I : Store W → Prop) (x : React W α) (J : α → Store W → Prop) : Prop := ∀ s a s', I s → Gives x s a s' → J a s'

theorem Brings.pure {a : α} (h : ∀ s, I s → J a s) : Brings I (pure a : React W α) J := fun _ _ _ i e => by cases e; exact h _ i
theorem Brings.bind {x : React W α} {g : α → React W β} (h : Brings I x J) (h' : ∀ a, Brings (J a) (g a) K) : Brings I (x >>= g) K := fun s b s'' i e => by
  obtain ⟨a, s', hx, hg⟩ := gives_bind.1 e
  exact h' a _ _ _ (h _ _ _ i hx) hg
theorem Brings.reads {x : React W α} (h : ∀ s a s', Gives x s a s' → s' = s) : Brings I x fun _ => I := fun s a s' i e => by rw [h s a s' e]; exact i
theorem Brings.never {x : React W α} (h : ∀ s a s', ¬ Gives x s a s') : Brings I x J := fun s a s' _ e => (h s a s' e).elim
theorem Brings.modify {J : Store W → Prop} {g : Store W → Store W} (h : ∀ s, I s → J (g s)) : Brings I (modify g : React W Unit) fun _ => J := fun s _ _ i e => by cases e; exact h s i
theorem Brings.mono {J' : α → Store W → Prop} {x : React W α} (h : Brings I x J) (h' : ∀ a s, J a s → J' a s) : Brings I x J' := fun s a s' i e => h' _ _ (h s a s' i e)

theorem reads_get (s : Store W) (a s' : Store W) (h : Gives (get : React W (Store W)) s a s') : s' = s := by cases h; rfl
theorem reads_lift (o : Option α) (s : Store W) (a : α) (s' : Store W) (h : Gives (liftM o : React W α) s a s') : s' = s := by cases o <;> cases h; rfl
theorem reads_read (f : Nat) (s : Store W) (w : FiberNode) (s' : Store W) (h : Gives (read f) s w s') : s' = s := by
  obtain ⟨_, _, h₁, h₂⟩ := gives_bind.1 h
  cases reads_get _ _ _ h₁; exact reads_lift _ _ _ _ h₂
theorem reads_queue (q : Nat) (s : Store W) (a : Queue) (s' : Store W) (h : Gives (readQueue q) s a s') : s' = s := by
  obtain ⟨_, _, h₁, h₂⟩ := gives_bind.1 h
  cases reads_get _ _ _ h₁; exact reads_lift _ _ _ _ h₂
theorem never_stops (s : Store W) (a : α) (s' : Store W) : ¬ Gives (stops : React W α) s a s' := fun h => nomatch h
theorem never_throws (code : Nat) (s : Store W) (a : α) (s' : Store W) : ¬ Gives (throwReactError code : React W α) s a s' := fun h => by
  obtain ⟨_, _, -, h⟩ := gives_bind.1 h; cases h

theorem reads_context (c : Nat) (s : Store W) (b : Bool) (s' : Store W) (h : Gives (checkIfContextChanged c) s b s') : s' = s := by
  obtain ⟨_, _, h₁, h₂⟩ := gives_bind.1 h
  cases reads_read _ _ _ _ h₁
  split at h₂ <;> cases h₂; rfl
theorem reads_asks (c : Nat) (s : Store W) (b : Bool) (s' : Store W) (h : Gives (checkScheduledUpdateOrContext c) s b s') : s' = s := by
  obtain ⟨_, _, h₁, h₂⟩ := gives_bind.1 h
  cases reads_read _ _ _ _ h₁
  obtain ⟨_, _, h₁, h₂⟩ := gives_bind.1 h₂
  cases reads_get _ _ _ h₁
  split at h₂
  · cases h₂; rfl
  · exact reads_context _ _ _ _ h₂

end

/-! ## What a component may do -/

/-- While the component in `f` renders, its function `v` leaves the tree alone: no links change, and of other fibers only what `R` says, such as their lanes, when it sets a state. `context` is
`executionContext`: while a render is at work (2), `flushSync` doesn't make another tree. That holds in a store in which the two fibers of each part have each other, since a hook writes into the other
fiber of its component. `Calls.lean` shows it for the pages that `pageOf` makes. -/
def CalmIn (R : FiberNode → FiberNode → Prop) (P : Page W) (f : Nat) (v : Val) (context : Nat) : Prop :=
  ∀ (s : Store W) (args : List Val) (r : Val) (s' : Store W), Paired s.fibers → s.currentlyRenderingFiber = some f → s.executionContext = context → Gives (P.callVal v args) s r s' →
    Still R f s.fibers s'.fibers ∧ s'.currentlyRenderingFiber = some f ∧ s'.executionContext = context

/-- How it goes on with these five tags: with children, or with what is there, when something is there, or with nothing. -/
def _root_.ReactDom.Client.Next.Goes (current : Option Nat) : Next → Prop
  | .children _ | .fiber none => True
  | .bailout => current.isSome = true
  | _ => False

section
variable {P : Page W} {f : Nat} {fs : Array FiberNode} {current : Option Nat} {context : Nat}

/-- Between two steps of the beginning of `f`, which began with the fibers `fs` -/
def Near (R : FiberNode → FiberNode → Prop) (f : Nat) (fs : Array FiberNode) (context : Nat) (s : Store W) : Prop := Still R f fs s.fibers ∧ s.executionContext = context
/-- And while its component runs -/
def Running (R : FiberNode → FiberNode → Prop) (f : Nat) (fs : Array FiberNode) (context : Nat) (s : Store W) : Prop := Near R f fs context s ∧ s.currentlyRenderingFiber = some f
/-- And when it's known what is in it -/
def Known (R : FiberNode → FiberNode → Prop) (f : Nat) (fs : Array FiberNode) (context : Nat) (current : Option Nat) (next : Next) (s : Store W) : Prop := Near R f fs context s ∧ next.Goes current

theorem near_write (l : Leaves R) {g : Nat} {change : FiberNode → FiberNode} (part : partOf fs g = partOf fs f) (links : ∀ w, (change w).links = w.links) (grows : ∀ w, Grows w (change w))
    (keeps : (g = f ∧ ∀ w, Remains w (change w)) ∨ ∀ w, (change w).shown = w.shown :=
      by first | exact .inl ⟨rfl, fun _ => ⟨⟨rfl, rfl, rfl, rfl, .inl rfl⟩, fun _ _ => rfl⟩⟩ | exact .inr fun _ => rfl) :
    Brings (W := W) (Near R f fs context) (write g change) fun _ => Near R f fs context := .modify fun _ i => ⟨i.1.change l part links grows (keeps.imp_left fun k => ⟨k.1, fun w _ => k.2 w⟩), i.2⟩
theorem running_write (l : Leaves R) {g : Nat} {change : FiberNode → FiberNode} (part : partOf fs g = partOf fs f) (links : ∀ w, (change w).links = w.links) (grows : ∀ w, Grows w (change w))
    (keeps : (g = f ∧ ∀ w, Remains w (change w)) ∨ ∀ w, (change w).shown = w.shown :=
      by first | exact .inl ⟨rfl, fun _ => ⟨⟨rfl, rfl, rfl, rfl, .inl rfl⟩, fun _ _ => rfl⟩⟩ | exact .inr fun _ => rfl) :
    Brings (W := W) (Running R f fs context) (write g change) fun _ => Running R f fs context :=
      .modify fun _ i => ⟨⟨i.1.1.change l part links grows (keeps.imp_left fun k => ⟨k.1, fun w _ => k.2 w⟩), i.1.2⟩, i.2⟩
theorem running_calls (l : Leaves R) {v : Val} (p : Paired fs) (calm : CalmIn R P f v context) (args : List Val) : Brings (Running R f fs context)
    (P.callVal v args) fun _ => Running R f fs context := fun s r s' i h =>
  let ⟨a, b, c⟩ := calm s args r s' (i.1.1.parts.2 p) i.2 i.1.2 h
  ⟨⟨i.1.1.trans l a, c⟩, b⟩

/-- What a component leaves alone that runs more than once, line 4673 -/
theorem again_still (l : Leaves R) (p : Paired fs) {component : Val} (calm : CalmIn R P f component context) (args : List Val) : ∀ rounds : Nat,
    Brings (Running R f fs context) (renderWithHooksAgain P f component args rounds) fun _ => Running R f fs context
  | 0 => .bind (J := fun _ => Running R f fs context) (.modify fun _ i => i) fun _ => .never (never_throws _)
  | rounds + 1 => by
    unfold renderWithHooksAgain
    refine .bind (J := fun _ => Running R f fs context) (.modify fun _ i => i) fun _ => .bind (running_write l rfl (fun _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩) fun _ => .bind
        (running_calls l p calm _) fun _ =>
      .bind (.reads reads_get) fun _ => ?_
    split
    · exact again_still l p calm args rounds
    · exact .pure fun _ i => i

theorem finish_still (current : Option Nat) : Brings (W := W) (Running R f fs context) (finishRenderingHooks current) fun _ => Near R f fs context := by
  have rest : ∀ more : Bool, Brings (W := W) (Running R f fs context) (do
      modify ({ · with dispatcher := .contextOnly, renderLanes := 0, currentlyRenderingFiber := none, currentHook := none, workInProgressHook := none, didScheduleRenderPhaseUpdate := false })
      if more then throwReactError 300
      if let some c := current then
        if !(← get).didReceiveUpdate then if ← checkIfContextChanged c then modify ({ · with didReceiveUpdate := true })) fun _ => Near R f fs context := fun more => by
    have last : Brings (W := W) (Near R f fs context) (do
        if let some c := current then
          if !(← get).didReceiveUpdate then if ← checkIfContextChanged c then modify ({ · with didReceiveUpdate := true })) fun _ => Near R f fs context := by
      split
      · refine .bind (.reads reads_get) fun _ => ?_
        split
        · refine .bind (.reads (reads_context _)) fun _ => ?_
          split
          · exact .modify fun _ i => i
          · exact .pure fun _ i => i
        · exact .pure fun _ i => i
      · exact .pure fun _ i => i
    refine .bind (J := fun _ => Near R f fs context) (.modify fun _ i => i.1) fun _ => ?_
    dsimp only
    split
    · exact .bind (J := fun _ => Near R f fs context) (.never (never_throws _)) fun _ => last
    · exact last
  unfold finishRenderingHooks
  cases current with
  | none => exact .bind (.reads reads_get) fun _ => rest false
  | some c =>
    refine .bind (.reads reads_get) fun s => ?_
    dsimp only
    split
    · exact .bind (.reads (reads_read _)) fun _ => rest _
    · exact rest false

/-- **What React does with a component leaves the tree alone**, when that's so for the component. -/
theorem component_still (l : Leaves R) (p : Paired fs) {component : Val} (calm : CalmIn R P f component context) (other : ∀ c, current = some c → partOf fs c = partOf fs f) (props : Val) :
    Brings (Near R f fs context) (updateFunctionComponent P current f component props) (Known R f fs context current) := by
  have last : ∀ v, Brings (W := W) (Near R f fs context) (do addFlags f 1; return .children v) (Known R f fs context current) := fun v =>
    .bind (near_write l rfl (fun _ => rfl) fun _ => ⟨rfl, overlaps_more (by decide), rfl⟩) fun _ => .pure fun _ i => ⟨i, trivial⟩
  have runs : Brings (Near R f fs context) (renderWithHooks P current f component [props, .undefined]) fun _ => Near R f fs context := by
    have rest : ∀ had : Bool, Brings (Near R f fs context) (do
        write f ({ · with hooks := [], updateQueue := none, lanes := 0 })
        modify fun s => { s with renderLanes := s.entangledRenderLanes, currentlyRenderingFiber := some f, dispatcher := if had then .onUpdate else .onMount }
        let mut value ← P.callVal component [props, .undefined]
        if (← get).didScheduleRenderPhaseUpdateDuringThisPass then value ← renderWithHooksAgain P f component [props, .undefined] 25
        finishRenderingHooks current
        return value) fun _ => Near R f fs context := fun had => by
      refine .bind (near_write l rfl (fun _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩) fun _ => .bind (J := fun _ => Running R f fs context) (.modify fun _ i => ⟨i, rfl⟩) fun _ =>
        .bind (running_calls l p calm _) fun _ => .bind (.reads reads_get) fun _ => ?_
      split
      · exact .bind (again_still l p calm _ _) fun _ => .bind (finish_still current) fun _ => .pure fun _ i => i
      · exact .bind (finish_still current) fun _ => .pure fun _ i => i
    unfold renderWithHooks
    cases current with
    | none => exact rest false
    | some c => exact .bind (.reads (reads_read _)) fun _ => rest _
  unfold updateFunctionComponent
  refine .bind (near_write l rfl (fun _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩) fun _ => .bind runs fun v => ?_
  cases current with
  | none => exact last v
  | some c =>
    refine .bind (.reads reads_get) fun _ => ?_
    split
    · unfold bailoutHooks
      refine .bind (.bind (.reads (reads_read _)) fun _ => .bind (near_write l rfl (fun _ => rfl) fun w => ⟨rfl, ?_, rfl⟩) fun _ => .bind (.reads reads_get) fun _ =>
        near_write l (other c rfl) (fun _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩) fun _ => .pure fun _ i => ⟨i, rfl⟩
      unfold overlaps minus
      rw [Nat.and_xor_distrib_right, Nat.and_assoc]
      simp
    · exact last v

/-- So it is for the root. -/
theorem root_still (l : Leaves R) (other : ∀ c, current = some c → partOf fs c = partOf fs f) : Brings (W := W) (Near R f fs context) (updateHostRoot current f) (Known R f fs context current) := by
  unfold updateHostRoot
  cases current with
  | none => exact .never (never_throws _)
  | some c =>
    have part := other c rfl
    have process : Brings (W := W) (Near R f fs context) (processUpdateQueue c f) fun _ => Near R f fs context := by
      unfold processUpdateQueue
      simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
      refine .bind (.reads (reads_queue 0)) fun _ => .bind (J := fun _ => Near R f fs context) (.modify fun _ i => i) fun _ => .bind
          (near_write l part (fun _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩) fun _ =>
        .bind (near_write l rfl (fun _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩) fun _ => .bind (.reads (reads_read _)) fun _ => .bind (.reads reads_get) fun _ => ?_
      split
      · exact near_write l rfl (fun _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩
      · exact .never never_stops
    exact .bind (.reads (reads_read _)) fun _ => .bind process fun _ => .bind (.reads (reads_read _)) fun _ => .pure fun _ i => ⟨i, by split <;> trivial⟩

/-- Nothing is said of refs yet. -/
theorem ref_still (current : Option Nat) : Brings (W := W) (Near R f fs context) (markRef current f) fun _ => Near R f fs context := by
  unfold markRef
  refine .bind (.reads (reads_read _)) fun _ => ?_
  split
  · exact .pure fun _ i => i
  · exact .never never_stops

/-- And for an element -/
theorem element_still (l : Leaves R) (current : Option Nat) : Brings (W := W) (Near R f fs context) (updateHostComponent current f) (Known R f fs context current) := by
  have rest : ∀ (isText wasText : Bool) (v : Val), Brings (W := W) (Near R f fs context) (do
      if wasText && !isText then addFlags f 32
      markRef current f
      return .children v : React W Next) (Known R f fs context current) := fun isText wasText v => by
    split
    · exact .bind (near_write l rfl (fun _ => rfl) fun _ => ⟨rfl, overlaps_more (by decide), rfl⟩) fun _ => .bind (ref_still current) fun _ => .pure fun _ i => ⟨i, trivial⟩
    · exact .bind (ref_still current) fun _ => .pure fun _ i => ⟨i, trivial⟩
  unfold updateHostComponent
  refine .bind (.reads (reads_read _)) fun w => ?_
  cases current with
  | none => exact rest (shouldSetTextContent w.pendingProps) false _
  | some c => exact .bind (.reads (reads_read _)) fun v => rest (shouldSetTextContent w.pendingProps) (shouldSetTextContent v.memoizedProps) _

/-- The first half of `beginWork` comes to its end in two ways: the fiber is skipped, or React looks into it. -/
theorem look_cases {s s₁ : Store W} {w : FiberNode} {next : Next} (p : Paired s.fibers) (hw : s.fibers[f]? = some w) (tag : w.tag ∉ [10, 13, 22, 31])
    (h : Gives (look P w.alternate f) s next s₁) : (next = .bailout ∧ s₁ = { s with didReceiveUpdate := false } ∧ w.alternate.isSome = true) ∨
      ∃ received, Enters s w received ∧ Gives (updateFiber P w.alternate f) (entered s f received) next s₁ := by
  have enters : ∀ {received}, Enters s w received → ∃ received, Enters s w received ∧ Gives (updateFiber P w.alternate f) (entered s f received) next s₁ := fun {received} e =>
    ⟨received, e, by unfold Gives at *; rw [← look_enters P hw e]; exact h⟩
  cases ha : w.alternate with
  | none => rw [← ha]; exact .inr (enters (.new ha))
  | some c =>
    obtain ⟨v, hv⟩ : ∃ v, s.fibers[c]? = some v := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt (p f c ((alternateOf_some hw).trans ha)).2)⟩
    rw [← ha]
    by_cases props : isEqual v.memoizedProps w.pendingProps = true
    · obtain ⟨waits, asks⟩ : ∃ waits, Gives (checkScheduledUpdateOrContext c) s waits s := by
        have h := h
        unfold look at h
        rw [gives_then (gives_read hw), ha] at h
        simp only at h
        rw [gives_then (gives_read hv)] at h
        simp only [props, Bool.not_true, Bool.false_eq_true, ite_false] at h
        obtain ⟨waits, s', asks, -⟩ := gives_bind.1 h
        cases reads_asks _ _ _ _ asks
        exact ⟨waits, asks⟩
      by_cases has : waits = true ∨ overlaps w.flags 128 = true
      · exact .inr (enters (.asked ha hv props asks has))
      · simp only [not_or, Bool.not_eq_true] at has
        obtain ⟨rfl, no⟩ := has
        obtain ⟨rfl, rfl⟩ := gives_unique (look_skips P hw ha hv props asks no tag) h
        exact .inl ⟨rfl, rfl, by rw [ha]; rfl⟩
    · exact .inr (enters (.changed ha hv (by simpa using props)))

/-- So for every page, up to where React compares the children, the tree is as it was. -/
theorem look_still (l : Leaves R) {s s₁ : Store W} {w : FiberNode} {next : Next} (p : Paired s.fibers) (hw : s.fibers[f]? = some w) (tag : w.tag ∈ [0, 3, 5, 6, 7])
    (calm : w.tag = 0 → CalmIn R P f w.type s.executionContext) (h : Gives (look P w.alternate f) s next s₁) : Known R f s.fibers s.executionContext w.alternate next s₁ := by
  have other : ∀ c, w.alternate = some c → partOf s.fibers c = partOf s.fibers f := fun c e => p.other ((alternateOf_some hw).trans e)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at tag
  rcases look_cases p hw (by rcases tag with e | e | e | e | e <;> rw [e] <;> decide) h with ⟨rfl, rfl, is⟩ | ⟨received, e, h⟩
  · exact ⟨⟨.refl l _ _, rfl⟩, is⟩
  · have start : Near R f s.fibers s.executionContext (entered s f received) := ⟨entered_still l s f received, rfl⟩
    unfold updateFiber at h
    rw [gives_then (gives_read (entered_at hw received))] at h
    rcases tag with e | e | e | e | e <;> simp only [e] at h
    · exact component_still l p (calm e) other _ _ _ _ start h
    · exact root_still l other _ _ _ start h
    · exact element_still l _ _ _ _ start h
    · cases h; exact ⟨start, trivial⟩
    · obtain ⟨_, s', h₁, h₂⟩ := gives_bind.1 h
      cases h₂
      exact ⟨ref_still _ _ _ _ start h₁, trivial⟩

end

/-! ## Children that React can compare -/

section
variable {P : Page W} {α β : Type} {c c' : Prop}

/-- `x` comes to its end only when this is so. -/
def Needs (x : React W α) (c : Prop) : Prop := ∀ s a s', Gives x s a s' → c

theorem Needs.both {x : React W α} {g : α → React W β} (h : Needs x c) (h' : ∀ a, Needs (g a) c') : Needs (x >>= g) (c ∧ c') := fun _ _ _ e =>
  let ⟨_, _, hx, hg⟩ := gives_bind.1 e
  ⟨h _ _ _ hx, h' _ _ _ _ hg⟩
theorem Needs.behind {x : React W α} {g : α → React W β} (h : ∀ a, Needs (g a) c) : Needs (x >>= g) c := fun _ _ _ e =>
  let ⟨_, _, _, hg⟩ := gives_bind.1 e
  h _ _ _ _ hg
theorem Needs.imp {x : React W α} (h : Needs x c) (h' : c → c') : Needs x c' := fun s a s' e => h' (h s a s' e)

/-- Whether something is known of each of these children. A context isn't one, and nothing that React has to wait for. -/
def Forms (items : List Val) : Prop := (items.mapM formOf).isSome = true

theorem needs_form {child : Val} {k : Option Form → React W α} : Needs ((liftM (formOf child) : React W (Option Form)) >>= k) ((formOf child).isSome = true) := fun s a s' h => by
  unfold Gives at h; rw [run_formOf] at h
  cases hf : formOf child with
  | none => rw [hf] at h; cases h
  | some form => rfl

theorem forms_cons {child : Val} {rest : List Val} (h : (formOf child).isSome = true ∧ Forms rest) : Forms (child :: rest) := by
  obtain ⟨h, h'⟩ := h
  unfold Forms at *
  rw [List.mapM_cons]
  cases hf : formOf child with
  | none => rw [hf] at h; cases h
  | some _ => cases hr : rest.mapM formOf with
    | none => rw [hr] at h'; cases h'
    | some _ => rfl

theorem create_needs (tracks : Bool) (r : Nat) : ∀ (items : List Val) (index last : Nat) (previous first : Option Nat), Needs (W := W) (createRemaining tracks r items index last previous first)
    (Forms items)
  | [], _, _, _, _ => fun _ _ _ _ => rfl
  | child :: rest, index, last, previous, first => by
    unfold createRemaining
    refine (Needs.both needs_form fun new => ?_).imp forms_cons
    cases new with
    | none => exact create_needs tracks r rest _ _ _ _
    | some new => exact .behind fun _ => .behind fun _ => create_needs tracks r rest _ _ _ _

theorem update_needs (tracks : Bool) (r : Nat) : ∀ (items : List Val) (map : List ((Nat ⊕ Units) × Nat)) (index last : Nat) (previous first : Option Nat),
    Needs (W := W) (updateRemaining tracks r items map index last previous first) (Forms items)
  | [], _, _, _, _, _ => fun _ _ _ _ => rfl
  | child :: rest, map, index, last, previous, first => by
    unfold updateRemaining
    refine (Needs.both needs_form fun new => ?_).imp forms_cons
    cases new with
    | none => exact update_needs tracks r rest _ _ _ _ _
    | some new =>
      refine .behind fun w => ?_
      dsimp only
      split
      · exact .behind fun _ => .behind fun _ => .behind fun _ => .behind fun _ => update_needs _ r rest _ _ _ _ _
      · exact .behind fun _ => .behind fun _ => .behind fun _ => update_needs _ r rest _ _ _ _ _

theorem array_needs (tracks : Bool) (r : Nat) : ∀ (items : List Val) (index last : Nat) (old previous first : Option Nat),
    Needs (W := W) (reconcileChildrenArray tracks r items index last old previous first) (Forms items)
  | [], _, _, _, _, _ => fun _ _ _ _ => rfl
  | child :: rest, index, last, none, previous, first => by unfold reconcileChildrenArray; exact create_needs tracks r _ _ _ _ _
  | child :: rest, index, last, some o, previous, first => by
    have slot : ∀ old, Needs (W := W) (updateSlot r old child) ((formOf child).isSome = true) := fun old => by
      unfold updateSlot
      cases old with
      | none => exact needs_form
      | some o => exact .behind fun _ => needs_form
    unfold reconcileChildrenArray
    refine .behind fun v => ?_
    dsimp only
    intro s a s' h
    obtain ⟨new, s₁, h₁, h⟩ := gives_bind.1 h
    have here := slot _ _ _ _ h₁
    cases new with
    | none => exact (Needs.behind fun _ => .behind fun _ => update_needs tracks r (child :: rest) _ _ _ _ _) _ _ _ h
    | some new =>
      refine forms_cons ⟨here, ?_⟩
      dsimp only at h
      revert h
      refine (?_ : Needs _ _) _ _ _
      have last : ∀ next, Needs (W := W) (do
          let last ← placeChild tracks new last index
          reconcileChildrenArray tracks r rest (index + 1) last next (some new)
              (← chain previous first new)) (Forms rest) := fun next => .behind fun _ => .behind fun _ => array_needs tracks r rest _ _ _ _ _
      split
      · refine .behind fun _ => ?_
        split
        · exact .behind fun _ => last _
        · exact last _
      · exact last _

/-- As long as nothing is said of a context, of a promise and of something lazy as a child, what React compares is the child itself, and at the top what is in it. -/
theorem unwrap_back {r room : Nat} {isTop : Bool} {v v' : Val} {s s' : Store W} (h : Gives (unwrap P r isTop (room + 1) v) s v' s') : v' = if isTop then contentIn v else v := by
  unfold unwrap at h
  have step : ∀ {x : Val}, Gives (match x with
      | .obj _ .context => do unwrap P r isTop room (← readContextDuringReconciliation r x)
      | .obj _ .promise | .obj _ (.lazy _) => do unwrap P r isTop room (← unwrapChild P x)
      | _ => return x) s v' s' → v' = x := fun {x} h => by
    split at h
    · obtain ⟨_, _, h, -⟩ := gives_bind.1 h; exact (never_stops _ _ _ h).elim
    · obtain ⟨_, _, h, -⟩ := gives_bind.1 h; exact (never_stops _ _ _ h).elim
    · obtain ⟨_, _, h, -⟩ := gives_bind.1 h; exact (never_stops _ _ _ h).elim
    · cases h; rfl
  rw [step h]
  cases isTop with
  | false => rfl
  | true => unfold contentIn; split <;> split <;> simp_all

theorem unwrap_all {r room : Nat} : ∀ {items vs : List Val} {s s' : Store W}, Gives (items.mapM (unwrap P r false (room + 1))) s vs s' → vs = items
  | [], _, _, _, h => by cases h; rfl
  | v :: items, _, _, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v', _, h₁, h⟩ := gives_bind.1 h
    obtain ⟨vs, _, h₂, h⟩ := gives_bind.1 h
    cases h
    rw [unwrap_back h₁, unwrap_all h₂]; rfl

/-- **When React has compared the children of a fiber, each of them is described.** So `fatesOf` says what has become of it. -/
theorem children_known (current : Option Nat) (f : Nat) (v : Val) (tracks : Bool) (olds : List Old) : Needs (reconcileChildren P current f v) ((fatesOf tracks olds (contentIn v)).isSome = true) := by
  have known : ∀ (tracks' : Bool) (first : Option Nat), Needs (reconcileChildFibers P tracks' f first v) ((fatesOf tracks olds (contentIn v)).isSome = true) := fun tracks' first => by
    unfold reconcileChildFibers
    refine .behind fun _ => .behind fun s₀ => fun s a s' h => ?_
    dsimp only at h
    obtain ⟨v', _, h₁, h⟩ := gives_bind.1 h
    have := unwrap_back h₁
    rw [ite_eq_left rfl] at this; subst this
    unfold fatesOf
    split at h
    · next items e =>
      obtain ⟨vs, _, h₂, h⟩ := gives_bind.1 h
      cases unwrap_all h₂
      have := array_needs _ _ _ _ _ _ _ _ _ _ _ h
      unfold Forms at this
      rw [e]; simp only [Option.isSome_map]; exact this
    · next no =>
      have := needs_form _ _ _ h
      split
      · next n items e => exact (no n items e).elim
      · simp only [Option.isSome_map]; exact this
  unfold reconcileChildren
  cases current with
  | none => exact fun s a s' h => let ⟨_, _, h, _⟩ := gives_bind.1 h; known _ _ _ _ _ h
  | some c => exact .behind fun _ => fun s a s' h => let ⟨_, _, h, _⟩ := gives_bind.1 h; known _ _ _ _ _ h

end

/-! ## The two theorems -/

theorem read_gives {f : Nat} {s s' : Store W} {w : FiberNode} (h : Gives (read f) s w s') : s.fibers[f]? = some w ∧ s' = s := by
  obtain ⟨_, _, h₁, h₂⟩ := gives_bind.1 h
  cases reads_get _ _ _ h₁; cases h₁
  refine ⟨?_, reads_lift _ _ _ _ h₂⟩
  cases e : s.fibers[f]? with
  | none => rw [e] at h₂; cases h₂
  | some _ => rw [e] at h₂; cases h₂; rfl

/-- When it's known how it goes on with a fiber (`Known`), the rest is the same for all kinds. -/
theorem known_begun (l : Leaves R) {P : Page W} {s s₁ s' : Store W} {f : Nat} {w : FiberNode} {was : Row} {child : Option Nat} {next : Next} (p : Paired s.fibers) (hw : s.fibers[f]? = some w)
    (ready : Ready s.fibers f was) (nodup : (partOf s.fibers f :: was.parts s.fibers).Nodup) (looks : Gives (look P w.alternate f) { s with workInProgress := some f } next s₁)
    (known : Known R f s.fibers s.executionContext w.alternate next s₁) (h : Gives (beginFiber P f) s child s') :
    Begun R s.fibers f was child s'.fibers ∧ s'.executionContext = s.executionContext := by
  have whole := h
  unfold Gives at h; rw [beginFiber_is P hw] at h
  obtain ⟨_, _, looks', h⟩ := gives_bind.1 h
  obtain ⟨e, e'⟩ := gives_unique looks looks'
  rw [e, e'] at h
  obtain ⟨⟨still, same⟩, goes⟩ := known
  obtain ⟨child', s₂, enters, -⟩ := gives_bind.1 h
  obtain ⟨w₁, hw₁, -, -, -, alt, -⟩ := Still.link still hw
  have part := Still.parts still
  have row := Still.row still was
  obtain ⟨olds, line, tops, b⟩ := before_of (part.2 p) hw₁ (Still.stands still ready.here.2) (by rw [part.1, row]; exact nodup)
  cases next with
  | anew v => exact goes.elim
  | fiber n =>
    cases n with
    | some n => exact goes.elim
    | none =>
      obtain ⟨run, bg⟩ := begins_empty P l p hw ready looks still
      obtain ⟨rfl, rfl⟩ := gives_unique run whole
      exact ⟨bg, same⟩
  | children v =>
    obtain ⟨_, _, compares, -⟩ := gives_bind.1 enters
    obtain ⟨made, says⟩ := Option.isSome_iff_exists.1 (children_known w.alternate f v w.alternate.isSome olds _ _ _ compares)
    obtain ⟨_, _, run, bg, -⟩ := begins_children P l p hw ready nodup looks still hw₁ line tops b says
    obtain ⟨rfl, rfl⟩ := gives_unique run whole
    exact ⟨bg, same⟩
  | bailout =>
    obtain ⟨c, other⟩ := Option.isSome_iff_exists.1 goes
    obtain ⟨v₁, hv₁⟩ : ∃ v, s₁.fibers[c]? = some v := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt (part.2 p f c ((alternateOf_some hw₁).trans (alt.trans other))).2)⟩
    cases busy : overlaps w₁.childLanes s₁.entangledRenderLanes with
    | true =>
      obtain ⟨_, _, run, bg, -⟩ := begins_copies P l p hw ready nodup looks still hw₁ other hv₁ busy line tops b
      obtain ⟨rfl, rfl⟩ := gives_unique run whole
      exact ⟨bg, same⟩
    | false =>
      obtain ⟨_, run, bg, -⟩ := begins_skipped P l p hw ready looks still hw₁ other hv₁ busy
      obtain ⟨rfl, rfl⟩ := gives_unique run whole
      exact ⟨bg, same⟩

/-- spec 031 FR9: **whatever `beginWork` does with a component, the root, an element, a text or a fragment is what a render needs** (`Begun`), for every page whose components leave the tree alone
while they render. -/
theorem begun (l : Leaves R) {P : Page W} {s s' : Store W} {f : Nat} {w : FiberNode} {was : Row} {child : Option Nat} (p : Paired s.fibers) (hw : s.fibers[f]? = some w) (ready : Ready s.fibers f was)
    (nodup : (partOf s.fibers f :: was.parts s.fibers).Nodup) (tag : w.tag ∈ [0, 3, 5, 6, 7]) (calm : w.tag = 0 → CalmIn R P f w.type s.executionContext) (h : Gives (beginFiber P f) s child s') :
    Begun R s.fibers f was child s'.fibers ∧ s'.executionContext = s.executionContext := by
  have whole := h
  unfold Gives at h; rw [beginFiber_is P hw] at h
  obtain ⟨_, _, looks, -⟩ := gives_bind.1 h
  exact known_begun l p hw ready nodup looks (look_still l (s := { s with workInProgress := some f }) p hw tag calm looks) whole

theorem reads_nodes : ∀ (room : Nat) (first : Option Nat) (s : Store W) (ns : List Nat) (s' : Store W), Gives (hostNodes room first) s ns s' → s' = s
  | room, none, _, _, _, h => by cases room <;> (cases h; rfl)
  | 0, some _, _, _, _, h => (never_stops _ _ _ h).elim
  | room + 1, some f, s, ns, s', h => by
    unfold hostNodes at h
    obtain ⟨w, _, h₁, h⟩ := gives_bind.1 h
    cases (read_gives h₁).2
    split at h
    · obtain ⟨_, _, h₁, h⟩ := gives_bind.1 h
      obtain ⟨_, _, h₀, h₁⟩ := gives_bind.1 h₁
      cases reads_lift _ _ _ _ h₀; cases h₁
      obtain ⟨_, _, h₁, h⟩ := gives_bind.1 h
      cases reads_nodes room _ _ _ _ h₁; cases h; rfl
    · obtain ⟨_, _, h₁, h⟩ := gives_bind.1 h
      cases reads_nodes room _ _ _ _ h₁
      obtain ⟨_, _, h₁, h⟩ := gives_bind.1 h
      cases reads_nodes room _ _ _ _ h₁; cases h; rfl

/-- spec 031 FR9: **whatever `completeWork` does with one of these, or with a component in `memo` (15), is what a render needs, too** (`Completed`). -/
theorem completed (l : Leaves R) {s s' : Store W} {f : Nat} {w : FiberNode} {inside : Row} (p : Paired s.fibers) (hw : s.fibers[f]? = some w) (tag : w.tag ∈ [0, 3, 5, 6, 7, 15])
    (child : w.child = inside.first) (st : Stands s.fibers inside) (nodup : (partOf s.fibers f :: inside.parts s.fibers).Nodup) (h : Completes f s s') :
    Completed R s.fibers f inside s'.fibers ∧ s'.executionContext = s.executionContext := by
  -- up to `bubbleProperties` only the fiber itself has changed
  let T : Store W → Prop := fun s₁ => TouchesOne s.fibers f w s₁.fibers ∧ s₁.executionContext = s.executionContext
  let E : Store W → Prop := fun s' => Completed R s.fibers f inside s'.fibers ∧ s'.executionContext = s.executionContext
  obtain ⟨-, h⟩ := h
  unfold completeFiber completeWork at h
  rw [gives_then (gives_modify _ _), gives_then (gives_read (by exact hw)), gives_then (gives_read (by exact hw))] at h
  have start : T { s with workInProgress := some f } := ⟨.refl hw, rfl⟩
  have last : Brings T (do bubbleProperties f; return none : React W (Option Nat)) fun _ => E := fun s₁ _ s' i h => by
    obtain ⟨fs', run, done⟩ := i.1.completed l hw child st nodup p
    obtain ⟨_, s₂, h₂, h⟩ := gives_bind.1 h
    obtain ⟨-, rfl⟩ := gives_unique run h₂
    cases h; exact ⟨done, i.2⟩
  have flag : ∀ n, overlaps n 16 = false → Brings T (addFlags f n) fun _ => T := fun n no =>
    .modify fun _ i => ⟨i.1.change (change := fun w => { w with flags := w.flags ||| n }) (fun _ => rfl) fun w => by show overlaps (w.flags ||| n) 16 = _; rw [overlaps_or, no, Bool.or_false], i.2⟩
  have mark : ∀ c, Brings T (markUpdate c f) fun _ => T := fun c => by
    unfold markUpdate
    refine .bind (.reads (reads_read _)) fun _ => .bind (.reads (reads_read _)) fun _ => ?_
    split
    · exact flag 4 (by decide)
    · exact .pure fun _ i => i
  -- a fiber that has its node, and another fiber beside it, doesn't get a new one
  have node : (if w.stateNode.isSome then w.alternate else none) = none → w.tag = 5 ∨ w.tag = 6 → ∀ props, Brings T (newNode f props) fun _ => T := fun no tag props =>
    .bind (.reads reads_get) fun _ => .bind (J := fun _ => T) (.modify fun _ i => i) fun _ => .bind (J := fun _ => T)
      (.modify fun _ i => ⟨i.1.change (change := fun w => { w with stateNode := some _ }) (fun _ => rfl) (fun _ => rfl) fun old has => (by
        rcases has with n | n
        · rw [n] at no; rw [show w.alternate = none from no] at old; cases old
        · rcases tag with e | e <;> rw [e] at n <;> simp at n), i.2⟩) fun _ => .pure fun _ i => i
  have asks : ∀ ops, Brings T (ask ops) fun _ => T := fun ops => .modify fun _ i => i
  have stays : ∀ (c : Nat), Brings T (do markUpdate c f; bubbleProperties f; return none : React W (Option Nat)) fun _ => E := fun c => .bind (mark c) fun _ => last
  simp only [List.mem_cons, List.not_mem_nil, or_false] at tag
  revert h
  refine (?_ : Brings T _ fun _ => E) _ _ _ start
  rcases tag with e | e | e | e | e | e <;> simp only [e]
  · exact last
  · cases w.alternate with
    | none => exact .bind (J := fun _ => T) (.never never_stops) fun _ => last
    | some c =>
      refine .bind (.reads (reads_read _)) fun _ => ?_
      split
      · exact .bind (flag 1024 (by decide)) fun _ => last
      · exact last
  · have no : Brings T (do stops; bubbleProperties f; return none : React W (Option Nat)) fun _ => E :=
      .bind (J := fun _ => T) (.never never_stops) fun _ => last
    cases w.type with
    | text tag => cases w.pendingProps with
      | obj n what => cases what with
        | object ps =>
          have rest (no : (if w.stateNode.isSome then w.alternate else none) = none) : Brings T (do
              let node ← newNode f (.obj n (.object ps))
              ask [.createElement node tag]
              ask ((← hostNodes (← get).nextFiber w.child).map (.append node))
              setNames (setInitialProperties (← get).names node tag (nodesOf ps))
              bubbleProperties f
              return none : React W (Option Nat)) fun _ => E :=
            .bind (node no (.inl e) _) fun _ => .bind (asks _) fun _ => .bind (.reads reads_get) fun _ => .bind (.reads (reads_nodes _ _)) fun _ => .bind (asks _) fun _ =>
              .bind (.reads reads_get) fun _ => .bind (J := fun _ => T) (.bind (.reads (reads_lift _)) fun _ => .bind (J := fun _ => T) (.modify fun _ i => i) fun _ => asks _) fun _ => last
          simp only
          split
          · refine .bind (J := fun _ => T) (.never never_stops) fun _ => ?_
            split
            · exact stays _
            · next no => exact rest no
          · split
            · exact stays _
            · next no => exact rest no
        | _ => exact no
      | _ => exact no
    | _ => exact no
  · cases w.pendingProps with
    | text t =>
      simp only
      split
      · exact stays _
      · next no => exact .bind (node no (.inr e) _) fun _ => .bind (asks _) fun _ => last
    | _ => exact .bind (J := fun _ => T) (.never never_stops) fun _ => last
  · exact last
  · exact last

/-! ## An example -/

/-- For fibers that are written out it can be looked up whether the two of each part have each other. -/
instance (fs : Array FiberNode) : Decidable (Paired fs) :=
  decidable_of_iff (∀ f, f < fs.size → ∀ a ∈ alternateOf fs f, a ≠ f ∧ alternateOf fs a = some f) ⟨fun h f a e => h f (alternateOf_lt e) a e, fun h f _ a e => h f a e⟩

/-- A page whose functions only return what they get -/
private def quiet : Page Unit := { call := fun _ args => return args.headD .null }
example (f : Nat) (v : Val) (context : Nat) : CalmIn (· = ·) quiet f v context := fun s args r s' _ here is h => by
  unfold Page.callVal at h
  split at h <;> cases h
  exact ⟨.refl same_leaves _ _, here, is⟩

/-- A page that takes away what is in the fiber 0. No page can do that, and a render wouldn't make a tree then. -/
private def breaks : Page Unit := { call := fun _ _ => do write 0 ({ · with child := none }); return .null }
example : ¬ CalmIn (· = ·) breaks 0 (.obj 0 .function) 2 := fun h => by
  have := (h { page := (), fibers := #[{ child := some 1 }], currentlyRenderingFiber := some 0, executionContext := 2 } [] .null _ (by decide) rfl rfl rfl).1.same 0 _ rfl
  obtain ⟨w', hw', links, -⟩ := this
  cases hw'; cases links

end ReactDom.Client.Tree
