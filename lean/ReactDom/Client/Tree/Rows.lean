import ReactDom.Client.React

/-!
# When fibers stand for a tree

React keeps a page in fibers that point at each other. Here is what these have to do with a tree, for fibers with any tag.

- **`Row`** is the shape: some fibers beside each other, each with a row in it. It has their numbers and nothing else. What is in a fiber now is always looked up in the store.
- **`Stands fs r`**: the fibers `fs` have this row. What is in a fiber is its `child`, and what is behind it is its `sibling`. **`Returns fs up r`**: and each one has the fiber around it as its
  `return_`. Who goes through fibers by their pointers needs the first one, and who goes up again needs both.
- **`partOf fs f`** is the part of the page that a fiber is for. React has at most two fibers for a part, each of them the `alternate` of the other one (`Paired`). A part keeps its name as long as
  it's there, whichever of its fibers is shown. So "this is still the same component" is an equation between two parts.
- **`Only R ps fs fs'`** is the frame rule: from `fs` to `fs'` only fibers of the parts `ps` have changed, and new ones have come. Everything else stands as it did (`Only.stands`), whatever it is.
  `R` says what may have become of a fiber that nobody was working on: nothing at all (`=`), or its lanes, since a component can set the state of another one while it renders (`Calm`). All the rest of
  it is as it was (`FiberNode.still`).
-/

namespace ReactDom.Client.Tree

/-! ## Rows -/

/-- Some fibers beside each other: the first one, the row that is in it, and the row behind it. -/
inductive Row where
  | nil
  | node (f : Nat) (inside behind : Row)
deriving DecidableEq, Repr

/-- The fiber at which it begins -/
def Row.first : Row → Option Nat
  | .nil => none
  | .node f _ _ => some f

/-- The fibers beside each other at the top -/
def Row.tops : Row → List Nat
  | .nil => []
  | .node f _ behind => f :: behind.tops

/-- All its fibers: each one before those that are in it, and these before the ones behind it -/
def Row.all : Row → List Nat
  | .nil => []
  | .node f inside behind => f :: (inside.all ++ behind.all)

/-- The row that is in the fiber `f` of a row -/
def Row.insideOf (f : Nat) : Row → Row
  | .nil => .nil
  | .node g inside behind => if g = f then inside else if f ∈ inside.all then inside.insideOf f else behind.insideOf f

theorem insideOf_node (f g : Nat) (inside behind : Row) : (Row.node g inside behind).insideOf f = if g = f then inside else if f ∈ inside.all then inside.insideOf f else behind.insideOf f := rfl

/-- These fibers have this row. -/
def Stands (fs : Array FiberNode) : Row → Prop
  | .nil => True
  | .node f inside behind => (∃ w, fs[f]? = some w ∧ w.child = inside.first ∧ w.sibling = behind.first) ∧ Stands fs inside ∧ Stands fs behind

/-- And each fiber of the row has the one around it as its `return_`. Around the whole row is `up`. -/
def Returns (fs : Array FiberNode) : (up : Option Nat) → Row → Prop
  | _, .nil => True
  | up, .node f inside behind => (∃ w, fs[f]? = some w ∧ w.return_ = up) ∧ Returns fs (some f) inside ∧ Returns fs up behind

/-- The same for all but the fibers at the top -/
def Inner (fs : Array FiberNode) : Row → Prop
  | .nil => True
  | .node f inside behind => Returns fs (some f) inside ∧ Inner fs behind

variable {fs fs' : Array FiberNode}

theorem lt_of_some {f : Nat} {w : FiberNode} (h : fs[f]? = some w) : f < fs.size := by grind

theorem Row.tops_all : ∀ r : Row, r.tops.Sublist r.all
  | .nil => .refl _
  | .node _ inside behind => (behind.tops_all.trans (List.sublist_append_right inside.all _)).cons_cons _

theorem Stands.here : ∀ {r : Row}, Stands fs r → ∀ f ∈ r.all, ∃ w, fs[f]? = some w
  | .node f inside behind, h, g, hg => by
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h.1.elim fun w hw => ⟨w, hw.1⟩
    · exact (List.mem_append.1 hg).elim (h.2.1.here g) (h.2.2.here g)

theorem Returns.inner : ∀ {up : Option Nat} {r : Row}, Returns fs up r → Inner fs r
  | _, .nil, _ => trivial
  | _, .node _ _ _, h => ⟨h.2.1, h.2.2.inner⟩

/-- What isn't in a row can change, and the row stays. -/
theorem Stands.keep : ∀ {r : Row}, Stands fs r →
    (∀ f ∈ r.all, ∀ w, fs[f]? = some w → ∃ w', fs'[f]? = some w' ∧ w'.child = w.child ∧ w'.sibling = w.sibling) → Stands fs' r
  | .nil, _, _ => trivial
  | .node f inside behind, ⟨⟨w, hw, hc, hs⟩, hi, hb⟩, same => by
    obtain ⟨w', hw', c, s⟩ := same f List.mem_cons_self w hw
    exact ⟨⟨w', hw', c.trans hc, s.trans hs⟩, hi.keep fun g hg => same g (List.mem_cons_of_mem _ (List.mem_append_left _ hg)),
      hb.keep fun g hg => same g (List.mem_cons_of_mem _ (List.mem_append_right _ hg))⟩

/-- There is only one row that starts at a fiber. -/
theorem Stands.unique : ∀ {r r' : Row}, Stands fs r → Stands fs r' → r.first = r'.first → r = r'
  | .nil, .nil, _, _, _ => rfl
  | .nil, .node .., _, _, e | .node .., .nil, _, _, e => nomatch e
  | .node f inside behind, .node f' inside' behind', ⟨⟨w, hw, c, s⟩, i, b⟩, ⟨⟨w', hw', c', s'⟩, i', b'⟩, e => by
    cases e
    cases hw.symm.trans hw'
    rw [Stands.unique i i' (c.symm.trans c'), Stands.unique b b' (s.symm.trans s')]

theorem Returns.keep : ∀ {r : Row} {up : Option Nat}, Returns fs up r → (∀ f ∈ r.all, ∀ w, fs[f]? = some w → ∃ w', fs'[f]? = some w' ∧ w'.return_ = w.return_) → Returns fs' up r
  | .nil, _, _, _ => trivial
  | .node f inside behind, _, ⟨⟨w, hw, hr⟩, hi, hb⟩, same => by
    obtain ⟨w', hw', r⟩ := same f List.mem_cons_self w hw
    exact ⟨⟨w', hw', r.trans hr⟩, hi.keep fun g hg => same g (List.mem_cons_of_mem _ (List.mem_append_left _ hg)),
      hb.keep fun g hg => same g (List.mem_cons_of_mem _ (List.mem_append_right _ hg))⟩

/-! ## The two fibers of a part -/

def alternateOf (fs : Array FiberNode) (f : Nat) : Option Nat := (fs[f]?).bind FiberNode.alternate

/-- Which part of the page a fiber is for: the number of the fiber that was there first for it. -/
def partOf (fs : Array FiberNode) (f : Nat) : Nat := match alternateOf fs f with
  | some a => min f a
  | none => f

/-- Who is the alternate of a fiber has that one as its own alternate. -/
def Paired (fs : Array FiberNode) : Prop := ∀ f a, alternateOf fs f = some a → a ≠ f ∧ alternateOf fs a = some f

def Row.parts (fs : Array FiberNode) (r : Row) : List Nat := r.all.map (partOf fs)

theorem alternateOf_some {f : Nat} {w : FiberNode} (h : fs[f]? = some w) : alternateOf fs f = w.alternate := by simp [alternateOf, h]
theorem alternateOf_lt {f a : Nat} (h : alternateOf fs f = some a) : f < fs.size := by unfold alternateOf at h; grind
theorem partOf_le (fs : Array FiberNode) (f : Nat) : partOf fs f ≤ f := by unfold partOf; split <;> omega
theorem partOf_new {f : Nat} (no : alternateOf fs f = none) : partOf fs f = f := by simp [partOf, no]

/-- Two fibers are for the same part when they are the same one or each other's alternate. -/
theorem Paired.same (p : Paired fs) {f g : Nat} (h : partOf fs g = partOf fs f) : g = f ∨ alternateOf fs f = some g := by
  have := p f
  have := p g
  unfold partOf at h
  grind

theorem Paired.other (p : Paired fs) {f g : Nat} (h : alternateOf fs f = some g) : partOf fs g = partOf fs f := by simp only [partOf, h, (p f g h).2, Nat.min_comm]

/-- The same alternates are the same parts. -/
theorem parts_same (h : ∀ f, alternateOf fs' f = alternateOf fs f) : (∀ f, partOf fs' f = partOf fs f) ∧ (Paired fs → Paired fs') :=
  ⟨fun f => by unfold partOf; rw [h f], fun p f a => by rw [h f, h a]; exact p f a⟩

theorem parts_node (fs : Array FiberNode) (f : Nat) (inside behind : Row) : (Row.node f inside behind).parts fs = partOf fs f :: (inside.parts fs ++ behind.parts fs) := by simp [Row.parts, Row.all]

theorem of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | x :: l, h, a, ha, b, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact (h.1 (e ▸ List.mem_map_of_mem hb')).elim
    · exact (h.1 (by rw [← e]; exact List.mem_map_of_mem ha')).elim
    · exact of_nodup_map h.2 a ha' b hb' e

theorem nodup_of_parts {r : Row} (h : (r.parts fs).Nodup) : r.all.Nodup := (List.pairwise_map.1 h).imp fun ne e => ne (by rw [e])
theorem not_in {r : Row} {f : Nat} (h : partOf fs f ∉ r.parts fs) : f ∉ r.all := fun m => h (List.mem_map_of_mem m)

/-! ## What else may have changed -/

/-- The pointers of a fiber to others, which make the tree -/
def _root_.ReactDom.Client.FiberNode.links (w : FiberNode) : Option Nat × Option Nat × Option Nat × Option Nat := (w.child, w.sibling, w.return_, w.alternate)

/-- What a render writes down in a fiber for the commit: what is to be done there and in it, and which fibers have to go from it -/
def _root_.ReactDom.Client.FiberNode.marks (w : FiberNode) : Nat × Nat × Option (List Nat) := (w.flags, w.subtreeFlags, w.deletions)

/-- All of a fiber that nobody changes who isn't working on it, in a render or in a commit. That's all but its lanes, since anybody can set a state, and what a ref leaves there: the function that
gives it back, and the object that a fragment gives to a ref. Who writes something else into a fiber then, such as what a class has called, adds it here. -/
def _root_.ReactDom.Client.FiberNode.still (w : FiberNode) : FiberNode :=
  { w with lanes := 0, childLanes := 0, refCleanup := .null, stateNode := if w.tag = 7 then none else w.stateNode }

/-- What is shown of a fiber. That stays while a render makes the next tree, since the render works on the other fiber of each part. But the one that is shown can get that as its alternate, and a new
one around it, and the updates that wait for it come into its queues. -/
def _root_.ReactDom.Client.FiberNode.shown (w : FiberNode) : FiberNode :=
  { w.still with return_ := none, alternate := none, baseUpdates := [], hooks := w.hooks.map ({ · with baseQueue := [] }) }

/-- All that a fiber keeps for its component. When a render makes a fiber ready, this comes from the one that is shown (`createWorkInProgress`, line 2668). -/
def _root_.ReactDom.Client.FiberNode.kept (w : FiberNode) : Val × Val × List Hook × Val × Option Lanes × Option UpdateQueue × List Update × List (Nat × Val) :=
  (w.type, w.memoizedProps, w.hooks, w.state, w.hidden, w.updateQueue, w.baseUpdates, w.dependencies)

/-- What may have become of a fiber that nobody was working on -/
structure Leaves (R : FiberNode → FiberNode → Prop) : Prop where
  refl : ∀ w, R w w
  trans : ∀ {u v w}, R u v → R v w → R u w
  still : ∀ {v w}, R v w → w.still = v.still

section
variable {R : FiberNode → FiberNode → Prop} {v w : FiberNode}

theorem Leaves.links (l : Leaves R) (h : R v w) : w.links = v.links := (congrArg FiberNode.links (l.still h) :)
theorem Leaves.marks (l : Leaves R) (h : R v w) : w.marks = v.marks := (congrArg FiberNode.marks (l.still h) :)
theorem Leaves.tag (l : Leaves R) (h : R v w) : w.tag = v.tag := (congrArg FiberNode.tag (l.still h) :)
theorem Leaves.kept (l : Leaves R) (h : R v w) : w.kept = v.kept := (congrArg FiberNode.kept (l.still h) :)
theorem Leaves.shown (l : Leaves R) (h : R v w) : w.shown = v.shown :=
  (congrArg (fun w : FiberNode => ({ w with return_ := none, alternate := none, baseUpdates := [], hooks := w.hooks.map ({ · with baseQueue := [] }) } : FiberNode)) (l.still h) :)

theorem shown_same (h : w.shown = v.shown) : w.tag = v.tag ∧ w.child = v.child ∧ w.sibling = v.sibling :=
  ⟨(congrArg FiberNode.tag h :), (congrArg FiberNode.child h :), (congrArg FiberNode.sibling h :)⟩

end

/-- A fiber is still for the same thing: its key, its number and its type are as they were, and it's still one of the two for its part. So is its tag. Only in a new fiber for a `memo` (14), or for
something `lazy` (16), React finds out later what is behind that. -/
structure IsFor (v w : FiberNode) : Prop where
  key : w.key = v.key
  number : w.index = v.index
  type : w.elementType = v.elementType
  other : w.alternate = v.alternate
  tag : w.tag = v.tag ∨ v.alternate = none ∧ (v.tag = 14 ∧ w.tag = 15 ∨ v.tag = 16)

/-- A fiber has its node. An element, a text and a class get theirs when they're rendered for the first time, and then the fiber has it in `stateNode`. A component, a context and the like never have
one there, and a fragment (7) only has what a ref of it gets. -/
def _root_.ReactDom.Client.FiberNode.HasNode (w : FiberNode) : Prop := w.stateNode.isSome ∨ w.tag ∈ [0, 3, 7, 8, 9, 10, 11, 12, 14, 15]

/-- And a fiber that has its node still has the same one. Only what a ref of a fragment gets comes later. -/
structure Remains (v w : FiberNode) : Prop extends IsFor v w where
  node : v.HasNode → w.tag ≠ 7 → w.stateNode = v.stateNode

theorem IsFor.trans {u v w : FiberNode} (h : IsFor u v) (h' : IsFor v w) : IsFor u w := by
  refine ⟨h'.key.trans h.key, h'.number.trans h.number, h'.type.trans h.type, h'.other.trans h.other, ?_⟩
  rcases h.tag with e | ⟨no, e⟩
  · rcases h'.tag with e' | ⟨no, e'⟩
    · exact .inl (e'.trans e)
    · exact .inr ⟨h.other ▸ no, e ▸ e'⟩
  · refine .inr ⟨no, e.imp_left fun e => ⟨e.1, ?_⟩⟩
    rcases h'.tag with e' | ⟨-, e'⟩
    · exact e'.trans e.2
    · omega

/-- The tag of a fiber stays when it's another one than these two, or not a new one. -/
theorem IsFor.sameTag {v w : FiberNode} (h : IsFor v w) (old : v.tag ≠ 14 ∧ v.tag ≠ 16 ∨ v.alternate.isSome = true) : w.tag = v.tag := by
  rcases h.tag with e | ⟨no, e⟩
  · exact e
  · rw [no] at old; simp at old; omega

theorem Remains.hasNode {v w : FiberNode} (h : Remains v w) (n : v.HasNode) : w.HasNode := by
  by_cases seven : w.tag = 7
  · exact .inr (by rw [seven]; decide)
  · rcases n with n | n
    · exact .inl (by rw [h.node (.inl n) seven]; exact n)
    · right
      rcases h.tag with e | ⟨-, e | e⟩
      · rw [e]; exact n
      · rw [e.2]; decide
      · rw [e] at n; simp at n

theorem Remains.trans {u v w : FiberNode} (h : Remains u v) (h' : Remains v w) : Remains u w :=
  ⟨h.toIsFor.trans h'.toIsFor, fun n t => (h'.node (h.hasNode n) t).trans (h.node n fun seven => t (by rcases h'.tag with e | ⟨-, e⟩ <;> omega))⟩

/-- Two fibers are alike. React has copied these four when it made the second fiber of a part, and it doesn't copy them again: it relies on it that both have the same. Only what a ref of a fragment
(7) gets comes later, and then one of the two has it. -/
structure Alike (v w : FiberNode) : Prop where
  tag : w.tag = v.tag
  key : w.key = v.key
  type : w.elementType = v.elementType
  node : v.tag ≠ 7 → w.stateNode = v.stateNode

theorem Alike.refl (w : FiberNode) : Alike w w := ⟨rfl, rfl, rfl, fun _ => rfl⟩
theorem Alike.symm {v w : FiberNode} (h : Alike v w) : Alike w v := ⟨h.tag.symm, h.key.symm, h.type.symm, fun t => (h.node (by rw [← h.tag]; exact t)).symm⟩
theorem Alike.trans {u v w : FiberNode} (h : Alike u v) (h' : Alike v w) : Alike u w :=
  ⟨h'.tag.trans h.tag, h'.key.trans h.key, h'.type.trans h.type, fun t => (h'.node (by rw [h.tag]; exact t)).trans (h.node t)⟩
theorem Alike.of {v w : FiberNode} (h : w.shown = v.shown) : Alike v w :=
  have tag : w.tag = v.tag := (shown_same h).1
  ⟨tag, (congrArg FiberNode.key h :), (congrArg FiberNode.elementType h :), fun t => by
    have e : (if w.tag = 7 then none else w.stateNode) = if v.tag = 7 then none else v.stateNode := (congrArg FiberNode.stateNode h :)
    rwa [tag, ite_eq_right t, ite_eq_right t] at e⟩

theorem Alike.hasNode {v w : FiberNode} (h : Alike v w) (n : v.HasNode) : w.HasNode := by
  by_cases seven : v.tag = 7
  · exact .inr (by rw [h.tag, seven]; decide)
  · exact n.imp (fun n => by rw [h.node seven]; exact n) fun n => by rw [h.tag]; exact n

/-- A fiber that is alike to the other one of its part is still so when it has been rendered. -/
theorem Alike.remains {v w w' : FiberNode} (h : Alike v w) (n : v.HasNode) (old : w.alternate.isSome = true) (r : Remains w w') : Alike v w' :=
  have tag := r.sameTag (.inr old)
  ⟨tag.trans h.tag, r.key.trans h.key, r.type.trans h.type, fun t => (r.node (h.hasNode n) (by rw [tag, h.tag]; exact t)).trans (h.node t)⟩

theorem Remains.of {v w : FiberNode} (h : w.shown = v.shown) (other : w.alternate = v.alternate) : Remains v w :=
  have a := Alike.of h
  ⟨⟨a.key, (congrArg FiberNode.index h :), a.type, other, .inl a.tag⟩, fun _ t => a.node (by rw [← a.tag]; exact t)⟩

theorem Leaves.remains {R : FiberNode → FiberNode → Prop} {v w : FiberNode} (l : Leaves R) (h : R v w) : Remains v w := .of (l.shown h) (congrArg FiberNode.alternate (l.still h) :)
theorem Leaves.alike {R : FiberNode → FiberNode → Prop} {v w : FiberNode} (l : Leaves R) (h : R v w) : Alike v w := .of (l.shown h)

/-- Only its lanes are others. -/
def Calm (v w : FiberNode) : Prop := w = { v with lanes := w.lanes, childLanes := w.childLanes }

/-- What may become of a fiber in a commit when its turn has nothing to do with the tree -/
def Settled (v w : FiberNode) : Prop :=
  w = { v with lanes := w.lanes, childLanes := w.childLanes, refCleanup := w.refCleanup, stateNode := w.stateNode } ∧ (v.tag ≠ 7 → w.stateNode = v.stateNode)

theorem Settled.tag {v w : FiberNode} (h : Settled v w) : w.tag = v.tag := by rw [h.1]
theorem Settled.still {v w : FiberNode} (h : Settled v w) : w.still = v.still := by
  have node : (if v.tag = 7 then none else w.stateNode) = if v.tag = 7 then none else v.stateNode := by
    split
    · rfl
    · next t => exact h.2 t
  rw [h.1]
  unfold FiberNode.still
  simp only [node]
theorem Calm.settled {v w : FiberNode} (h : Calm v w) : Settled v w := ⟨by unfold Calm at h; rw [h], fun _ => by unfold Calm at h; rw [h]⟩

theorem same_leaves : Leaves (· = ·) := ⟨fun _ => rfl, Eq.trans, fun h => by rw [h]⟩
theorem calm_leaves : Leaves Calm := ⟨fun _ => rfl, fun h h' => by unfold Calm at *; rw [h', h], fun h => h.settled.still⟩
theorem settled_leaves : Leaves Settled :=
  ⟨fun _ => ⟨rfl, fun _ => rfl⟩, fun h h' => ⟨by rw [h'.1, h.1], fun t => (h'.2 (by rw [h.tag]; exact t)).trans (h.2 t)⟩, Settled.still⟩

variable {R : FiberNode → FiberNode → Prop} {ps qs : List Nat}

/-- From `fs` to `fs'` only fibers of the parts `ps` have changed, and new ones have come. -/
structure Only (R : FiberNode → FiberNode → Prop) (ps : List Nat) (fs fs' : Array FiberNode) : Prop where
  size : fs.size ≤ fs'.size
  paired : Paired fs'
  parts : ∀ f, f < fs.size → partOf fs' f = partOf fs f
  others : ∀ f w, fs[f]? = some w → partOf fs f ∉ ps → ∃ w', fs'[f]? = some w' ∧ R w w'

theorem Only.refl (l : Leaves R) (p : Paired fs) : Only R ps fs fs := ⟨Nat.le_refl _, p, fun _ _ => rfl, fun _ w h _ => ⟨w, h, l.refl w⟩⟩

theorem Only.trans (l : Leaves R) {fs'' : Array FiberNode} (h : Only R ps fs fs') (h' : Only R qs fs' fs'') (sub : ∀ q ∈ qs, q ∈ ps ∨ fs.size ≤ q) : Only R ps fs fs'' := by
  refine ⟨Nat.le_trans h.size h'.size, h'.paired, fun f hf => (h'.parts f (Nat.lt_of_lt_of_le hf h.size)).trans (h.parts f hf), fun f w hw out => ?_⟩
  have hf := lt_of_some hw
  obtain ⟨w', hw', r⟩ := h.others f w hw out
  obtain ⟨w'', hw'', r'⟩ := h'.others f w' hw' (by
    rw [h.parts f hf]
    intro q
    rcases sub _ q with q | q
    · exact out q
    · have := partOf_le fs f; omega)
  exact ⟨w'', hw'', l.trans r r'⟩

/-- Two fibers that are each other's alternate stay so, since each is for the same part as before. -/
theorem Only.alternate (h : Only R ps fs fs') (p : Paired fs) {g a : Nat} (ha : alternateOf fs g = some a) : alternateOf fs' g = some a := by
  obtain ⟨ne, back⟩ := p g a ha
  have e : partOf fs' a = partOf fs' g := by rw [h.parts a (alternateOf_lt back), h.parts g (alternateOf_lt ha), p.other ha]
  exact (h.paired.same e).resolve_left ne

theorem Only.mono (h : Only R ps fs fs') (sub : ∀ p ∈ ps, p ∈ qs ∨ fs.size ≤ p) : Only R qs fs fs' :=
  ⟨h.size, h.paired, h.parts, fun f _ hw out => h.others f _ hw fun p => (sub _ p).elim out fun q => by have := partOf_le fs f; have := lt_of_some hw; omega⟩

theorem Only.links (l : Leaves R) (h : Only R ps fs fs') {f : Nat} {w : FiberNode} (hw : fs[f]? = some w) (out : partOf fs f ∉ ps) :
    ∃ w', fs'[f]? = some w' ∧ R w w' ∧ w'.child = w.child ∧ w'.sibling = w.sibling ∧ w'.return_ = w.return_ ∧ w'.alternate = w.alternate := by
  obtain ⟨w', hw', r⟩ := h.others f w hw out
  have := l.links r
  simp only [FiberNode.links, Prod.mk.injEq] at this
  exact ⟨w', hw', r, this⟩

/-- **The frame rule:** a row of other parts stands as it did. -/
theorem Only.stands (l : Leaves R) (h : Only R ps fs fs') {r : Row} (st : Stands fs r) (out : ∀ p ∈ r.parts fs, p ∉ ps) : Stands fs' r :=
  st.keep fun _ hf _ hw => (h.links l hw (out _ (List.mem_map_of_mem hf))).imp fun _ h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩

theorem Only.returns (l : Leaves R) (h : Only R ps fs fs') {up : Option Nat} {r : Row} (st : Returns fs up r) (out : ∀ p ∈ r.parts fs, p ∉ ps) : Returns fs' up r :=
  st.keep fun _ hf _ hw => (h.links l hw (out _ (List.mem_map_of_mem hf))).imp fun _ h => ⟨h.1, h.2.2.2.2.1⟩

theorem Only.inner (l : Leaves R) (h : Only R ps fs fs') : ∀ {r : Row}, Inner fs r → (∀ p ∈ r.parts fs, p ∉ ps) → Inner fs' r
  | .nil, _, _ => trivial
  | .node f inside behind, i, out => by
    rw [parts_node] at out
    exact ⟨h.returns l i.1 fun p hp => out p (List.mem_cons_of_mem _ (List.mem_append_left _ hp)),
      h.inner l i.2 fun p hp => out p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))⟩

/-- A row of fibers that were there is for the same parts as before. -/
theorem Only.row (h : Only R ps fs fs') {r : Row} (st : Stands fs r) : r.parts fs' = r.parts fs := List.map_congr_left fun f hf => h.parts f ((st.here f hf).elim fun _ hw => lt_of_some hw)

/-! ## An example -/

/-- A root with an element, in which a text and another element are -/
private def small : Array FiberNode := #[
  { tag := 3, child := some 1 }, { tag := 5, return_ := some 0, child := some 2 }, { tag := 6, return_ := some 1, sibling := some 3 }, { tag := 5, return_ := some 1, alternate := some 4 },
  { tag := 5, return_ := some 1, alternate := some 3 }]

example : Stands small (.node 0 (.node 1 (.node 2 .nil (.node 3 .nil .nil)) .nil) .nil) := by simp [Stands, Row.first, small]
example : Returns small none (.node 0 (.node 1 (.node 2 .nil (.node 3 .nil .nil)) .nil) .nil) := by simp [Returns, small]
-- The text isn't in the root itself.
example : ¬ Stands small (.node 0 (.node 1 .nil (.node 2 .nil .nil)) .nil) := by simp [Stands, Row.first, small]
#guard (List.range 5).map (partOf small) = [0, 1, 2, 3, 3]

end ReactDom.Client.Tree
