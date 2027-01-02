import ReactDom.Client.Tree.Bubble
import ReactDom.Client.Tree.Steps

/-!
# The end of a fiber

`completeWork`, line 8359, for a component, the root, an element, a text and a fragment (the tags 0, 3, 5, 6 and 7). A new element or text gets its node, one that stays is marked when it has got
something else, and then the fiber learns of those in it (`Bubble.lean`).

- **`Done s f w inside s₁`** says what has happened before that: what is asked of the DOM, and what is new in `f`, which is its node and its flags at most.
- **`completes`**: then the fiber is completed (`Completes` in `Loop.lean`), and that is what `Built.lean` asks of it (`Completed`).

A new element needs the nodes that are in it. They are those of the fibers in it, as far down as the next element (`nodesIn`), and each of these has one (`HasNodes`).

Another kind of fiber needs a rule in `Done` and a case in `done_gives`.
-/

namespace ReactDom.Client.Tree

variable {R : FiberNode → FiberNode → Prop} {W : Type}

/-! ## The nodes in an element -/

/-- Whether a fiber has a node of the page: it's for an element or a text. -/
def isHost (w : FiberNode) : Bool := w.tag == 5 || w.tag == 6

/-- The nodes of some fibers that are children of the element around them -/
def nodesIn (fs : Array FiberNode) : Row → List Nat
  | .nil => []
  | .node f inside behind =>
    let w := (fs[f]?).getD {}
    (if isHost w then w.stateNode.toList else nodesIn fs inside) ++ nodesIn fs behind

/-- Each of these has its node. -/
def HasNodes (fs : Array FiberNode) : Row → Prop
  | .nil => True
  | .node f inside behind =>
    let w := (fs[f]?).getD {}
    (if isHost w then w.stateNode.isSome = true else HasNodes fs inside) ∧ HasNodes fs behind

theorem nodes_keep {fs fs' : Array FiberNode} : ∀ {r : Row}, (∀ g ∈ r.all, fs'[g]? = fs[g]?) → nodesIn fs' r = nodesIn fs r ∧ (HasNodes fs r → HasNodes fs' r)
  | .nil, _ => ⟨rfl, id⟩
  | .node f inside behind, same => by
    obtain ⟨a, b⟩ := nodes_keep (r := inside) fun g hg => same g (List.mem_cons_of_mem _ (List.mem_append_left _ hg))
    obtain ⟨c, d⟩ := nodes_keep (r := behind) fun g hg => same g (List.mem_cons_of_mem _ (List.mem_append_right _ hg))
    unfold nodesIn HasNodes
    rw [same f List.mem_cons_self, a, c]
    refine ⟨rfl, fun ⟨h, h'⟩ => ⟨?_, d h'⟩⟩
    split at h <;> next host => simp only [host]; first | exact h | exact b h

/-- `hostNodes` finds them, when there is room for all fibers. -/
theorem hostNodes_gives {s : Store W} : ∀ {r : Row} {room : Nat}, Stands s.fibers r → HasNodes s.fibers r → r.all.length ≤ room → Gives (hostNodes room r.first) s (nodesIn s.fibers r) s
  | .nil, room, _, _, _ => by cases room <;> rfl
  | .node f inside behind, 0, _, _, le => by simp [Row.all] at le
  | .node f inside behind, room + 1, ⟨⟨w, hw, hc, hs⟩, st₁, st₂⟩, ⟨here, has⟩, le => by
    simp only [Row.all, List.length_cons, List.length_append] at le
    have rest := hostNodes_gives (room := room) st₂ has (by omega)
    simp only [hw, Option.getD_some] at here
    unfold nodesIn
    simp only [hw, Option.getD_some]
    show Gives (hostNodes (room + 1) (some f)) s _ s
    unfold hostNodes
    rw [gives_then (gives_read hw), hs]
    dsimp only
    have same : isHost w = true ↔ w.tag = 5 ∨ w.tag = 6 := by simp [isHost]
    by_cases host : isHost w = true
    · rw [ite_eq_left (same.1 host), ite_eq_left host]
      rw [ite_eq_left host] at here
      obtain ⟨node, e⟩ := Option.isSome_iff_exists.1 here
      have one : Gives (do return [← (w.stateNode : Option Nat)] : React W (List Nat)) s [node] s := (gives_then (gives_lift e s)).2 (gives_pure _ s)
      rw [gives_then one, gives_then rest, e]
      exact gives_pure _ s
    · rw [ite_eq_right fun h => host (same.2 h), ite_eq_right host, hc]
      rw [ite_eq_right host] at here
      rw [gives_then (hostNodes_gives st₁ here (by omega)), gives_then rest]
      exact gives_pure _ s

/-! ## What comes before the fibers in it -/

/-- What `completeWork` has done for the fiber `f`, which is `w`, when it comes to the fibers in it: this is the store then. -/
inductive Done (s : Store W) (f : Nat) (w : FiberNode) (inside : Row) : Store W → Prop where
  /-- a component or a fragment -/
  | nothing (tag : w.tag = 0 ∨ w.tag = 7) : Done s f w inside s
  /-- The root, line 8385. When nothing was in it the container is emptied in the commit (1024 in the flags). -/
  | root {c : Nat} {v : FiberNode} (tag : w.tag = 3) (other : w.alternate = some c) (hv : s.fibers[c]? = some v) :
    Done s f w inside (if v.child.isNone then s.put (s.fibers.modify f fun w => { w with flags := w.flags ||| 1024 }) else s)
  /-- an element or a text that stayed (4 in the flags when it has got something else) -/
  | stayed {c : Nat} {v : FiberNode} (kind :
    (w.tag = 5 ∧ ∃ tag n ps, w.type = .text tag ∧ w.pendingProps = .obj n (.object ps) ∧ isDescribed tag ps = true) ∨ (w.tag = 6 ∧ ∃ t, w.pendingProps = .text t))
    (node : w.stateNode.isSome = true) (other : w.alternate = some c) (hv : s.fibers[c]? = some v) :
    Done s f w inside (if isEqual v.memoizedProps w.pendingProps then s else s.put (s.fibers.modify f fun w => { w with flags := w.flags ||| 4 }))
  /-- a new text -/
  | text {t : Units} (tag : w.tag = 6) (node : w.stateNode = none) (content : w.pendingProps = .text t) : Done s f w inside { s with
      fibers := s.fibers.modify f ({ · with stateNode := some s.nextNode }), nextNode := s.nextNode + 1, fiberOfNode := (s.nextNode, f) :: s.fiberOfNode
      propsOfNode := (s.nextNode, .null) :: s.propsOfNode, ops := s.ops ++ [.createText s.nextNode t] }
  /-- A new element gets the nodes in it, and then its properties. -/
  | element {tag : Units} {n : Nat} {ps : List (Units × Val)} {ops : List Page.Op} {names : Names} (is : w.tag = 5) (type : w.type = .text tag) (node : w.stateNode = none)
    (content : w.pendingProps = .obj n (.object ps)) (plain : isDescribed tag ps = true) (has : HasNodes s.fibers inside)
    (asks : setInitialProperties s.names s.nextNode tag (nodesOf ps) = some (ops, names)) : Done s f w inside { s with
      fibers := s.fibers.modify f ({ · with stateNode := some s.nextNode }), nextNode := s.nextNode + 1, fiberOfNode := (s.nextNode, f) :: s.fiberOfNode
      propsOfNode := (s.nextNode, w.pendingProps) :: s.propsOfNode, names, ops := s.ops ++ [.createElement s.nextNode tag] ++ (nodesIn s.fibers inside).map (.append s.nextNode) ++ ops }

theorem ask_gives (ops : List Page.Op) (s : Store W) : Gives (ask ops) s () { s with ops := s.ops ++ ops } := rfl

theorem newNode_gives (f : Nat) (props : Val) (s : Store W) : Gives (newNode f props) s s.nextNode { s with
    fibers := s.fibers.modify f ({ · with stateNode := some s.nextNode }), nextNode := s.nextNode + 1, fiberOfNode := (s.nextNode, f) :: s.fiberOfNode
    propsOfNode := (s.nextNode, props) :: s.propsOfNode } := rfl

theorem done_gives {s s₁ s' : Store W} {f : Nat} {w : FiberNode} {inside : Row} (hw : s.fibers[f]? = some w) (child : w.child = inside.first) (st : Stands s.fibers inside)
    (out : f ∉ inside.all) (room : inside.all.length ≤ s.fibers.size) (h : Done s f w inside s₁) (rest : Gives (bubbleProperties f) s₁ () s') : Gives (completeWork w.alternate f) s none s' := by
  have last : Gives (do bubbleProperties f; return none : React W (Option Nat)) s₁ none s' := (gives_then rest).2 (gives_pure _ _)
  unfold completeWork
  rw [gives_then (gives_read hw)]
  cases h with
  | nothing tag => rcases tag with e | e <;> rw [e] <;> exact (gives_then (gives_pure _ _)).2 last
  | @root c v tag other hv =>
    rw [tag, other]
    simp only
    rw [gives_then (gives_read hv)]
    split at last <;> next e => simp only [e]; exact last
  | @stayed c v kind node other hv =>
    have mark : Gives (markUpdate c f) s () (if isEqual v.memoizedProps w.pendingProps then s else s.put (s.fibers.modify f fun w => { w with flags := w.flags ||| 4 })) := by
      unfold markUpdate
      rw [gives_then (gives_read hv), gives_then (gives_read hw)]
      cases isEqual v.memoizedProps w.pendingProps
      · exact gives_write _ _ _
      · exact gives_pure _ _
    rcases kind with ⟨tag, t, n, ps, type, content, plain⟩ | ⟨tag, t, content⟩
    · rw [tag, content, type, other]; simp only [plain, Bool.not_true, Bool.false_eq_true, ite_false, node, ite_true]; rw [content] at mark last; exact (gives_then mark).2 last
    · rw [tag, content, other]; simp only [node, ite_true]; rw [content] at mark last; exact (gives_then mark).2 last
  | @text t tag node content =>
    rw [tag, content]; simp only [node, Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [gives_then (newNode_gives f .null s), gives_then (ask_gives _ _)]
    exact last
  | @element tag n ps ops names is type node content plain has_ asks =>
    rw [is, content, type]; simp only [plain, node, Option.isSome_none, Bool.false_eq_true, ite_false, Bool.not_true]
    rw [gives_then (newNode_gives f _ s), gives_then (ask_gives _ _), gives_then (gives_get _)]
    -- what is in the element is as it was
    have same : ∀ g ∈ inside.all, (s.fibers.modify f ({ · with stateNode := some s.nextNode }))[g]? = s.fibers[g]? := fun g hg => by
      have ne : f ≠ g := fun e => out (e ▸ hg)
      rw [Array.getElem?_modify, ite_eq_right ne]
    obtain ⟨nodes, has⟩ := nodes_keep same
    have st := st.keep fun g hg w hw => ⟨w, (same g hg).trans hw, rfl, rfl⟩
    rw [child, gives_then (hostNodes_gives (by exact st) (by exact has has_) (by show _ ≤ Array.size _; rw [Array.size_modify]; exact room)), gives_then (ask_gives _ _), gives_then (gives_get _)]
    simp only [asks]
    rw [gives_then (show Gives (setNames (some (ops, names))) _ () _ from rfl)]
    rw [nodes]; rw [content] at last; exact last

/-! ## The fiber is completed -/

theorem overlaps_more {a b c : Nat} (no : b &&& c = 0) : overlaps (a ||| b) c = overlaps a c := by unfold overlaps; rw [Nat.and_or_distrib_right, no, Nat.or_zero]

/-- From `fs` to `fs₁` nothing has changed but the fiber `f`, which was `w`: its node and its flags, and not the one that says that something goes. When both fibers of its part are there, it still has
its node. -/
def TouchesOne (fs : Array FiberNode) (f : Nat) (w : FiberNode) (fs₁ : Array FiberNode) : Prop := fs₁.size = fs.size ∧ (∀ g, g ≠ f → fs₁[g]? = fs[g]?) ∧
  ∃ w₁, fs₁[f]? = some w₁ ∧ w₁ = { w with stateNode := w₁.stateNode, flags := w₁.flags } ∧ (w.alternate.isSome → w.HasNode → w₁.stateNode = w.stateNode) ∧ ∀ gone, w.Drops gone → w₁.Drops gone

theorem TouchesOne.change {fs fs₁ : Array FiberNode} {f : Nat} {w : FiberNode} (h : TouchesOne fs f w fs₁) {change : FiberNode → FiberNode}
    (is : ∀ w, change w = { w with stateNode := (change w).stateNode, flags := (change w).flags }) (flags : ∀ w, overlaps (change w).flags 16 = overlaps w.flags 16)
    (node : w.alternate.isSome → w.HasNode → ∀ v, (change v).stateNode = v.stateNode := by exact fun _ _ _ => rfl) : TouchesOne fs f w (fs₁.modify f change) := by
  obtain ⟨size, others, w₁, hw₁, e, same, drops⟩ := h
  refine ⟨Array.size_modify.trans size, fun g ne => by rw [Array.getElem?_modify, ite_eq_right (Ne.symm ne), others g ne], change w₁, by rw [Array.getElem?_modify, ite_eq_left rfl, hw₁]; rfl, ?_,
    fun old has => (node old has w₁).trans (same old has), fun gone d => ?_⟩
  · have := is w₁
    rw [e] at this ⊢; exact this
  · have d := drops gone d
    exact ⟨by rw [is w₁]; exact d.1, (flags w₁).trans d.2⟩

theorem TouchesOne.refl {fs : Array FiberNode} {f : Nat} {w : FiberNode} (hw : fs[f]? = some w) : TouchesOne fs f w fs := ⟨rfl, fun _ _ => rfl, w, hw, rfl, fun _ _ => rfl, fun _ h => h⟩

theorem Done.fiber {s s₁ : Store W} {f : Nat} {w : FiberNode} {inside : Row} (h : Done s f w inside s₁) (hw : s.fibers[f]? = some w) : TouchesOne s.fibers f w s₁.fibers := by
  have same := TouchesOne.refl hw
  cases h with
  | nothing => exact same
  | root => split
            · exact same.change (change := fun w => { w with flags := w.flags ||| 1024 }) (fun _ => rfl) fun _ => overlaps_more (by decide)
            · exact same
  | stayed => split
              · exact same
              · exact same.change (change := fun w => { w with flags := w.flags ||| 4 }) (fun _ => rfl) fun _ => overlaps_more (by decide)
  | text is node => exact same.change (change := fun w => { w with stateNode := some s.nextNode }) (fun _ => rfl) (fun _ => rfl) fun _ has => by simp [FiberNode.HasNode, is, node] at has
  | element is _ node => exact same.change (change := fun w => { w with stateNode := some s.nextNode }) (fun _ => rfl) (fun _ => rfl) fun _ has => by simp [FiberNode.HasNode, is, node] at has

/-- Then the fiber becomes the `return_` of those in it, and learns their flags. -/
theorem TouchesOne.completed (l : Leaves R) {fs : Array FiberNode} {s₁ : Store W} {f : Nat} {w : FiberNode} {inside : Row} (h : TouchesOne fs f w s₁.fibers) (hw : fs[f]? = some w)
    (child : w.child = inside.first) (st : Stands fs inside) (nodup : (partOf fs f :: inside.parts fs).Nodup) (p : Paired fs) :
    ∃ fs', Gives (bubbleProperties f) s₁ () (s₁.put fs') ∧ Completed R fs f inside fs' := by
  obtain ⟨size, others, w₁, hw₁, is, node, drops⟩ := h
  have links : w₁.links = w.links := by rw [is]; rfl
  have out : f ∉ inside.all := not_in (List.nodup_cons.1 nodup).1
  have tops : ∀ g ∈ inside.tops, g ≠ f := fun g hg e => out (e ▸ inside.tops_all.subset hg)
  have same := parts_same (fs := fs) (fs' := s₁.fibers) fun g => by
    by_cases e : g = f
    · subst e; rw [alternateOf_some hw₁, alternateOf_some hw, is]
    · unfold alternateOf; rw [others g e]
  have st₁ := st.keep (fs' := s₁.fibers) fun g hg v hv => ⟨v, (others g fun e => out (e ▸ hg)).trans hv, rfl, rfl⟩
  obtain ⟨fs', run, done⟩ := bubble_completes l hw₁ (by rw [is]; exact child) st₁
    (by rw [same.1, show inside.parts s₁.fibers = inside.parts fs from List.map_congr_left fun g _ => same.1 g]; exact nodup) (same.2 p)
  refine ⟨fs', run, done.size.trans size, fun v hv => ?_, fun g hg v hv => done.tops g hg v ((others g (tops g hg)).trans hv), fun g v hv ne => done.others g v ((others g ne).trans hv) ne⟩
  rw [hw] at hv; cases hv
  obtain ⟨w', hw', links', who, remains, drops', flags⟩ := done.self w₁ hw₁
  have same₁ : IsFor w w₁ := by rw [is]; exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  refine ⟨w', hw', links'.trans links, same₁.trans who, fun old => .trans ⟨same₁, fun has _ => node old has⟩ (remains (by rw [same₁.other]; exact old)), fun gone d => drops' gone (drops gone d),
    fun fresh mask => ?_⟩
  rw [flags (by rw [is]; exact fresh) mask]
  have shared : isShared s₁.fibers w₁ = isShared fs w := by
    unfold isShared
    rw [is]
    dsimp only
    cases ha : w.alternate with
    | none => rfl
    | some a => simp only; rw [others a (p f a ((alternateOf_some hw).trans ha)).1]
  rw [shared]
  exact any_same fun g hg => by unfold flagsOf; rw [others g (tops g hg)]

/-- spec 031 FR9: **the end of a fiber is what a render needs** (`Completed`). When `Done` says what happens before, `completeFiber` comes to its end without an error, and the fiber `f` is the
`return_` of those in it and knows their flags. -/
theorem completes (l : Leaves R) {s s₁ : Store W} {f : Nat} {w : FiberNode} {inside : Row} (hw : s.fibers[f]? = some w) (noError : overlaps w.flags 32768 = false) (child : w.child = inside.first)
    (st : Stands s.fibers inside) (nodup : (partOf s.fibers f :: inside.parts s.fibers).Nodup) (p : Paired s.fibers) (h : Done { s with workInProgress := some f } f w inside s₁) :
    ∃ fs', Completes f s (s₁.put fs') ∧ Completed R s.fibers f inside fs' := by
  obtain ⟨fs', run, done⟩ := TouchesOne.completed l (fs := s.fibers) (h.fiber hw) hw child st nodup p
  have length : inside.all.length ≤ s.fibers.size := by
    have := (nodup_of_parts (List.nodup_cons.1 nodup).2).length_le_of_subset (l₂ := List.range s.fibers.size) fun x hx => List.mem_range.2 ((st.here x hx).elim fun _ h => lt_of_some h)
    simpa using this
  refine ⟨fs', ⟨⟨w, hw, noError⟩, ?_⟩, done⟩
  unfold completeFiber
  rw [gives_then (gives_modify _ _), gives_then (gives_read (by exact hw))]
  exact done_gives (by exact hw) child (by exact st) (not_in (List.nodup_cons.1 nodup).1) (by exact length) h run

/-! ## An example -/

/-- A new paragraph. In it is a component, and in that a text, which has its node 1 already, or none. -/
private def paragraph (hasNode : Bool) : Store Unit := { page := (), nextNode := 2, fibers := #[
  { tag := 5, type := .text "p", pendingProps := .obj 0 (.object [("title", .text "a")]), child := some 1 },
  { child := some 2, return_ := some 0 }, { tag := 6, stateNode := if hasNode then some 1 else none, return_ := some 1 }] }
private def inParagraph : Row := .node 1 (.node 2 .nil .nil) .nil

-- It gets the text, and then its attribute. The component has no node of its own.
example : ∃ s', Completes 0 (paragraph true) s' ∧ s'.ops = [.createElement 2 "p", .append 2 1, .change 2 (.set "title" "a")] := ⟨_, ⟨⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
#guard nodesIn (paragraph true).fibers inParagraph = [1]
-- A text without a node can't be in it.
example : ¬ HasNodes (paragraph false).fibers inParagraph := by simp [HasNodes, inParagraph, paragraph, isHost]

end ReactDom.Client.Tree
