import ReactDom.Client.Tree.Loop
import ReactDom.Client.Tree.Rows

/-!
# What a render makes is a tree again

A render begins with a row of fibers that wait (`Waits`): first the root alone. Each of them is new and has nothing in it, or it's the alternate of a fiber that is shown, and then it has the same row
in it as that one (`Ready`), and all that this one keeps for its component (`Copied`). `Works.built` says what has become of them when the recursion of `Loop.lean` is through. What the render has
done is a tree, too (`Work`): which fibers it has skipped with all that is in them, which ones it has gone through, and what isn't there any more. About that tree the theorem says (`Built`):

- Its fibers stand for a row, with all pointers up. Each part of the page is there once, and there are only parts that were there in these fibers before, and new ones.
- What isn't there any more stands as it did, and is nothing of what is there now. Most of it has to go in the commit (`gone`). When a key was there twice, some can also be lost: nobody has them, and
  they don't go.
- The flags of a fiber say whether there is something to do in it (`Marked`). So a commit forgets none that has one (`Visits.lean`).
- Of each fiber that is shown all is left alone that is shown (`Spares`), so a render can also be given up. Only its `return_` can point at the other fiber of the one around it already. So the old
  tree isn't one with all its pointers (`Shown`) as long as a render is at work. Every other part of the page is as it was.
- Each fiber of the new tree is for a part that was there before, or a new one (`same`, `before`), and it's alike to the one that is shown for this part: it has the same tag, key, type and node. So
  the next render can take these from it.
- What was true of a fiber when it was completed is still true (`Q`), as long as that isn't about its lanes or its `return_` (`Lasts`). `Q` can also say what the fiber has from the one that is shown
  for the same part, such as its hooks: what is shown of that one is as it was when the render came to it (`Knows`).

What begins a fiber and what completes one are arguments. They have to keep to this:

- **`Begun`**: whoever begins the fiber `f` changes no part but that of `f` and those of the row `was` that was in it, and doesn't touch the `sibling`, `return_` and `alternate` of `f`. And then
  either the fiber is skipped with all that is in it (`Skips`), or it has a row of fibers in it that wait, each for another part of `was` or for a new one, and what has to go is written down in `f`
  (`Goes`). Of no fiber that is shown anything changes that is shown (`FiberNode.shown`).
- **`Completed`**: whoever completes `f` makes it the `return_` of the fibers in it, gathers their flags in it, and changes no other links.

Both leave the fiber for the same thing as before (`IsFor`), and with the node that it has (`Remains`).

So a new kind of component needs one proof of `Begun`, about one fiber. `Begin.lean` has what is needed where React compares the children that were there with those that come.
-/

namespace ReactDom.Client.Tree

variable {R : FiberNode → FiberNode → Prop} {ps : List Nat} {fs fs' : Array FiberNode}

/-! ## Before a fiber is begun -/

/-- In the commit these fibers have to go from the fiber `w` (16 in its flags). -/
def _root_.ReactDom.Client.FiberNode.Drops (w : FiberNode) (gone : List Nat) : Prop := w.deletions = (if gone.isEmpty then none else some gone) ∧ overlaps w.flags 16 = !gone.isEmpty

/-- As a render begins with a fiber: nothing has gone from it, and nothing is known of what is in it. -/
def _root_.ReactDom.Client.FiberNode.Fresh (w : FiberNode) : Prop := w.Drops [] ∧ w.subtreeFlags = 0

theorem marks_same {v w : FiberNode} (h : w.marks = v.marks) : w.flags = v.flags ∧ w.subtreeFlags = v.subtreeFlags ∧ w.deletions = v.deletions := by simpa [FiberNode.marks] using h
theorem Drops.of_marks {v w : FiberNode} (h : w.marks = v.marks) {gone : List Nat} (d : v.Drops gone) : w.Drops gone := by
  obtain ⟨a, -, c⟩ := marks_same h
  unfold FiberNode.Drops; rw [a, c]; exact d
theorem Drops.these {w : FiberNode} {gone : List Nat} (d : w.Drops gone) : w.deletions.getD [] = gone := by rw [d.1]; cases gone <;> rfl
theorem Fresh.of_marks {v w : FiberNode} (h : w.marks = v.marks) (d : v.Fresh) : w.Fresh := ⟨Drops.of_marks h d.1, (marks_same h).2.1.trans d.2⟩

/-- A fiber that a render has made and hasn't begun. Either it's new and nothing is in it. Or it's the alternate of a fiber `c`, and has the same in it as that one: the row `was`. -/
inductive Ready (fs : Array FiberNode) (f : Nat) : Row → Prop
  | new {w : FiberNode} : fs[f]? = some w → w.Fresh → w.alternate = none → w.child = none → Ready fs f .nil
  | other {w v : FiberNode} {c : Nat} {was : Row} : fs[f]? = some w → w.Fresh → w.alternate = some c → fs[c]? = some v → w.child = was.first → v.child = was.first → Stands fs was → Ready fs f was

/-- The other fiber of a part. While a render works on one of them, this is the one that is shown. -/
def otherOf (fs : Array FiberNode) (f : Nat) : Option FiberNode := (alternateOf fs f).bind fun c => fs[c]?

/-- A fiber has all that the other one of its part keeps for its component. So it is from `createWorkInProgress` on, until the render begins the fiber. -/
def Copied (fs : Array FiberNode) (f : Nat) : Prop := ∀ (w v : FiberNode), fs[f]? = some w → otherOf fs f = some v → w.kept = v.kept

/-- The fiber `f` and the other one of its part are alike, and have their node. -/
def AlikeAt (fs : Array FiberNode) (f : Nat) : Prop := ∀ (w v : FiberNode), fs[f]? = some w → otherOf fs f = some v → Alike v w ∧ v.HasNode

/-- So are all in this row, and those that have no other fiber yet have their node, too. That's true of what is shown. -/
def Fine (fs : Array FiberNode) (r : Row) : Prop := ∀ g ∈ r.all, AlikeAt fs g ∧ ∀ w, fs[g]? = some w → w.HasNode

/-- A row of such fibers in the fiber `up`, each with what is in it -/
def Waits (fs : Array FiberNode) (up : Option Nat) : (first : Option Nat) → List (Nat × Row) → Prop
  | first, [] => first = none
  | first, (f, was) :: rest => first = some f ∧ (Ready fs f was ∧ Copied fs f) ∧ ∃ w, fs[f]? = some w ∧ w.return_ = up ∧ Waits fs up w.sibling rest

/-- The parts of the page that some fibers are for, each together with what is in it -/
def partsOf (fs : Array FiberNode) (ws : List (Nat × Row)) : List Nat := ws.flatMap fun (f, was) => partOf fs f :: was.parts fs

theorem partsOf_cons (fs : Array FiberNode) (f : Nat) (was : Row) (ws : List (Nat × Row)) : partsOf fs ((f, was) :: ws) = partOf fs f :: (was.parts fs ++ partsOf fs ws) := rfl
theorem partsOf_append (fs : Array FiberNode) (ws ws' : List (Nat × Row)) : partsOf fs (ws ++ ws') = partsOf fs ws ++ partsOf fs ws' := List.flatMap_append

theorem Ready.here {f : Nat} {was : Row} (h : Ready fs f was) : f < fs.size ∧ Stands fs was := by
  cases h with
  | new hw => exact ⟨lt_of_some hw, trivial⟩
  | other hw _ _ _ _ _ st => exact ⟨lt_of_some hw, st⟩

theorem Ready.fresh {f : Nat} {was : Row} (h : Ready fs f was) {w : FiberNode} (hw : fs[f]? = some w) : w.Fresh ∧ w.child = was.first := by
  cases h with
  | new hw' fresh _ c => rw [hw] at hw'; cases hw'; exact ⟨fresh, c⟩
  | other hw' fresh _ _ c _ _ => rw [hw] at hw'; cases hw'; exact ⟨fresh, c⟩

theorem partsOf_lt {up : Option Nat} : ∀ {ws : List (Nat × Row)} {first : Option Nat}, Waits fs up first ws → ∀ p ∈ partsOf fs ws, p < fs.size
  | [], _, _, _, h => nomatch h
  | (f, was) :: rest, _, ⟨_, ⟨r, _⟩, _, _, _, hs⟩, p, hp => by
    simp only [partsOf, List.flatMap_cons, List.mem_append, List.mem_cons] at hp
    rcases hp with (rfl | hp) | hp
    · exact Nat.lt_of_le_of_lt (partOf_le fs f) r.here.1
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
      exact Nat.lt_of_le_of_lt (partOf_le fs g) ((r.here.2.here g hg).elim fun _ hw => lt_of_some hw)
    · exact partsOf_lt hs p hp

/-- The fiber `d.1` has the row `d.2` in it. -/
def Holds (fs : Array FiberNode) (d : Nat × Row) : Prop := ∃ w, fs[d.1]? = some w ∧ w.child = d.2.first ∧ Stands fs d.2

theorem waits_ready {up : Option Nat} : ∀ {ws : List (Nat × Row)} {first : Option Nat}, Waits fs up first ws → ∀ x ∈ ws, Ready fs x.1 x.2
  | _ :: _, _, ⟨_, ⟨r, _⟩, _, _, _, hs⟩, x, hx => (List.mem_cons.1 hx).elim (fun e => e ▸ r) (waits_ready hs x)

/-! ### It isn't touched by the work on other parts -/

theorem Only.ready (l : Leaves R) (h : Only R ps fs fs') (p : Paired fs) {f : Nat} {was : Row} (r : Ready fs f was) (here : partOf fs f ∉ ps) (out : ∀ q ∈ was.parts fs, q ∉ ps) : Ready fs' f was := by
  cases r with
  | new hw fresh no nc =>
    obtain ⟨w', hw', r, c, -, -, a⟩ := h.links l hw here
    exact .new hw' (Fresh.of_marks (l.marks r) fresh) (a.trans no) (c.trans nc)
  | other hw fresh ha hv cw cv st =>
    obtain ⟨w', hw', r, c, -, -, a⟩ := h.links l hw here
    obtain ⟨v', hv', -, c', -, -, -⟩ := h.links l hv (by rw [p.other ((alternateOf_some hw).trans ha)]; exact here)
    exact .other hw' (Fresh.of_marks (l.marks r) fresh) (a.trans ha) hv' (c.trans cw) (c'.trans cv) (h.stands l st out)

theorem otherOf_some {f c : Nat} {w : FiberNode} (hw : fs[f]? = some w) (ha : w.alternate = some c) : otherOf fs f = fs[c]? := by unfold otherOf; rw [alternateOf_some hw, ha]; rfl

/-- The two fibers of a part that isn't touched -/
theorem Only.both (l : Leaves R) (h : Only R ps fs fs') (p : Paired fs) {f : Nat} (lt : f < fs.size) (here : partOf fs f ∉ ps) {w' v' : FiberNode} (hw : fs'[f]? = some w')
    (hv : otherOf fs' f = some v') : ∃ w v, fs[f]? = some w ∧ otherOf fs f = some v ∧ R w w' ∧ R v v' := by
  obtain ⟨w, hw₀⟩ : ∃ w, fs[f]? = some w := ⟨_, Array.getElem?_eq_getElem lt⟩
  obtain ⟨w₁, hw₁, r, -, -, -, a⟩ := h.links l hw₀ here
  cases hw.symm.trans hw₁
  unfold otherOf at hv ⊢
  rw [alternateOf_some hw, a, ← alternateOf_some hw₀] at hv
  obtain ⟨c, hc, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨v, hv₀⟩ : ∃ v, fs[c]? = some v := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt (p f c hc).2)⟩
  obtain ⟨v₁, hv₁, r'⟩ := h.others c v hv₀ (by rw [p.other hc]; exact here)
  cases hv.symm.trans hv₁
  exact ⟨w, v, hw₀, by rw [hc]; exact hv₀, r, r'⟩

theorem Only.copied (l : Leaves R) (h : Only R ps fs fs') (p : Paired fs) {f : Nat} (lt : f < fs.size) (here : partOf fs f ∉ ps) (k : Copied fs f) : Copied fs' f := fun w' v' hw' hv' => by
  obtain ⟨w, v, hw, hv, r, r'⟩ := h.both l p lt here hw' hv'
  exact (l.kept r).trans ((k w v hw hv).trans (l.kept r').symm)
theorem Only.alikeAt (l : Leaves R) (h : Only R ps fs fs') (p : Paired fs) {f : Nat} (lt : f < fs.size) (here : partOf fs f ∉ ps) (k : AlikeAt fs f) : AlikeAt fs' f := fun w' v' hw' hv' => by
  obtain ⟨w, v, hw, hv, r, r'⟩ := h.both l p lt here hw' hv'
  obtain ⟨a, n⟩ := k w v hw hv
  exact ⟨(l.alike r').symm.trans (a.trans (l.alike r)), (l.alike r').hasNode n⟩
theorem Only.fine (l : Leaves R) (h : Only R ps fs fs') (p : Paired fs) {r : Row} (st : Stands fs r) (out : ∀ q ∈ r.parts fs, q ∉ ps) (k : Fine fs r) : Fine fs' r := fun g hg => by
  obtain ⟨w, hw⟩ := st.here g hg
  have here := out _ (List.mem_map_of_mem hg)
  refine ⟨h.alikeAt l p (lt_of_some hw) here (k g hg).1, fun w' hw' => ?_⟩
  obtain ⟨_, hw₁, r⟩ := h.others g w hw here
  cases hw'.symm.trans hw₁
  exact (l.alike r).hasNode ((k g hg).2 w hw)

/-- Nothing has changed that is shown of both. -/
theorem AlikeAt.keep {f : Nat} (p : Paired fs) (h : AlikeAt fs f) (links : ∀ w, fs[f]? = some w → ∃ w', fs'[f]? = some w' ∧ w'.alternate = w.alternate ∧ w'.shown = w.shown)
    (other : ∀ c v, alternateOf fs f = some c → fs[c]? = some v → ∃ v', fs'[c]? = some v' ∧ v'.shown = v.shown) (lt : f < fs.size) : AlikeAt fs' f := fun w' v' hw' hv' => by
  obtain ⟨w, hw⟩ : ∃ w, fs[f]? = some w := ⟨_, Array.getElem?_eq_getElem lt⟩
  obtain ⟨_, hw₁, a, e⟩ := links w hw
  cases hw'.symm.trans hw₁
  cases ha : w.alternate with
  | none => rw [otherOf, alternateOf_some hw', a, ha] at hv'; cases hv'
  | some c =>
    have hc := (alternateOf_some hw).trans ha
    obtain ⟨v, hv⟩ : ∃ v, fs[c]? = some v := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt (p f c hc).2)⟩
    obtain ⟨_, hv₁, e'⟩ := other c v hc hv
    rw [otherOf_some hw' (a.trans ha), hv₁] at hv'; cases hv'
    obtain ⟨k, n⟩ := h w v hw (by rw [otherOf_some hw ha]; exact hv)
    exact ⟨(Alike.of e').symm.trans (k.trans (.of e)), (Alike.of e').hasNode n⟩

theorem Only.waits (l : Leaves R) (h : Only R ps fs fs') (p : Paired fs) {up : Option Nat} :
    ∀ {ws : List (Nat × Row)} {first : Option Nat}, Waits fs up first ws → (∀ q ∈ partsOf fs ws, q ∉ ps) → Waits fs' up first ws
  | [], _, e, _ => e
  | (f, was) :: rest, _, ⟨e, ⟨r, k⟩, w, hw, hr, hs⟩, out => by
    simp only [partsOf, List.flatMap_cons, List.mem_append, List.mem_cons] at out
    have here := out _ (.inl (.inl rfl))
    obtain ⟨w', hw', -, -, s, u, -⟩ := h.links l hw here
    exact ⟨e, ⟨h.ready l p r here fun q hq => out q (.inl (.inr hq)), h.copied l p (lt_of_some hw) here k⟩, w', hw', u.trans hr, by rw [s]; exact h.waits l p hs fun q hq => out q (.inr hq)⟩

theorem Only.partsOf (h : Only R ps fs fs') {up : Option Nat} : ∀ {ws : List (Nat × Row)} {first : Option Nat}, Waits fs up first ws → partsOf fs' ws = partsOf fs ws
  | [], _, _ => rfl
  | (f, was) :: rest, _, ⟨_, ⟨r, _⟩, _, _, _, hs⟩ => by rw [partsOf_cons, partsOf_cons, h.parts f r.here.1, h.row r.here.2, h.partsOf hs]

theorem Only.holds (l : Leaves R) (h : Only R ps fs fs') {ds : List (Nat × Row)} (here : ∀ d ∈ ds, Holds fs d) :
    Tree.partsOf fs' ds = Tree.partsOf fs ds ∧ ((∀ p ∈ Tree.partsOf fs ds, p ∉ ps) → ∀ d ∈ ds, Holds fs' d) := by
  refine ⟨?_, fun out d hd => ?_⟩
  · unfold Tree.partsOf
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun d hd => ?_
    obtain ⟨w, hw, -, st⟩ := here d hd
    show partOf fs' d.1 :: d.2.parts fs' = partOf fs d.1 :: d.2.parts fs
    rw [h.parts d.1 (lt_of_some hw), h.row st]
  · obtain ⟨w, hw, c, st⟩ := here d hd
    have out : ∀ p ∈ partOf fs d.1 :: d.2.parts fs, p ∉ ps := fun p hp => out p (List.mem_flatMap.2 ⟨d, hd, hp⟩)
    obtain ⟨w', hw', -, c', -⟩ := h.links l hw (out _ List.mem_cons_self)
    exact ⟨w', hw', c'.trans c, h.stands l st fun p hp => out p (List.mem_cons_of_mem _ hp)⟩

/-! ## To begin a fiber and to complete one -/

theorem overlaps_or (a b mask : Nat) : overlaps (a ||| b) mask = (overlaps a mask || overlaps b mask) := by
  rw [Bool.eq_iff_iff]
  simp only [overlaps, Nat.and_or_distrib_right, bne_iff_ne, ne_eq, Nat.or_eq_zero_iff, Bool.or_eq_true]
  exact Decidable.not_and_iff_not_or_not

/-- When none of some flags is there, a part of them isn't either. -/
theorem overlaps_part {a mask part : Nat} (sub : part &&& mask = part) (h : overlaps a mask = false) : overlaps a part = false := by
  unfold overlaps at *
  have h : a &&& mask = 0 := by simpa using h
  have : a &&& part = 0 := by rw [← sub, Nat.and_comm part, ← Nat.and_assoc, h, Nat.zero_and]
  simp [this]

/-- The flags of a fiber, and of all that is in it, as far as it knows -/
def flagsOf (fs : Array FiberNode) (f : Nat) : Nat := ((fs[f]?).map fun w => w.flags ||| w.subtreeFlags).getD 0

/-- Whether what is in a fiber is the very same as in its alternate. Then the render has skipped it. -/
def isShared (fs : Array FiberNode) (w : FiberNode) : Bool := match w.alternate with
  | some a => ((fs[a]?).getD {}).child == w.child
  | none => false

/-- The flags that say something of a component for as long as it's there. A fiber that was skipped knows only these of what is in it, line 8345. No phase of a commit looks for them. -/
def staticFlags : Nat := 1206910976

/-- React's flags have 32 bits. -/
def allFlags : Nat := 4294967295

/-- What is shown is left alone: of each fiber that isn't one of these `new` ones all that is shown is as before (`FiberNode.shown`). That's not its `return_`: when it's for one of the parts `qs`, a
fiber that is shown can have the new one around it already. -/
def Spares (new qs : List Nat) (fs fs' : Array FiberNode) : Prop := ∀ (g : Nat) (w : FiberNode), fs[g]? = some w → g ∉ new →
  ∃ w', fs'[g]? = some w' ∧ w'.shown = w.shown ∧ (partOf fs g ∉ qs → w'.return_ = w.return_)

theorem Spares.link {new qs : List Nat} (h : Spares new qs fs fs') {g : Nat} {w : FiberNode} (hw : fs[g]? = some w) (out : g ∉ new) :
    ∃ w', fs'[g]? = some w' ∧ w'.tag = w.tag ∧ w'.child = w.child ∧ w'.sibling = w.sibling ∧ (partOf fs g ∉ qs → w'.return_ = w.return_) := by
  obtain ⟨w', hw', e, r⟩ := h g w hw out
  obtain ⟨t, c, s⟩ := shown_same e
  exact ⟨w', hw', t, c, s, r⟩

/-- A fiber is skipped with all that is in it. -/
structure Skips (fs : Array FiberNode) (f : Nat) (was : Row) (fs' : Array FiberNode) : Prop where
  here : ∃ w', fs'[f]? = some w' ∧ w'.child = was.first ∧ w'.Drops [] ∧ (isShared fs' w' = true ∨ was = .nil)
  stands : Stands fs' was
  inner : Inner fs was → Inner fs' was
  fine : Fine fs was → Fine fs' was
  spares : Spares [f] (was.parts fs) fs fs'

/-- The render goes into a fiber: the fibers `ws` wait in it now. `gone` have to go from it, and `lost` neither stay nor go. That can only be when a key was there twice. All these are for other parts
than the fiber itself, and each part is there once. -/
structure Goes (fs : Array FiberNode) (f : Nat) (was : Row) (child : Option Nat) (fs' : Array FiberNode) (ws gone lost : List (Nat × Row)) : Prop where
  waits : Waits fs' (some f) child ws
  here : ∃ w', fs'[f]? = some w' ∧ w'.child = child ∧ w'.Drops (gone.map (·.1)) ∧ (isShared fs' w' = false ∨ child = none)
  away : ∀ d ∈ gone ++ lost, Holds fs' d
  nodup : (partOf fs' f :: partsOf fs' (ws ++ (gone ++ lost))).Nodup
  parts : ∀ p ∈ partsOf fs' (ws ++ (gone ++ lost)), p ∈ was.parts fs ∨ fs.size ≤ p
  inner : Inner fs was → ∀ w ∈ ws, Inner fs' w.2
  /-- Each fiber of before is the other one of a fiber that waits, or it's among those that don't stay. -/
  all : ∀ o ∈ was.tops, (∃ x ∈ ws, alternateOf fs' x.1 = some o) ∨ o ∈ (gone ++ lost).map (·.1)
  /-- And the other way round: each fiber that waits is the other one of a fiber of before, or a new one, and what is in it was there, too. -/
  from_ : ∀ x ∈ ws, (∀ c, alternateOf fs' x.1 = some c → c ∈ was.tops) ∧ ∀ g ∈ x.2.all, g ∈ was.all
  fine : Fine fs was → ∀ x ∈ ws, AlikeAt fs' x.1 ∧ Fine fs' x.2
  spares : Spares (f :: ws.map (·.1)) (was.parts fs) fs fs'
  /-- One that has no other fiber is new. -/
  new : ∀ x ∈ ws, alternateOf fs' x.1 = none → fs.size ≤ x.1
  /-- One is lost only when another one of before had its key, or its position where there is no key. Of those React finds only the last one. -/
  twins : ∀ d ∈ lost, ∃ o ∈ was.tops, o ≠ d.1 ∧ ∃ v v', fs[d.1]? = some v ∧ fs[o]? = some v' ∧ v'.key = v.key ∧ (v.key = none → v'.index = v.index)

/-- What the beginning of a fiber has to do, so that the render makes a row of what is in it. `was` is what is in it from before, and `child` is what comes back. -/
structure Begun (R : FiberNode → FiberNode → Prop) (fs : Array FiberNode) (f : Nat) (was : Row) (child : Option Nat) (fs' : Array FiberNode) : Prop where
  only : Only R (partOf fs f :: was.parts fs) fs fs'
  self : ∀ w, fs[f]? = some w → ∃ w', fs'[f]? = some w' ∧ w'.sibling = w.sibling ∧ w'.return_ = w.return_ ∧ w'.alternate = w.alternate ∧ w'.subtreeFlags = w.subtreeFlags ∧ Remains w w'
  next : (child = none ∧ Skips fs f was fs') ∨ ∃ ws gone lost, Goes fs f was child fs' ws gone lost

/-- What the end of a fiber may do: each fiber that is in it has it as its `return_` now, and it knows the flags of all that is in it. An element that is new gets its node here. -/
structure Completed (R : FiberNode → FiberNode → Prop) (fs : Array FiberNode) (f : Nat) (inside : Row) (fs' : Array FiberNode) : Prop where
  size : fs'.size = fs.size
  self : ∀ w, fs[f]? = some w → ∃ w', fs'[f]? = some w' ∧ w'.links = w.links ∧ IsFor w w' ∧ (w.alternate.isSome → Remains w w') ∧ (∀ gone, w.Drops gone → w'.Drops gone) ∧
    (w.subtreeFlags = 0 → ∀ mask, overlaps w'.subtreeFlags mask = inside.tops.any fun g => overlaps (flagsOf fs g) (mask &&& if isShared fs w then staticFlags else allFlags))
  tops : ∀ g ∈ inside.tops, ∀ w, fs[g]? = some w → ∃ w', fs'[g]? = some w' ∧ R { w with return_ := some f } w'
  others : ∀ g w, fs[g]? = some w → g ≠ f → g ∉ inside.tops → ∃ w', fs'[g]? = some w' ∧ R w w'

theorem Completed.link (l : Leaves R) {f : Nat} {inside : Row} (h : Completed R fs f inside fs') {g : Nat} {w : FiberNode} (hw : fs[g]? = some w) :
    ∃ w', fs'[g]? = some w' ∧ w'.child = w.child ∧ w'.sibling = w.sibling ∧ w'.alternate = w.alternate := by
  by_cases e : g = f
  · subst e
    obtain ⟨w', hw', e, -⟩ := h.self w hw
    simp only [FiberNode.links, Prod.mk.injEq] at e
    exact ⟨w', hw', e.1, e.2.1, e.2.2.2⟩
  · by_cases m : g ∈ inside.tops
    · obtain ⟨w', hw', r⟩ := h.tops g m w hw
      have e := l.links r
      simp only [FiberNode.links, Prod.mk.injEq] at e
      exact ⟨w', hw', e.1, e.2.1, e.2.2.2⟩
    · obtain ⟨w', hw', r⟩ := h.others g w hw e m
      have e := l.links r
      simp only [FiberNode.links, Prod.mk.injEq] at e
      exact ⟨w', hw', e.1, e.2.1, e.2.2.2⟩

theorem Completed.marks (l : Leaves R) {f : Nat} {inside : Row} (h : Completed R fs f inside fs') {g : Nat} (ne : g ≠ f) {w : FiberNode} (hw : fs[g]? = some w) :
    ∃ w', fs'[g]? = some w' ∧ w'.marks = w.marks := by
  by_cases m : g ∈ inside.tops
  · obtain ⟨w', hw', r⟩ := h.tops g m w hw
    have := l.marks r
    exact ⟨w', hw', this⟩
  · obtain ⟨w', hw', r⟩ := h.others g w hw ne m
    exact ⟨w', hw', l.marks r⟩

theorem Completed.only (l : Leaves R) {f : Nat} {inside : Row} (h : Completed R fs f inside fs') (p : Paired fs) :
    Only R (partOf fs f :: inside.parts fs) fs fs' ∧ ∀ g, partOf fs' g = partOf fs g := by
  have same := parts_same (fs := fs) (fs' := fs') fun g => by
    unfold alternateOf
    cases hg : fs[g]? with
    | none =>
      have : fs'[g]? = none := by have := h.size; grind
      rw [this]
    | some w =>
      obtain ⟨w', hw', -, -, a⟩ := h.link l hg
      rw [hw']; exact a
  exact ⟨⟨Nat.le_of_eq h.size.symm, same.2 p, fun g _ => same.1 g, fun g w hw out => h.others g w hw (fun e => out (e ▸ List.mem_cons_self)) fun m =>
    out (List.mem_cons_of_mem _ (List.mem_map_of_mem (inside.tops_all.subset m)))⟩, same.1⟩

theorem Completed.returns (l : Leaves R) {f : Nat} {inside : Row} (h : Completed R fs f inside fs') : ∀ {r : Row}, Stands fs r → Inner fs r → f ∉ r.all → (∀ g ∈ r.tops, g ∈ inside.tops) →
    (∀ g ∈ r.all, g ∈ inside.tops → g ∈ r.tops) → r.all.Nodup → Returns fs' (some f) r
  | .nil, _, _, _, _, _, _ => trivial
  | .node g inner behind, st, i, out, sub, only, nodup => by
    obtain ⟨⟨w, hw, -, -⟩, st₁, st₂⟩ := st
    simp only [Row.all, List.mem_cons, List.mem_append, not_or, List.nodup_cons, List.nodup_append, Row.tops] at out sub only nodup
    obtain ⟨w', hw', r⟩ := h.tops g (sub g (.inl rfl)) w hw
    have e := l.links r
    simp only [FiberNode.links, Prod.mk.injEq] at e
    refine ⟨⟨w', hw', e.2.2.1⟩, i.1.keep fun x hx v hv => ?_, h.returns l st₂ i.2 out.2.2 (fun x hx => sub x (.inr hx)) (fun x hx m => ?_) nodup.2.2.1⟩
    · have ne : x ∉ inside.tops := fun m => by
        rcases only x (.inr (.inl hx)) m with rfl | m
        · exact nodup.1.1 hx
        · exact nodup.2.2.2 x hx x (behind.tops_all.subset m) rfl
      obtain ⟨v', hv', r⟩ := h.others x v hv (fun e => out.2.1 (e ▸ hx)) ne
      have := l.links r
      simp only [FiberNode.links, Prod.mk.injEq] at this
      exact ⟨v', hv', this.2.2.1⟩
    · rcases only x (.inr (.inr hx)) m with rfl | m
      · exact (nodup.1.2 hx).elim
      · exact m

/-! ## What a render has done -/

/-- What a render has done, as a tree. Either a fiber was skipped with the row that is in it, or the render has gone through it. Then `gone` are the fibers that were in it before and have to go, each
with what is in it, and `lost` are those that neither stay nor go. -/
inductive Work where
  | nil
  | skipped (f : Nat) (inside : Row) (behind : Work)
  | through (f : Nat) (gone lost : List (Nat × Row)) (inside behind : Work)

/-- The row of fibers that has come out of it -/
def Work.row : Work → Row
  | .nil => .nil
  | .skipped f inside behind => .node f inside behind.row
  | .through f _ _ inside behind => .node f inside.row behind.row

/-- The fibers that the render has begun, in their order -/
def Work.done : Work → List Nat
  | .nil => []
  | .skipped f _ behind => f :: behind.done
  | .through f _ _ inside behind => f :: (inside.done ++ behind.done)

/-- All that has to go in the commit -/
def Work.gone : Work → List (Nat × Row)
  | .nil => []
  | .skipped _ _ behind => behind.gone
  | .through _ gone _ inside behind => gone ++ (inside.gone ++ behind.gone)

/-- All that isn't there any more, whether it has to go or is lost -/
def Work.away : Work → List (Nat × Row)
  | .nil => []
  | .skipped _ _ behind => behind.away
  | .through _ gone lost inside behind => (gone ++ lost) ++ (inside.away ++ behind.away)

theorem gone_away : ∀ t : Work, t.gone.Sublist t.away
  | .nil => .refl _
  | .skipped _ _ behind => gone_away behind
  | .through _ gone lost inside behind => .append (List.sublist_append_left gone lost) (.append (gone_away inside) (gone_away behind))

/-- These fibers stand behind each other, from `first` on. -/
def Chain (fs : Array FiberNode) : (first : Option Nat) → List Nat → Prop
  | first, [] => first = none
  | first, o :: os => first = some o ∧ ∃ w, fs[o]? = some w ∧ Chain fs w.sibling os

/-- What was in a fiber before is still in the other fiber of its part: each of these is the other one of a fiber that is there now, or is away. -/
def Replaced (fs : Array FiberNode) (f : Nat) (now away : List Nat) : Prop := ∀ c v, alternateOf fs f = some c → fs[c]? = some v →
  ∃ olds, Chain fs v.child olds ∧ ∀ o ∈ olds, (∃ g ∈ now, alternateOf fs g = some o) ∨ o ∈ away

/-- What the commit finds in the fibers: which ones have to go from each of them, and whether there is something to do in it. Of what was skipped it finds nothing to do. -/
def Marked (fs : Array FiberNode) : Work → Prop
  | .nil => True
  | .skipped f _ behind => (∃ w, fs[f]? = some w ∧ w.Drops [] ∧ ∀ mask, mask &&& staticFlags = 0 → overlaps w.subtreeFlags mask = false) ∧ Marked fs behind
  | .through f gone lost inside behind =>
    (∃ w, fs[f]? = some w ∧ w.Drops (gone.map (·.1)) ∧ ∀ mask, overlaps w.subtreeFlags mask = inside.row.tops.any fun g => overlaps (flagsOf fs g) (mask &&& allFlags)) ∧
    Replaced fs f inside.row.tops ((gone ++ lost).map (·.1)) ∧ Marked fs inside ∧ Marked fs behind

theorem flagsOf_same {g : Nat} {w w' : FiberNode} (hw : fs[g]? = some w) (hw' : fs'[g]? = some w') (e : w'.marks = w.marks) : flagsOf fs' g = flagsOf fs g := by
  obtain ⟨a, b, -⟩ := marks_same e
  simp [flagsOf, hw, hw', a, b]

theorem any_same {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.any p = l.any q
  | [], _ => rfl
  | a :: l, h => by rw [List.any_cons, List.any_cons, h a List.mem_cons_self, any_same fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem Chain.keep : ∀ {os : List Nat} {first : Option Nat}, Chain fs first os → (∀ o ∈ os, ∀ w, fs[o]? = some w → ∃ w', fs'[o]? = some w' ∧ w'.sibling = w.sibling) → Chain fs' first os
  | [], _, h, _ => h
  | o :: os, _, ⟨e, w, hw, h⟩, same => by
    obtain ⟨w', hw', s⟩ := same o List.mem_cons_self w hw
    exact ⟨e, w', hw', by rw [s]; exact h.keep fun x hx => same x (List.mem_cons_of_mem _ hx)⟩

/-- A row that stands is such a chain at its top. -/
theorem Stands.chain : ∀ {r : Row}, Stands fs r → Chain fs r.first r.tops
  | .nil, _ => rfl
  | .node _ _ _, ⟨⟨w, hw, _, s⟩, _, st⟩ => ⟨rfl, w, hw, by rw [s]; exact st.chain⟩

/-- All parts that the render has had to do with -/
def Work.parts (fs : Array FiberNode) (t : Work) : List Nat := t.row.parts fs ++ partsOf fs t.away

/-- What of a fiber the commit relies on -/
def SameFor (fs fs' : Array FiberNode) (ps : List Nat) : Prop := ∀ (g : Nat) (w : FiberNode), fs[g]? = some w → partOf fs g ∈ ps →
  ∃ w', fs'[g]? = some w' ∧ w'.marks = w.marks ∧ w'.child = w.child ∧ w'.sibling = w.sibling ∧ w'.alternate = w.alternate

theorem SameFor.sub {ps qs : List Nat} (h : SameFor fs fs' ps) (sub : ∀ p ∈ qs, p ∈ ps) : SameFor fs fs' qs := fun g w hw hp => h g w hw (sub _ hp)

theorem Replaced.keep {f : Nat} {now : List Nat} {away : List (Nat × Row)} (p : Paired fs) {ps : List Nat} (same : SameFor fs fs' ps) (hf : alternateOf fs' f = alternateOf fs f)
    (child : ∀ c u, alternateOf fs f = some c → fs[c]? = some u → ∃ u', fs'[c]? = some u' ∧ u'.child = u.child) (hnow : ∀ g ∈ now, partOf fs g ∈ ps)
    (haway : ∀ d ∈ away, partOf fs d.1 ∈ ps) (h : Replaced fs f now (away.map (·.1))) : Replaced fs' f now (away.map (·.1)) := by
  intro c v ha hv
  rw [hf] at ha
  obtain ⟨u, hu⟩ : ∃ u, fs[c]? = some u := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt (p f c ha).2)⟩
  obtain ⟨u', hu', e⟩ := child c u ha hu
  rw [hu'] at hv; cases hv
  obtain ⟨olds, chain, all⟩ := h c u ha hu
  rw [e]
  refine ⟨olds, chain.keep fun o ho w hw => ?_, fun o ho => (all o ho).imp_left fun ⟨g, hg, e⟩ => ⟨g, hg, ?_⟩⟩
  · have part : partOf fs o ∈ ps := by
      rcases all o ho with ⟨g, hg, e⟩ | m
      · rw [p.other e]; exact hnow g hg
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 m; exact haway d hd
    obtain ⟨w', hw', -, -, s, -⟩ := same o w hw part
    exact ⟨w', hw', s⟩
  · obtain ⟨w', hw', -, -, -, a⟩ := same g _ (Array.getElem?_eq_getElem (alternateOf_lt e)) (hnow g hg)
    rw [alternateOf_some hw', a, ← alternateOf_some (Array.getElem?_eq_getElem (alternateOf_lt e))]; exact e

theorem Work.parts_skipped (f : Nat) (inside : Row) (behind : Work) : (Work.skipped f inside behind).parts fs = partOf fs f :: (inside.parts fs ++ behind.parts fs) := by
  simp [Work.parts, Work.row, Work.away, parts_node]
theorem Work.parts_through (f : Nat) (gone lost : List (Nat × Row)) (inside behind : Work) :
    ((Work.through f gone lost inside behind).parts fs).Perm (partOf fs f :: ((inside.parts fs ++ partsOf fs (gone ++ lost)) ++ behind.parts fs)) := by
  simp only [Work.parts, Work.row, Work.away, parts_node, partsOf_append, List.cons_append]
  refine .cons _ ?_
  simp only [List.append_assoc]
  refine .append_left _ ?_
  have : ∀ a b c d e : List Nat, (a ++ (b ++ (c ++ (d ++ e)))).Perm (d ++ (b ++ (c ++ (a ++ e)))) := fun a b c d e => by
    rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
  exact this _ _ _ _ _

theorem Marked.keep (p : Paired fs) : ∀ {t : Work}, Stands fs t.row → (∀ d ∈ t.away, Holds fs d) → Marked fs t → SameFor fs fs' (t.parts fs) → Marked fs' t
  | .nil, _, _, _, _ => trivial
  | .skipped f inside behind, ⟨_, _, st⟩, holds, ⟨⟨w, hw, d, no⟩, m⟩, same => by
    rw [Work.parts_skipped] at same
    obtain ⟨w', hw', e, -⟩ := same f w hw List.mem_cons_self
    exact ⟨⟨w', hw', Drops.of_marks e d, fun mask h => by rw [(marks_same e).2.1]; exact no mask h⟩, m.keep p st holds (same.sub fun q hq => List.mem_cons_of_mem _ (List.mem_append_right _ hq))⟩
  | .through f gone lost inside behind, ⟨_, st₁, st₂⟩, holds, ⟨⟨w, hw, d, flags⟩, olds, m₁, m₂⟩, same => by
    have same := same.sub fun q hq => (Work.parts_through f gone lost inside behind).mem_iff.2 hq
    have s₁ : SameFor fs fs' (inside.parts fs) := same.sub fun q hq => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hq))
    have tops : ∀ g ∈ inside.row.tops, partOf fs g ∈ inside.parts fs := fun g hg => List.mem_append_left _ (List.mem_map_of_mem (inside.row.tops_all.subset hg))
    obtain ⟨w', hw', e, -, -, alt⟩ := same f w hw List.mem_cons_self
    refine ⟨⟨w', hw', Drops.of_marks e d, fun mask => ?_⟩, olds.keep p same (by rw [alternateOf_some hw', alternateOf_some hw, alt])
      (fun c u hc hu => (same c u hu (by rw [p.other hc]; exact List.mem_cons_self)).imp fun _ h => ⟨h.1, h.2.2.1⟩)
      (fun g hg => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (tops g hg))))
      (fun d hd => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd, List.mem_cons_self⟩)))),
      m₁.keep p st₁ (fun d hd => holds d (List.mem_append_right _ (List.mem_append_left _ hd))) s₁,
      m₂.keep p st₂ (fun d hd => holds d (List.mem_append_right _ (List.mem_append_right _ hd))) (same.sub fun q hq => List.mem_cons_of_mem _ (List.mem_append_right _ hq))⟩
    rw [(marks_same e).2.1, flags mask]
    refine any_same fun g hg => ?_
    obtain ⟨v, hv⟩ := st₁.here g (inside.row.tops_all.subset hg)
    obtain ⟨v', hv', e', -⟩ := s₁ g v hv (tops g hg)
    rw [flagsOf_same hv hv' e']

/-- The parts of what was in some fibers -/
def insidesOf (fs : Array FiberNode) (ws : List (Nat × Row)) : List Nat := ws.flatMap (·.2.parts fs)

/-- The fiber `c` was shown before the render, for one of the parts `ws`: it's the other fiber of one that waited, or it was in it. -/
def WasShown (fs : Array FiberNode) (ws : List (Nat × Row)) (c : Nat) : Prop := ∃ x ∈ ws, alternateOf fs x.1 = some c ∨ c ∈ x.2.all

/-- What a render makes of the fibers `ws` that wait in `up` -/
structure Built (R : FiberNode → FiberNode → Prop) (fs : Array FiberNode) (up : Option Nat) (ws : List (Nat × Row)) (fs' : Array FiberNode) (t : Work) : Prop where
  tops : t.row.tops = ws.map (·.1)
  stands : Stands fs' t.row
  /-- When the pointers up were right before, they are right now. -/
  returns : (∀ w ∈ ws, Inner fs w.2) → Returns fs' up t.row
  /-- What isn't there any more is still as it was. -/
  away : ∀ d ∈ t.away, Holds fs' d
  marked : Marked fs' t
  /-- No part is there twice. So no fiber is, and none together with its alternate, and nothing of what is away. -/
  nodup : (t.parts fs').Nodup
  parts : ∀ p ∈ t.parts fs', p ∈ partsOf fs ws ∨ fs.size ≤ p
  only : Only R (partsOf fs ws) fs fs'
  /-- What is shown is left alone, but for the `return_` of those that were in the fibers `ws`. -/
  spares : Spares t.done (insidesOf fs ws) fs fs'
  /-- A fiber that is there now and that the render hasn't begun is one of those that were shown. It was in a fiber that the render has skipped. -/
  same : ∀ g ∈ t.row.all, g ∉ t.done → ∃ x ∈ ws, g ∈ x.2.all
  /-- And of one that the render has begun the other fiber was shown, unless it's a new one. -/
  before : ∀ g ∈ t.done, ∀ c, alternateOf fs' g = some c → WasShown fs ws c
  /-- The fiber that is there now is alike to the one before. -/
  alike : ∀ g ∈ t.row.all, AlikeAt fs' g
  /-- And each of these fibers is still for the same thing. -/
  who : ∀ f ∈ ws.map (·.1), ∀ w, fs[f]? = some w → ∃ w', fs'[f]? = some w' ∧ IsFor w w'
  /-- One that the render has begun and that has no other fiber is new, or it waited already. -/
  new : ∀ g ∈ t.done, alternateOf fs' g = none → g ∈ ws.map (·.1) ∨ fs.size ≤ g

/-- What is known of a single fiber when it's completed, and stays so until the render ends: it isn't about its lanes, or what else `R` allows, and not about its `return_`. `Q f o w` can speak of the
fiber `f`, which is `w` then, and of the one that is shown for this part: `o`, when there is one. -/
structure Lasts (R : FiberNode → FiberNode → Prop) (Q : Nat → Option FiberNode → FiberNode → Prop) : Prop where
  others : ∀ {f o v w}, R v w → Q f o v → Q f o w
  hung : ∀ {f o w u}, Q f o w → Q f o { w with return_ := u }

/-- This is known of the fiber `f`, which the render has begun. What is shown of the other fiber of its part is still what it was then. -/
def Knows (Q : Nat → Option FiberNode → FiberNode → Prop) (fs : Array FiberNode) (f : Nat) : Prop :=
  ∃ w o, fs[f]? = some w ∧ Q f o w ∧ (otherOf fs f).map FiberNode.shown = o.map FiberNode.shown

theorem Knows.keep {Q : Nat → Option FiberNode → FiberNode → Prop} {f : Nat} (p : Paired fs) (h : Knows Q fs f)
    (here : ∀ w, fs[f]? = some w → ∃ w', fs'[f]? = some w' ∧ w'.alternate = w.alternate ∧ ∀ o, Q f o w → Q f o w')
    (other : ∀ c v, alternateOf fs f = some c → fs[c]? = some v → ∃ v', fs'[c]? = some v' ∧ v'.shown = v.shown) : Knows Q fs' f := by
  obtain ⟨w, o, hw, q, e⟩ := h
  obtain ⟨w', hw', a, q'⟩ := here w hw
  refine ⟨w', o, hw', q' o q, Eq.trans ?_ e⟩
  cases ha : w.alternate with
  | none => unfold otherOf; rw [alternateOf_some hw, alternateOf_some hw', a, ha]; rfl
  | some c =>
    have hc := (alternateOf_some hw).trans ha
    obtain ⟨v, hv⟩ : ∃ v, fs[c]? = some v := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt (p f c hc).2)⟩
    obtain ⟨v', hv', e⟩ := other c v hc hv
    rw [otherOf_some hw ha, otherOf_some hw' (a.trans ha), hv, hv', Option.map_some, Option.map_some, e]

theorem first_tops : ∀ {r : Row} {ws : List (Nat × Row)} {up first : Option Nat}, Waits fs up first ws → r.tops = ws.map (·.1) → r.first = first
  | .nil, [], _, _, h, _ => h.symm
  | .nil, _ :: _, _, _, _, e => nomatch e
  | .node .., [], _, _, _, e => nomatch e
  | .node .., _ :: _, _, _, h, e => by
    simp only [Row.tops, List.map_cons, List.cons.injEq] at e
    rw [Row.first, e.1]; exact h.1.symm

theorem Marked.skipped {f : Nat} {was : Row} {t : Work} {fs₄ : Array FiberNode} {w₂ w₄ : FiberNode} (hw : fs₄[f]? = some w₄) (drops : w₄.Drops [])
    (flags : ∀ mask, overlaps w₄.subtreeFlags mask = was.tops.any fun g => overlaps (flagsOf fs g) (mask &&& if isShared fs w₂ then staticFlags else allFlags))
    (shared : isShared fs w₂ = true ∨ was = .nil) (m : Marked fs₄ t) : Marked fs₄ (.skipped f was t) := by
  refine ⟨⟨w₄, hw, drops, fun mask no => ?_⟩, m⟩
  rw [flags mask]
  rcases shared with h | rfl
  · rw [h, ite_eq_left rfl, no]
    refine List.any_eq_false.2 fun g _ => ?_
    simp [overlaps]
  · rfl

theorem Marked.through {f : Nat} {gone lost : List (Nat × Row)} {t₁ t : Work} {fs₄ : Array FiberNode} {w₂ w₄ : FiberNode} (p : Paired fs) (hw : fs₄[f]? = some w₄)
    (drops : w₄.Drops (gone.map (·.1)))
    (flags : ∀ mask, overlaps w₄.subtreeFlags mask = t₁.row.tops.any fun g => overlaps (flagsOf fs g) (mask &&& if isShared fs w₂ then staticFlags else allFlags))
    (shared : isShared fs w₂ = false ∨ t₁.row = .nil) (st : Stands fs t₁.row) (holds : ∀ d ∈ t₁.away, Holds fs d) (m₁ : Marked fs t₁) (same : SameFor fs fs₄ (t₁.parts fs))
    (olds : Replaced fs₄ f t₁.row.tops ((gone ++ lost).map (·.1))) (m : Marked fs₄ t) : Marked fs₄ (.through f gone lost t₁ t) := by
  refine ⟨⟨w₄, hw, drops, fun mask => ?_⟩, olds, m₁.keep p st holds same, m⟩
  rw [flags mask]
  rcases shared with h | h
  · rw [h]
    refine any_same fun g hg => ?_
    obtain ⟨v, hv⟩ := st.here g (t₁.row.tops_all.subset hg)
    obtain ⟨v', hv', e, -⟩ := same g v hv (List.mem_append_left _ (List.mem_map_of_mem (t₁.row.tops_all.subset hg)))
    rw [flagsOf_same hv hv' e]; simp
  · rw [h]; rfl

theorem done_all : ∀ t : Work, ∀ f ∈ t.done, f ∈ t.row.all
  | .skipped g inside behind, f, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (done_all behind f h))
  | .through g _ _ inside behind, f, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · rcases List.mem_append.1 h with h | h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (done_all inside f h))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (done_all behind f h))

theorem tops_done : ∀ t : Work, ∀ f ∈ t.row.tops, f ∈ t.done
  | .skipped _ _ behind, f, h => (List.mem_cons.1 h).elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (tops_done behind f h)
  | .through _ _ _ _ behind, f, h => (List.mem_cons.1 h).elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (List.mem_append_right _ (tops_done behind f h))

/-- Two steps that leave alone what is shown -/
theorem Spares.trans {new new' qs qs' : List Nat} {fs'' : Array FiberNode} (h : Spares new qs fs fs') (h' : Spares new' qs' fs' fs'') (parts : ∀ g, g < fs.size → partOf fs' g = partOf fs g)
    (sub : ∀ g, g < fs.size → partOf fs g ∈ qs' → partOf fs g ∈ qs) : Spares (new ++ new') qs fs fs'' := fun g w hw out => by
  simp only [List.mem_append, not_or] at out
  obtain ⟨w', hw', e, r⟩ := h g w hw out.1
  obtain ⟨w'', hw'', e', r'⟩ := h' g w' hw' out.2
  have lt := lt_of_some hw
  exact ⟨w'', hw'', e'.trans e, fun no => (r' (by rw [parts g lt]; exact fun m => no (sub g lt m))).trans (r no)⟩

theorem Completed.spares (l : Leaves R) {f : Nat} {inside : Row} (h : Completed R fs f inside fs') : Spares [f] (inside.parts fs) fs fs' := fun g w hw out => by
  have ne : g ≠ f := fun e => out (e ▸ List.mem_cons_self)
  by_cases m : g ∈ inside.tops
  · obtain ⟨w', hw', r⟩ := h.tops g m w hw
    exact ⟨w', hw', (l.shown r).trans rfl, fun no => (no (List.mem_map_of_mem (inside.tops_all.subset m))).elim⟩
  · obtain ⟨w', hw', r⟩ := h.others g w hw ne m
    have e := l.links r
    simp only [FiberNode.links, Prod.mk.injEq] at e
    exact ⟨w', hw', l.shown r, fun _ => e.2.2.1⟩

theorem insides_sub (ws : List (Nat × Row)) : ∀ p ∈ insidesOf fs ws, p ∈ partsOf fs ws := fun p hp => by
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 hp
  exact List.mem_flatMap.2 ⟨x, hx, List.mem_cons_of_mem _ hp⟩

theorem Only.insides (h : Only R ps fs fs') {up : Option Nat} : ∀ {ws : List (Nat × Row)} {first : Option Nat}, Waits fs up first ws → insidesOf fs' ws = insidesOf fs ws
  | [], _, _ => rfl
  | (f, was) :: rest, _, ⟨_, ⟨r, _⟩, _, _, _, hs⟩ => by
    show was.parts fs' ++ insidesOf fs' rest = was.parts fs ++ insidesOf fs rest
    rw [h.row r.here.2, h.insides hs]

theorem holds_lt {ds : List (Nat × Row)} (holds : ∀ d ∈ ds, Holds fs d) : ∀ q ∈ partsOf fs ds, q < fs.size := fun q hq => by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨v, hv, -, st⟩ := holds d hd
  rcases List.mem_cons.1 hq with rfl | hq
  · exact Nat.lt_of_le_of_lt (partOf_le _ _) (lt_of_some hv)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
    exact Nat.lt_of_le_of_lt (partOf_le _ _) ((st.here g hg).elim fun _ h => lt_of_some h)

section
variable {W : Type} {B : Nat → Store W → Option Nat → Store W → Prop} {C : Nat → Store W → Store W → Prop}

/-- spec 031 FR9: **what a render makes is a tree again**, and the rest of the page is as it was. That's so for each render that is such a recursion (`Works`), when the beginning and the end of a
fiber do what `hB` and `hC` say. `Pages.lean` shows these two for components, the root, elements, texts and fragments. -/
theorem Works.built (l : Leaves R)
    (hB : ∀ {f s child s' was}, B f s child s' → Paired s.fibers → Ready s.fibers f was → (partOf s.fibers f :: was.parts s.fibers).Nodup → Begun R s.fibers f was child s'.fibers)
    (hC : ∀ {f s s' inside w}, C f s s' → Paired s.fibers → s.fibers[f]? = some w → w.child = inside.first → Stands s.fibers inside → (partOf s.fibers f :: inside.parts s.fibers).Nodup →
      Completed R s.fibers f inside s'.fibers)
    {Q : Nat → Option FiberNode → FiberNode → Prop} (lasts : Lasts R Q)
    (hQ : ∀ {f s child s₁ s₂ s₃ was w₁ w₂ w₃}, B f s child s₁ → Ready s.fibers f was → Copied s.fibers f → AlikeAt s.fibers f → s₁.fibers[f]? = some w₁ → s₂.fibers[f]? = some w₂ → R w₁ w₂ →
      C f s₂ s₃ →
      s₃.fibers[f]? = some w₃ → Q f (otherOf s.fibers f) w₃)
    {up first : Option Nat} {done : List Nat} {s s' : Store W} (h : Works B C up done first s s') :
    ∀ {ws : List (Nat × Row)}, Waits s.fibers up first ws → Paired s.fibers → (partsOf s.fibers ws).Nodup → (∀ x ∈ ws, AlikeAt s.fibers x.1 ∧ Fine s.fibers x.2) →
      ∃ t : Work, t.done = done ∧ Built R s.fibers up ws s'.fibers t ∧ ∀ f ∈ done, Knows Q s'.fibers f := by
  induction h with
  | nil =>
    intro ws hw p _ _
    cases ws with
    | nil =>
      exact ⟨.nil, rfl, ⟨rfl, trivial, fun _ => trivial, fun _ h => (nomatch h), trivial, .nil, fun _ h => (nomatch h), .refl l p, fun _ w hw _ => ⟨w, hw, rfl, fun _ => rfl⟩,
        fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => nomatch h⟩, fun _ h => nomatch h⟩
    | cons w ws => cases hw.1
  | @node up child f ms ns w s s₁ s₂ s₃ s₄ hb inner hc hw ret rest ih₁ ih₂ =>
    intro ws waits p nodup alike
    obtain _ | ⟨⟨f', was⟩, ws⟩ := ws
    · cases waits
    obtain ⟨e, ⟨ready, copied⟩, w₀, hw₀, ret₀, waits⟩ := waits
    cases e
    obtain ⟨⟨alike_f, alike_was⟩, alike_ws⟩ := List.forall_mem_cons.1 alike
    rw [partsOf_cons, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at nodup
    obtain ⟨⟨f_was, f_ws⟩, n_was, n_ws, apart⟩ := nodup
    have bg := hB hb p ready (List.nodup_cons.2 ⟨f_was, n_was⟩)
    obtain ⟨w₁, hw₁, sib₁, ret₁, alt₁, sub₁, who₁⟩ := bg.self w₀ hw₀
    rw [(ready.fresh hw₀).1.2] at sub₁
    have part₁ : partOf s₁.fibers f = partOf s.fibers f := bg.only.parts f (lt_of_some hw₀)
    have lt₀ : ∀ g, g < s.fibers.size → partOf s.fibers g < s.fibers.size := fun g h => Nat.lt_of_le_of_lt (partOf_le _ g) h
    have old : ∀ q ∈ was.parts s.fibers, q < s.fibers.size := fun q hq => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
      exact lt₀ g ((ready.here.2.here g hg).elim fun _ h => lt_of_some h)
    -- what is in the fiber
    have inside : ∃ (r₁ : Row) (g₁ : List (Nat × Row)) (mk : Work → Work) (w₂ : FiberNode),
        (∀ t, (mk t).row = .node f r₁ t.row ∧ (mk t).done = f :: (ms ++ t.done) ∧ (mk t).away = g₁ ++ t.away) ∧
        (s₂.fibers[f]? = some w₂ ∧ w₂.child = r₁.first ∧ w₂.sibling = w₀.sibling ∧ w₂.return_ = up ∧ w₂.alternate = w₀.alternate ∧ w₂.subtreeFlags = 0 ∧ R w₁ w₂) ∧
        Stands s₂.fibers r₁ ∧ (∀ d ∈ g₁, Holds s₂.fibers d) ∧ (r₁.parts s₂.fibers ++ partsOf s₂.fibers g₁).Nodup ∧
        (∀ q ∈ r₁.parts s₂.fibers ++ partsOf s₂.fibers g₁, q ∈ was.parts s.fibers ∨ s.fibers.size ≤ q) ∧ Only R (partOf s.fibers f :: was.parts s.fibers) s.fibers s₂.fibers ∧
        (Inner s.fibers was → Inner s₂.fibers r₁) ∧ (∀ g ∈ ms, g ∈ r₁.all ∧ Knows Q s₂.fibers g) ∧ Spares (f :: ms) (was.parts s.fibers) s.fibers s₂.fibers ∧
        (∀ c, w₀.alternate = some c → c ∉ f :: ms) ∧ (∀ g ∈ r₁.all, g ∉ ms → g ∈ was.all) ∧ (∀ g ∈ ms, ∀ c, alternateOf s₂.fibers g = some c → c ∈ was.all) ∧
        (∀ g ∈ r₁.all, AlikeAt s₂.fibers g) ∧ (∀ g ∈ ms, alternateOf s₂.fibers g = none → s.fibers.size ≤ g) ∧
        ∀ (fs₄ : Array FiberNode) (w₄ : FiberNode) (t : Work), fs₄[f]? = some w₄ → w₄.alternate = w₂.alternate → (∀ gone, w₂.Drops gone → w₄.Drops gone) →
          (∀ mask, overlaps w₄.subtreeFlags mask = r₁.tops.any fun g => overlaps (flagsOf s₂.fibers g) (mask &&& if isShared s₂.fibers w₂ then staticFlags else allFlags)) →
          SameFor s₂.fibers fs₄ (r₁.parts s₂.fibers ++ partsOf s₂.fibers g₁) → (∀ c v, w₂.alternate = some c → s₂.fibers[c]? = some v → ∃ v', fs₄[c]? = some v' ∧ v'.child = v.child) →
          Marked fs₄ t → Marked fs₄ (mk t) := by
      rcases bg.next with ⟨rfl, ⟨w', hw', child', drops, shared⟩, st, ups, fine, spares⟩ | ⟨ws₁, gone, lost, waits₁, ⟨w', hw', child', drops, shared⟩, holds, nodup₁, sub, ups, all, from_, fine₁,
        spares, new, -⟩
      · cases inner
        rw [hw₁] at hw'; cases hw'
        have same := bg.only.row ready.here.2
        refine ⟨was, [], .skipped f was, w₁, fun t => ⟨rfl, rfl, rfl⟩, ⟨hw₁, child', sib₁, ret₁.trans ret₀, alt₁, sub₁, l.refl _⟩, st, fun _ h => (nomatch h), ?_, fun q hq => .inl ?_, bg.only, ups,
          fun _ h => (nomatch h), spares, fun c ha m => (p f c ((alternateOf_some hw₀).trans ha)).1 (List.mem_singleton.1 m), fun _ h _ => h, fun _ h => (nomatch h),
          fun g hg => (fine alike_was g hg).1, fun _ h => (nomatch h),
          fun fs₄ w₄ t hw₄ _ d flags _ _ m => .skipped hw₄ (d _ drops) flags shared m⟩
        · show (was.parts s₁.fibers ++ []).Nodup
          rw [List.append_nil, same]; exact n_was
        · change q ∈ was.parts s₁.fibers ++ [] at hq
          rw [List.append_nil, same] at hq; exact hq
      · rw [hw₁] at hw'; cases hw'
        rw [partsOf_append, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at nodup₁
        rw [partsOf_append] at sub
        obtain ⟨⟨out, -⟩, n_ws₁, n_gone, apart₁⟩ := nodup₁
        obtain ⟨t₁, rfl, b, q₁⟩ := ih₁ waits₁ bg.only.paired n_ws₁ (fine₁ alike_was)
        obtain ⟨w₂, hw₂, r₂, c, sb, rt, al⟩ := b.only.links l hw₁ out
        obtain ⟨same, still⟩ := b.only.holds l holds
        have still := still fun q hq hm => apart₁ q hm q hq rfl
        have gone_lt := holds_lt holds
        have only₂ : Only R (partOf s.fibers f :: was.parts s.fibers) s.fibers s₂.fibers :=
          bg.only.trans l b.only fun q hq => (sub q (List.mem_append_left _ hq)).imp_left (List.mem_cons_of_mem _)
        have spares₂ : Spares (f :: t₁.done) (was.parts s.fibers) s.fibers s₂.fibers := fun g v hv no => by
          have := spares.trans b.spares bg.only.parts (fun g lt m => (sub _ (List.mem_append_left _ (insides_sub ws₁ _ m))).resolve_right fun h => by have := lt₀ g lt; omega) g v hv
          refine this fun m => no ?_
          simp only [List.cons_append, List.mem_cons, List.mem_append] at m ⊢
          rcases m with h | h | h
          · exact .inl h
          · exact .inr (tops_done t₁ g (by rw [b.tops]; exact h))
          · exact .inr h
        have nodup₂ : (t₁.row.parts s₂.fibers ++ partsOf s₂.fibers ((gone ++ lost) ++ t₁.away)).Nodup := by
          have perm : (t₁.row.parts s₂.fibers ++ partsOf s₂.fibers ((gone ++ lost) ++ t₁.away)).Perm ((t₁.row.parts s₂.fibers ++ partsOf s₂.fibers t₁.away) ++ partsOf s₂.fibers (gone ++ lost)) := by
            rw [partsOf_append, List.append_assoc]
            exact (List.perm_append_comm).append_left _
          rw [perm.nodup_iff, List.nodup_append]
          refine ⟨b.nodup, by rw [same]; exact n_gone, fun q hq q' hq' e => ?_⟩
          subst e
          rw [same] at hq'
          rcases b.parts q hq with h | h
          · exact apart₁ q h q hq' rfl
          · have := gone_lt q hq'; omega
        -- none of the fibers that were shown is one that the render has begun
        have paired₂ := only₂.paired
        have apart_done : ∀ g, (partOf s₂.fibers g ∈ t₁.row.parts s₂.fibers → ∃ x ∈ t₁.row.tops, alternateOf s₂.fibers x = some g) → g ∉ t₁.done := fun g h m => by
          have hg := done_all t₁ g m
          obtain ⟨x, hx, ha⟩ := h (List.mem_map_of_mem hg)
          have hx := t₁.row.tops_all.subset hx
          have e := paired₂.other ha
          have : g = x := of_nodup_map (List.nodup_append.1 b.nodup).1 g hg x hx e
          exact (paired₂ x g ha).1 this
        have other_done : ∀ c, w₀.alternate = some c → c ∉ f :: t₁.done := fun c ha m => by
          have part_c : partOf s₂.fibers c = partOf s₂.fibers f := paired₂.other (by rw [alternateOf_some hw₂, al, alt₁, ha])
          rcases List.mem_cons.1 m with e | m
          · exact (p f c ((alternateOf_some hw₀).trans ha)).1 e
          · refine apart_done c (fun h => ?_) m
            rw [part_c, only₂.parts f (lt_of_some hw₀), ← part₁] at h
            rcases b.parts _ (List.mem_append_left _ h) with h | h
            · exact (out h).elim
            · have := partOf_le s₁.fibers f; have := lt_of_some hw₁; omega
        -- the fibers of before are in the alternate still
        have olds : Replaced s₂.fibers f t₁.row.tops ((gone ++ lost).map (·.1)) := fun c v hc hv => by
          rw [alternateOf_some hw₂, al, alt₁] at hc
          cases ready with
          | new hv₀ _ no _ => rw [hw₀] at hv₀; cases hv₀; rw [no] at hc; cases hc
          | @other _ v₀ c₀ _ hv₀ _ ha hc₀ _ cv st =>
            rw [hw₀] at hv₀; cases hv₀
            rw [ha] at hc; cases hc
            have o_all : ∀ o ∈ was.tops, (∃ g ∈ t₁.row.tops, alternateOf s₂.fibers g = some o) ∨ o ∈ (gone ++ lost).map (·.1) := fun o ho => by
              rcases all o ho with ⟨x, hx, ha⟩ | h
              · exact .inl ⟨x.1, by rw [b.tops]; exact List.mem_map_of_mem hx, b.only.alternate bg.only.paired ha⟩
              · exact .inr h
            have o_done : ∀ o ∈ was.tops, o ∉ f :: t₁.done := fun o ho m => by
              rcases List.mem_cons.1 m with e | m
              · exact f_was (e ▸ List.mem_map_of_mem (was.tops_all.subset ho))
              · refine apart_done o (fun h => (o_all o ho).resolve_right fun m => ?_) m
                obtain ⟨d, hd, rfl⟩ := List.mem_map.1 m
                refine (List.nodup_append.1 nodup₂).2.2 _ h _ ?_ rfl
                rw [partsOf_append]
                exact List.mem_append_left _ (List.mem_flatMap.2 ⟨d, hd, List.mem_cons_self⟩)
            obtain ⟨v', hv', -, cc, -⟩ := spares₂.link hc₀ (other_done c ha)
            rw [hv] at hv'; cases hv'
            rw [cc, cv]
            exact ⟨was.tops, st.chain.keep fun o ho w hw => (spares₂.link hw (o_done o ho)).imp fun _ h => ⟨h.1, h.2.2.2.1⟩, o_all⟩
        refine ⟨t₁.row, (gone ++ lost) ++ t₁.away, .through f gone lost t₁, w₂, fun t => ⟨rfl, rfl, by simp [Work.away]⟩,
          ⟨hw₂, by rw [c, child', first_tops waits₁ b.tops], sb.trans sib₁, rt.trans (ret₁.trans ret₀), al.trans alt₁, (marks_same (l.marks r₂)).2.1.trans sub₁, r₂⟩, b.stands,
          fun d hd => ?_, nodup₂, fun q hq => ?_, only₂, fun i => (b.returns (ups i)).inner, fun g hg => ⟨done_all t₁ g hg, q₁ g hg⟩, spares₂, other_done,
          fun g hg no => (b.same g hg no).elim fun x h => (from_ x h.1).2 g h.2, fun g hg c hc => (b.before g hg c hc).elim fun x h =>
            h.2.elim (fun h' => was.tops_all.subset ((from_ x h.1).1 c h')) ((from_ x h.1).2 c), b.alike,
          fun g hg no => (b.new g hg no).elim (fun m => ?_) (Nat.le_trans bg.only.size),
          fun fs₄ w₄ t hw₄ alt₄ d flags same other m => .through only₂.paired hw₄ (d _ (Drops.of_marks (l.marks r₂) drops)) flags ?_ b.stands b.away b.marked (same.sub fun q hq => ?_) ?_ m⟩
        · rcases List.mem_append.1 hd with hd | hd
          · exact still d hd
          · exact b.away d hd
        · have : q ∈ t₁.parts s₂.fibers ∨ q ∈ partsOf s₂.fibers (gone ++ lost) := by
            rw [partsOf_append] at hq
            simp only [Work.parts, List.mem_append] at hq ⊢
            rcases hq with h | h | h
            · exact .inl (.inl h)
            · exact .inr h
            · exact .inl (.inr h)
          rcases this with h | h
          · rcases b.parts q h with h | h
            · exact sub q (List.mem_append_left _ h)
            · exact .inr (Nat.le_trans bg.only.size h)
          · rw [same] at h; exact sub q (List.mem_append_right _ h)
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
          refine new x hx ?_
          cases ha : alternateOf s₁.fibers x.1 with
          | none => rfl
          | some a => rw [b.only.alternate bg.only.paired ha] at no; cases no
        · rcases shared with h | h
          · left
            unfold isShared at h ⊢
            rw [al, c]
            cases ha : w₁.alternate with
            | none => rfl
            | some a =>
              rw [ha] at h
              simp only at h ⊢
              obtain ⟨-, back⟩ := bg.only.paired f a ((alternateOf_some hw₁).trans ha)
              obtain ⟨v, hv⟩ : ∃ v, s₁.fibers[a]? = some v := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt back)⟩
              obtain ⟨v', hv', -, cv, -⟩ := b.only.links l hv (by rw [bg.only.paired.other ((alternateOf_some hw₁).trans ha)]; exact out)
              rw [hv] at h; rw [hv']
              simp only [Option.getD_some] at h ⊢
              rw [cv]; exact h
          · right
            subst h
            cases ws₁ with
            | nil => cases ht : t₁.row with
              | nil => rfl
              | node f i b' => have := b.tops; rw [ht] at this; cases this
            | cons x xs => exact nomatch waits₁.1
        · rw [partsOf_append]
          exact (List.mem_append.1 hq).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_append_right _ h)
        · refine olds.keep only₂.paired same (by rw [alternateOf_some hw₄, alternateOf_some hw₂, alt₄]) (fun c u hc hu => other c u (by rw [← alternateOf_some hw₂]; exact hc) hu)
            (fun g hg => List.mem_append_left _ (List.mem_map_of_mem (t₁.row.tops_all.subset hg))) fun d hd => ?_
          rw [partsOf_append]
          exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨d, hd, List.mem_cons_self⟩))
    obtain ⟨r₁, g₁, mk, w₂, shape, ⟨hw₂, child₂, sib₂, ret₂, alt₂, sub₂, rw₂⟩, st₂, gone₂, nodup₂, sub₂', only₂, inner₂, q₂, spares₂, other₂, same₂, before₂, alike₂, new₂, mark₂⟩ := inside
    have part₂ : partOf s₂.fibers f = partOf s.fibers f := only₂.parts f (lt_of_some hw₀)
    have out₂ : partOf s₂.fibers f ∉ r₁.parts s₂.fibers ++ partsOf s₂.fibers g₁ := by
      rw [part₂]; intro hm
      rcases sub₂' _ hm with hm | hm
      · exact f_was hm
      · have := lt₀ f (lt_of_some hw₀); omega
    have out₂' : partOf s₂.fibers f ∉ r₁.parts s₂.fibers := fun h => out₂ (List.mem_append_left _ h)
    have nodup₂' := (List.nodup_append.1 nodup₂).1
    have lt₂ : ∀ q ∈ r₁.parts s₂.fibers ++ partsOf s₂.fibers g₁, q < s₂.fibers.size := fun q hq => by
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
        exact Nat.lt_of_le_of_lt (partOf_le _ _) ((st₂.here g hg).elim fun _ h => lt_of_some h)
      · exact holds_lt gone₂ q hq
    -- the fiber is completed
    have cd := hC hc only₂.paired hw₂ child₂ st₂ (List.nodup_cons.2 ⟨out₂', nodup₂'⟩)
    obtain ⟨only', parts₃⟩ := cd.only l only₂.paired
    have only₃ : Only R (partOf s.fibers f :: was.parts s.fibers) s.fibers s₃.fibers := only₂.trans l only' fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact .inl (by rw [part₂]; exact List.mem_cons_self)
      · exact (sub₂' q (List.mem_append_left _ hq)).imp_left (List.mem_cons_of_mem _)
    have same₃ : ∀ r : Row, r.parts s₃.fibers = r.parts s₂.fibers := fun r => List.map_congr_left fun g _ => parts₃ g
    have same₃' : ∀ ds : List (Nat × Row), partsOf s₃.fibers ds = partsOf s₂.fibers ds := fun ds => by
      unfold partsOf
      rw [List.flatMap_def, List.flatMap_def]
      congr 1
      exact List.map_congr_left fun d _ => by show partOf s₃.fibers d.1 :: d.2.parts s₃.fibers = _; rw [parts₃, same₃]
    have st₃ : Stands s₃.fibers r₁ := st₂.keep fun g _ v hv => (cd.link l hv).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
    have gone₃ := (only'.holds l gone₂).2 fun q hq hm => by
      rcases List.mem_cons.1 hm with rfl | hm
      · exact out₂ (List.mem_append_right _ hq)
      · exact (List.nodup_append.1 nodup₂).2.2 q hm q hq rfl
    obtain ⟨w₃, hw₃, e₃, who₃, remains₃, drops₃, flags₃⟩ := cd.self w₂ hw₂
    simp only [FiberNode.links, Prod.mk.injEq] at e₃
    rw [hw] at hw₃; cases hw₃
    have spares₃ : Spares (f :: ms) (was.parts s.fibers) s.fibers s₃.fibers := fun g v hv no =>
      (spares₂.trans (cd.spares l) only₂.parts fun g lt m => (sub₂' _ (List.mem_append_left _ (by rw [← only₂.parts g lt] at m ⊢; exact m))).resolve_right fun h => by have := lt₀ g lt; omega) g v hv
        fun m => no ((List.mem_append.1 m).elim id fun m => by rw [List.mem_singleton.1 m]; exact List.mem_cons_self)
    have q₃ : ∀ g ∈ f :: ms, Knows Q s₃.fibers g := fun g hg => by
      rcases List.mem_cons.1 hg with rfl | hg
      · refine ⟨w, _, hw, hQ hb ready copied alike_f hw₁ hw₂ rw₂ hc hw, ?_⟩
        have alt := e₃.2.2.2.trans alt₂
        cases ha : w₀.alternate with
        | none => unfold otherOf; rw [alternateOf_some hw, alternateOf_some hw₀, alt, ha]; rfl
        | some c =>
          obtain ⟨v, hv⟩ : ∃ v, s.fibers[c]? = some v := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt (p g c ((alternateOf_some hw₀).trans ha)).2)⟩
          obtain ⟨v', hv', e, -⟩ := spares₃ c v hv (other₂ c ha)
          rw [otherOf_some hw (alt.trans ha), otherOf_some hw₀ ha, hv, hv', Option.map_some, Option.map_some, e]
      · obtain ⟨m, know⟩ := q₂ g hg
        refine know.keep only₂.paired (fun v hv => ?_) fun c v hc hv => ?_
        · by_cases ht : g ∈ r₁.tops
          · obtain ⟨v', hv', r⟩ := cd.tops g ht v hv
            exact ⟨v', hv', (congrArg (·.2.2.2) (l.links r) :), fun o q => lasts.others r (lasts.hung q)⟩
          · obtain ⟨v', hv', r⟩ := cd.others g v hv (fun e => out₂' (e ▸ List.mem_map_of_mem m)) ht
            exact ⟨v', hv', (congrArg (·.2.2.2) (l.links r) :), fun o q => lasts.others r q⟩
        · refine (cd.spares l c v hv fun e => out₂' ?_).imp fun _ h => ⟨h.1, h.2.1⟩
          rw [← List.mem_singleton.1 e, only₂.paired.other hc]; exact List.mem_map_of_mem m
    -- those behind it
    have far : ∀ q ∈ partsOf s.fibers ws, q ∉ partOf s.fibers f :: was.parts s.fibers := fun q hq m => by
      rcases List.mem_cons.1 m with rfl | m
      · exact f_ws hq
      · exact apart q m q hq rfl
    have waits₃ : Waits s₃.fibers up w.sibling ws := by rw [e₃.2.1, sib₂]; exact only₃.waits l p waits far
    have same : partsOf s₃.fibers ws = partsOf s.fibers ws := only₃.partsOf waits
    have far_ws : ∀ x ∈ ws, (∀ q ∈ partOf s.fibers x.1 :: x.2.parts s.fibers, q ∉ partOf s.fibers f :: was.parts s.fibers) ∧ x.1 < s.fibers.size ∧ Stands s.fibers x.2 := fun x hx =>
      ⟨fun q hq => far q (List.mem_flatMap.2 ⟨x, hx, hq⟩), (waits_ready waits x hx).here⟩
    obtain ⟨t₂, rfl, b, q₄⟩ := ih₂ waits₃ only₃.paired (by rw [same]; exact n_ws) fun x hx =>
      have ⟨out, lt, st⟩ := far_ws x hx
      ⟨only₃.alikeAt l p lt (out _ List.mem_cons_self) (alike_ws x hx).1, only₃.fine l p st (fun q hq => out q (List.mem_cons_of_mem _ hq)) (alike_ws x hx).2⟩
    have lt_ws := partsOf_lt waits
    have out₃ : ∀ q ∈ r₁.parts s₂.fibers ++ partsOf s₂.fibers g₁, q ∉ partsOf s₃.fibers ws := fun q hq m => by
      rw [same] at m
      rcases sub₂' q hq with hq | hq
      · exact apart q hq q m rfl
      · have := lt_ws q m; omega
    have out₃' : ∀ q ∈ r₁.parts s₃.fibers, q ∉ partsOf s₃.fibers ws := fun q hq => out₃ q (List.mem_append_left _ (by rw [← same₃]; exact hq))
    have f₃ : partOf s₃.fibers f ∉ partsOf s₃.fibers ws := by rw [same, parts₃, part₂]; exact f_ws
    obtain ⟨w₄, hw₄, r₄, c₄, b₄, t₄, a₄⟩ := b.only.links l hw f₃
    have part₄ : partOf s₄.fibers f = partOf s.fibers f := by rw [b.only.parts f (lt_of_some hw), parts₃, part₂]
    have row₄ : r₁.parts s₄.fibers = r₁.parts s₂.fibers := by rw [b.only.row st₃, same₃]
    obtain ⟨g₄, gone₄⟩ := b.only.holds l gone₃
    rw [same₃'] at g₄ gone₄
    have gone₄ := gone₄ fun q hq => out₃ q (List.mem_append_right _ hq)
    obtain ⟨row, done_, awayAll⟩ := shape t₂
    have perm : ((mk t₂).parts s₄.fibers).Perm (partOf s.fibers f :: ((r₁.parts s₂.fibers ++ partsOf s₂.fibers g₁) ++ t₂.parts s₄.fibers)) := by
      unfold Work.parts
      rw [row, awayAll, parts_node, part₄, row₄, partsOf_append, g₄, List.cons_append]
      refine .cons _ ?_
      rw [List.append_assoc, List.append_assoc]
      refine .append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    refine ⟨mk t₂, done_, ⟨by rw [row, Row.tops, b.tops]; rfl, ?_, fun i => ?_, fun d hd => ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, fun g hg no => ?_, fun g hg c ha => ?_, fun g hg => ?_,
      fun g hg v hv => ?_, fun g hg no => ?_⟩, fun g hg => ?_⟩
    · rw [row]
      exact ⟨⟨w₄, hw₄, by rw [c₄, e₃.1, child₂], by rw [b₄, first_tops waits₃ b.tops]⟩, b.only.stands l st₃ out₃', b.stands⟩
    · rw [row]
      refine ⟨⟨w₄, hw₄, by rw [t₄, e₃.2.2.1, ret₂]⟩, b.only.returns l ?_ out₃', b.returns fun x hx => ?_⟩
      · exact cd.returns l st₂ (inner₂ (i _ List.mem_cons_self)) (not_in out₂') (fun _ h => h) (fun _ _ h => h) (nodup_of_parts nodup₂')
      · exact only₃.inner l (i x (List.mem_cons_of_mem _ hx)) fun q hq => far q (List.mem_flatMap.2 ⟨x, hx, List.mem_cons_of_mem _ hq⟩)
    · rw [awayAll] at hd
      rcases List.mem_append.1 hd with hd | hd
      · exact gone₄ d hd
      · exact b.away d hd
    · refine mark₂ s₄.fibers w₄ t₂ hw₄ (a₄.trans e₃.2.2.2) (fun gone d => Drops.of_marks (l.marks r₄) (drops₃ gone d)) (fun mask => ?_) (fun g v hv hg => ?_) (fun c v hc hv => ?_) b.marked
      · rw [(marks_same (l.marks r₄)).2.1]; exact flags₃ sub₂ mask
      · obtain ⟨v', hv', e⟩ := cd.marks l (fun e => out₂ (e ▸ hg)) hv
        obtain ⟨u', hu', cu, su, au⟩ := cd.link l hv
        rw [hv'] at hu'; cases hu'
        obtain ⟨v'', hv'', r, c'', s'', -, a''⟩ := b.only.links l hv' (by rw [parts₃]; exact out₃ _ hg)
        exact ⟨v'', hv'', (l.marks r).trans e, c''.trans cu, s''.trans su, a''.trans au⟩
      · obtain ⟨v', hv', cv, -⟩ := cd.link l hv
        obtain ⟨v'', hv'', -, c'', -⟩ := b.only.links l hv' (by rw [parts₃, only₂.paired.other ((alternateOf_some hw₂).trans hc), ← parts₃]; exact f₃)
        exact ⟨v'', hv'', c''.trans cv⟩
    · rw [perm.nodup_iff, List.nodup_cons, List.mem_append, not_or, List.nodup_append]
      refine ⟨⟨by rw [← part₂]; exact out₂, fun m => ?_⟩, nodup₂, b.nodup, fun q hq q' hq' e => ?_⟩
      · rcases b.parts _ m with m | m
        · rw [same] at m; exact f_ws m
        · have := lt₀ f (lt_of_some hw₀); have := only₃.size; omega
      · subst e
        rcases b.parts _ hq' with m | m
        · exact out₃ q hq m
        · have := lt₂ q hq; have := cd.size; omega
    · have hq := perm.mem_iff.1 hq
      rw [partsOf_cons]
      simp only [List.mem_cons, List.mem_append] at hq ⊢
      rcases hq with rfl | hq | hq
      · exact .inl (.inl rfl)
      · exact (sub₂' q (List.mem_append.2 hq)).imp_left fun h => .inr (.inl h)
      · rcases b.parts q hq with h | h
        · exact .inl (.inr (.inr (by rw [same] at h; exact h)))
        · exact .inr (Nat.le_trans only₃.size h)
    · have whole : Only R (partsOf s.fibers ((f, was) :: ws)) s.fibers s₃.fibers := only₃.mono fun q hq => by
        rw [partsOf_cons]
        exact .inl ((List.mem_cons.1 hq).elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
      exact whole.trans l b.only fun q hq => .inl (by rw [same] at hq; rw [partsOf_cons]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hq))
    · rw [done_, ← List.cons_append]
      have all : insidesOf s.fibers ((f, was) :: ws) = was.parts s.fibers ++ insidesOf s.fibers ws := rfl
      have first : Spares (f :: ms) (insidesOf s.fibers ((f, was) :: ws)) s.fibers s₃.fibers := fun g v hv no =>
        (spares₃ g v hv no).imp fun _ h => ⟨h.1, h.2.1, fun m => h.2.2 fun h => m (by rw [all]; exact List.mem_append_left _ h)⟩
      exact first.trans b.spares only₃.parts fun g _ m => by rw [all]; exact List.mem_append_right _ (by rw [only₃.insides waits] at m; exact m)
    · rw [row, Row.all] at hg
      simp only [done_, List.mem_cons, List.mem_append, not_or] at hg no
      rcases hg with h | h | h
      · exact (no.1 h).elim
      · exact ⟨_, List.mem_cons_self, same₂ g h no.2.1⟩
      · exact (b.same g h no.2.2).imp fun x h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    · simp only [done_, List.mem_cons, List.mem_append] at hg
      rcases hg with rfl | hg | hg
      · exact ⟨_, List.mem_cons_self, .inl (by rw [alternateOf_some hw₀, ← alt₂, ← e₃.2.2.2, ← a₄, ← alternateOf_some hw₄]; exact ha)⟩
      · refine ⟨_, List.mem_cons_self, .inr (before₂ g hg c ?_)⟩
        have m := (q₂ g hg).1
        obtain ⟨v, hv⟩ := st₂.here g m
        obtain ⟨v', hv', -, -, a⟩ := cd.link l hv
        obtain ⟨v'', hv'', -, -, -, -, a'⟩ := b.only.links l hv' (out₃' _ (List.mem_map_of_mem m))
        rw [alternateOf_some hv, ← a, ← a', ← alternateOf_some hv'']; exact ha
      · obtain ⟨x, hx, h⟩ := b.before g hg c ha
        refine ⟨x, List.mem_cons_of_mem _ hx, h.imp_left fun h => ?_⟩
        have ⟨out, lt, _⟩ := far_ws x hx
        obtain ⟨v', hv', -, -, -, -, a⟩ := only₃.links l (Array.getElem?_eq_getElem lt) (out _ List.mem_cons_self)
        rw [alternateOf_some (Array.getElem?_eq_getElem lt), ← a, ← alternateOf_some hv']; exact h
    · rw [row, Row.all, List.mem_cons, List.mem_append] at hg
      rcases hg with rfl | hg | hg
      · -- the fiber itself: what is shown of the other one has stayed
        intro w' v hw' hv
        cases hw'.symm.trans hw₄
        have same : w₄.alternate = w₀.alternate := a₄.trans (e₃.2.2.2.trans alt₂)
        cases ha : w₀.alternate with
        | none => rw [otherOf, alternateOf_some hw', same, ha] at hv; cases hv
        | some c =>
          have hc := (alternateOf_some hw₀).trans ha
          obtain ⟨u, hu⟩ : ∃ u, s.fibers[c]? = some u := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt (p g c hc).2)⟩
          obtain ⟨k, n⟩ := alike_f w₀ u hw₀ (by rw [otherOf_some hw₀ ha]; exact hu)
          obtain ⟨u₃, hu₃, e, -⟩ := spares₃ c u hu (other₂ c ha)
          obtain ⟨u₄, hu₄, r⟩ := b.only.others c u₃ hu₃ (by rw [only₃.paired.other (f := g) (by rw [alternateOf_some hw, e₃.2.2.2, alt₂, ha])]; exact f₃)
          rw [otherOf_some hw' (same.trans ha), hu₄] at hv; cases hv
          have shown : Alike u v := .of ((l.shown r).trans e)
          have remains : Remains w₀ w₄ := who₁.trans ((l.remains rw₂).trans ((remains₃ (by rw [alt₂, ha]; rfl)).trans (l.remains r₄)))
          exact ⟨shown.symm.trans (k.remains n (by rw [ha]; rfl) remains), shown.hasNode n⟩
      · -- what is in it
        have m : partOf s₂.fibers g ∈ r₁.parts s₂.fibers := List.mem_map_of_mem hg
        obtain ⟨v, hv⟩ := st₂.here g hg
        refine b.only.alikeAt l only₃.paired (lt_of_some (cd.link l hv).choose_spec.1) (out₃' _ (List.mem_map_of_mem hg)) ((alike₂ g hg).keep only₂.paired (fun w hw => ?_) (fun c v hc hv => ?_)
          (lt_of_some hv))
        · obtain ⟨w', hw', -, -, a⟩ := cd.link l hw
          obtain ⟨_, hw₁, e, -⟩ := cd.spares l g w hw fun e => out₂' (List.mem_singleton.1 e ▸ m)
          cases hw'.symm.trans hw₁
          exact ⟨w', hw', a, e⟩
        · exact (cd.spares l c v hv fun e => out₂' (by rw [← List.mem_singleton.1 e, only₂.paired.other hc]; exact m)).imp fun _ h => ⟨h.1, h.2.1⟩
      · exact b.alike g hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · rw [hw₀] at hv; cases hv
        exact ⟨w₄, hw₄, who₁.toIsFor.trans ((l.remains rw₂).toIsFor.trans (who₃.trans (l.remains r₄).toIsFor))⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
        obtain ⟨v', hv', r⟩ := only₃.others x.1 v hv (far _ (List.mem_flatMap.2 ⟨x, hx, List.mem_cons_self⟩))
        obtain ⟨u, hu, t⟩ := b.who x.1 hg v' hv'
        exact ⟨u, hu, (l.remains r).toIsFor.trans t⟩
    · simp only [done_, List.mem_cons, List.mem_append] at hg
      rcases hg with rfl | hg | hg
      · exact .inl List.mem_cons_self
      · refine .inr (new₂ g hg ?_)
        have m := (q₂ g hg).1
        obtain ⟨v, hv⟩ := st₂.here g m
        obtain ⟨v', hv', -, -, a⟩ := cd.link l hv
        obtain ⟨v'', hv'', -, -, -, -, a'⟩ := b.only.links l hv' (out₃' _ (List.mem_map_of_mem m))
        rw [alternateOf_some hv, ← a, ← a', ← alternateOf_some hv'']; exact no
      · exact (b.new g hg no).imp (List.mem_cons_of_mem _) (Nat.le_trans only₃.size)
    · rw [← List.cons_append] at hg
      rcases List.mem_append.1 hg with hg | hg
      · have lt : g < s₃.fibers.size ∧ partOf s₃.fibers g ∉ partsOf s₃.fibers ws := by
          obtain ⟨v, _, hv, -⟩ := q₃ g hg
          refine ⟨lt_of_some hv, ?_⟩
          rcases List.mem_cons.1 hg with rfl | hg
          · exact f₃
          · exact out₃' _ (List.mem_map_of_mem (q₂ g hg).1)
        refine (q₃ g hg).keep only₃.paired (fun v hv => ?_) fun c v hc hv => ?_
        · obtain ⟨v', hv', r⟩ := b.only.others g v hv lt.2
          exact ⟨v', hv', (congrArg (·.2.2.2) (l.links r) :), fun o q => lasts.others r q⟩
        · exact (b.only.others c v hv (by rw [only₃.paired.other hc]; exact lt.2)).imp fun _ h => ⟨h.1, l.shown h.2⟩
      · exact q₄ g hg

end

/-! ## An example -/

/-- A root and an element that wait for a render: the root is shown already, with the element in it. -/
private def waiting : Array FiberNode := #[{ tag := 3, child := some 1, alternate := some 2 }, { tag := 5, return_ := some 0 }, { tag := 3, child := some 1, alternate := some 0 }]

example : Waits waiting none (some 2) [(2, .node 1 .nil .nil)] :=
  ⟨rfl, ⟨.other (c := 0) rfl ⟨⟨rfl, rfl⟩, rfl⟩ rfl rfl rfl rfl (by simp [Stands, Row.first, waiting]), fun _ _ h h' => by cases h; cases h'; rfl⟩, _, rfl, rfl, rfl⟩
-- To complete the root and leave the element with the other root isn't allowed.
example : ¬ Completed (· = ·) waiting 2 (.node 1 .nil .nil) waiting := fun h => by
  obtain ⟨w, hw, e⟩ := h.tops 1 List.mem_cons_self { tag := 5, return_ := some 0 } rfl
  obtain rfl : { tag := 5, return_ := some 0 } = w := by simpa [waiting] using hw
  simp at e

/-- A render that has gone through a root with a component, from which a text has gone, and has skipped an element in it -/
private def rendered : Work := .through 0 [] [] (.through 1 [(7, .nil)] [] (.skipped 2 (.node 3 .nil .nil) .nil) .nil) .nil

#guard rendered.row = .node 0 (.node 1 (.node 2 (.node 3 .nil .nil) .nil) .nil) .nil
-- The render has looked at the element, but not at what is in it.
#guard rendered.done = [0, 1, 2] ∧ rendered.gone = [(7, .nil)]

end ReactDom.Client.Tree
