import ReactDom.Client.Tree.Pages
import ReactDom.Client.Tree.Unmounts

/-!
# From one render to the next

What is shown between two events of a page is a tree of fibers (`Shown`): from the root on all pointers are right, each part of the page is there once, and where a part has two fibers they are alike.
Here is why that's true again after each render and its commit, whatever is in the page.

- **`Shown.begins`**: a render begins with the other fiber of the root. It waits with all that is in the root (`Begins`), and that's what `Works.built` asks for.
- **`Built.shown`**: the tree that comes out of the render is one again. The commit makes it the one that is shown.
- **`Shown.moved`**, **`Shown.unmounted`** and **`Shown.asWas`**: so it stays in each phase of the commit, and for all that happens between two events.
- It's true of a new root (`createRoot_shown`), and what a page does in an event, or in an effect, keeps it (`Calmly.shown`).

So whoever proves something of a page goes from one event to the next with `Shown`. What a fiber has from the one before is for `Q` in `Works.built` to say.
-/

namespace ReactDom.Client.Tree

variable {R : FiberNode → FiberNode → Prop} {W : Type} {ps : List Nat} {fs fs' : Array FiberNode} {root f : Nat} {r : Row}

/-- The root is shown with the row `r` in it. -/
structure Shown (fs : Array FiberNode) (root : Nat) (r : Row) : Prop where
  stands : Stands fs (.node root r .nil)
  returns : Returns fs none (.node root r .nil)
  paired : Paired fs
  /-- Each part of the page is there once. -/
  nodup : ((Row.node root r .nil).parts fs).Nodup
  /-- Where a part has two fibers, they are alike, and each element has its node. -/
  fine : Fine fs (.node root r .nil)
  tag : ∀ w, fs[root]? = some w → w.tag = 3
  /-- Nothing is around the other fiber of the root either. -/
  other : ∀ v, otherOf fs root = some v → v.return_ = none

/-- What isn't about the parts that are shown leaves it alone. -/
theorem Shown.only (l : Leaves R) (h : Shown fs root r) (o : Only R ps fs fs') (out : ∀ q ∈ (Row.node root r .nil).parts fs, q ∉ ps) : Shown fs' root r := by
  obtain ⟨⟨w, hw, -⟩, -⟩ := id h.stands
  have here : partOf fs root ∉ ps := out _ (by rw [parts_node]; exact List.mem_cons_self)
  refine ⟨o.stands l h.stands out, o.returns l h.returns out, o.paired, by rw [o.row h.stands]; exact h.nodup, o.fine l h.paired h.stands out h.fine, fun w' hw' => ?_, fun v' hv' => ?_⟩
  · obtain ⟨_, hw₁, r⟩ := o.others root w hw here
    cases hw'.symm.trans hw₁
    exact (l.tag r).trans (h.tag w hw)
  · obtain ⟨w', hw', -⟩ := o.others root w hw here
    obtain ⟨_, v, -, hv, -, r⟩ := o.both l h.paired (lt_of_some hw) here hw' hv'
    exact (congrArg (·.2.2.1) (l.links r) :).trans (h.other v hv)

theorem AsWas.only (h : AsWas fs fs') (p : Paired fs) : Only Settled [] fs fs' :=
  have same := parts_same h.alternates
  ⟨Nat.le_of_eq h.size.symm, same.2 p, fun n _ => same.1 n, fun n w hw _ => h.same n w hw⟩

/-- Between two events nothing else changes in the fibers than their lanes, and what a ref leaves there. -/
theorem Shown.asWas (h : Shown fs root r) (a : AsWas fs fs') : Shown fs' root r := h.only settled_leaves (a.only h.paired) fun _ _ => List.not_mem_nil

/-- So what a page calls in an event, or in an effect, keeps the tree. `J` is what has to be true of the page for that, and stays true. -/
theorem Calmly.shown {α : Type} {J : Store W → Prop} {x : React W α} (h : Calmly J x) : Keeps (fun s => J s ∧ Shown s.fibers root r) x := fun s e s' i run =>
  have ⟨j, a⟩ := h s e s' i.1 run
  ⟨j, i.2.asWas a⟩

/-- Nothing is in a new root. -/
theorem createRoot_shown (page : W) : Shown (createRoot page).fibers 0 .nil := by
  have alone : ∀ g, alternateOf (createRoot page).fibers g = none := fun g => by cases g <;> rfl
  have only : ∀ (g : Nat) (w : FiberNode), (createRoot page).fibers[g]? = some w → w = ({ tag := 3 } : FiberNode) := fun g w h => by
    cases g with
    | zero => cases h; rfl
    | succ n => cases h
  refine ⟨⟨⟨_, rfl, rfl, rfl⟩, trivial, trivial⟩, ⟨⟨_, rfl, rfl⟩, trivial, trivial⟩, fun g a h => (by rw [alone] at h; cases h), by simp [Row.parts, Row.all],
    fun g _ => ⟨fun w v _ h => ?_, fun w h => ?_⟩, fun w h => by rw [only 0 w h], fun v h => ?_⟩
  · rw [otherOf, alone] at h; cases h
  · rw [only g w h]; exact .inr (by decide)
  · rw [otherOf, alone] at h; cases h

/-! ## A render begins -/

/-- As a render begins: `f` is the other fiber of the root, and has the same in it as that one. -/
structure Begins (fs : Array FiberNode) (root f : Nat) (r : Row) : Prop where
  shown : Shown fs root r
  other : alternateOf fs f = some root
  waits : Waits fs none (some f) [(f, r)]

/-- That's all that `Works.built` needs to know before. -/
theorem Begins.ready (h : Begins fs root f r) : Waits fs none (some f) [(f, r)] ∧ Paired fs ∧ (partsOf fs [(f, r)]).Nodup ∧ (∀ x ∈ [(f, r)], AlikeAt fs x.1 ∧ Fine fs x.2) ∧ ∀ x ∈ [(f, r)],
    Inner fs x.2 := by
  have p := h.shown.paired
  have n := h.shown.nodup
  rw [parts_node, p.other h.other] at n
  have back := (p f root h.other).2
  refine ⟨h.waits, p, n, fun x hx => ?_, fun x hx => ?_⟩ <;> cases List.mem_singleton.1 hx
  · refine ⟨fun w v hw hv => ?_, fun g hg => h.shown.fine g (List.mem_cons_of_mem _ (List.mem_append_left _ hg))⟩
    obtain ⟨⟨v', hv', -⟩, -⟩ := id h.shown.stands
    obtain ⟨alike, has⟩ := h.shown.fine root List.mem_cons_self
    rw [otherOf, h.other] at hv
    cases hv'.symm.trans hv
    obtain ⟨a, -⟩ := alike v w hv' (by rw [otherOf, back]; exact hw)
    exact ⟨a.symm, has v hv'⟩
  · exact h.shown.returns.2.1.inner

/-- `createWorkInProgress` only touches the two fibers of one part. -/
theorem wip_only {s : Store W} (p : Paired s.fibers) {c : Nat} {v : FiberNode} (hv : s.fibers[c]? = some v) (props : Val) : ∃ g fs₁ own, Gives (createWorkInProgress c props) s g (s.put fs₁) ∧
    Only (· = ·) [partOf s.fibers c] s.fibers fs₁ ∧ fs₁[c]? = some { v with alternate := some g } ∧ fs₁[g]? = some (wip c v own props) ∧
    (v.alternate = some g ∧ s.fibers[g]? = some own ∨ v.alternate = none ∧ s.fibers.size ≤ g ∧ own = { v with return_ := none }) := by
  obtain ⟨g, fs₁, own, run, size, ltg, new, gc, hc, hown, hg, others⟩ := wip_gives p hv props
  have ltc := lt_of_some hv
  have alt_c : alternateOf fs₁ c = some g := alternateOf_some hc
  have alt_g : alternateOf fs₁ g = some c := alternateOf_some hg
  have alt : ∀ n, n ≠ g → n ≠ c → n < s.fibers.size → alternateOf fs₁ n = alternateOf s.fibers n := fun n h h' lt => by unfold alternateOf; rw [others n h h' lt]
  have at_g : g < s.fibers.size → alternateOf s.fibers c = some g ∧ alternateOf s.fibers g = some c := fun lt => by
    rcases hown with ⟨a, -⟩ | ⟨-, le, -⟩
    · have := (alternateOf_some hv).trans a; exact ⟨this, (p c g this).2⟩
    · omega
  refine ⟨g, fs₁, own, run, ⟨size, fun n a ha => ?_, fun n lt => ?_, fun n w hw out => ?_⟩, hc, hg, hown⟩
  · by_cases h : n = g
    · subst h; rw [alt_g] at ha; cases ha; exact ⟨gc.symm, alt_c⟩
    · by_cases h' : n = c
      · subst h'; rw [alt_c] at ha; cases ha; exact ⟨gc, alt_g⟩
      · have lt : n < s.fibers.size := Nat.lt_of_not_le fun le => h (new n le (alternateOf_lt ha))
        rw [alt n h h' lt] at ha
        obtain ⟨ne, back⟩ := p n a ha
        refine ⟨ne, ?_⟩
        have ag : a ≠ g := fun e => by subst e; have := (at_g (alternateOf_lt back)).2; rw [back] at this; exact h' (Option.some.inj this)
        have ac : a ≠ c := fun e => by
          subst e
          rcases hown with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [alternateOf_some hv, e] at back <;> cases back
          exact h rfl
        rw [alt a ag ac (alternateOf_lt back), back]
  · by_cases h : n = g
    · subst h; simp only [partOf, alt_g, (at_g lt).2]
    · by_cases h' : n = c
      · subst h'
        rcases hown with ⟨a, -⟩ | ⟨a, le, -⟩ <;> simp only [partOf, alt_c, alternateOf_some hv, a]
        omega
      · simp only [partOf, alt n h h' lt]
  · have h' : n ≠ c := fun e => out (by rw [e]; exact List.mem_cons_self)
    have h : n ≠ g := fun e => out (by subst e; rw [p.other (at_g (lt_of_some hw)).1]; exact List.mem_cons_self)
    exact ⟨w, by rw [others n h h' (lt_of_some hw), hw], rfl⟩

/-- spec 031 FR9: **a render begins with the tree that is shown.** The other fiber of the root waits with all that is in the root. -/
theorem Shown.begins {s : Store W} (h : Shown s.fibers root r) : ∃ f fs₁, Gives (createWorkInProgress root .null) s f (s.put fs₁) ∧ Only (· = ·) [partOf s.fibers root] s.fibers fs₁ ∧
    Begins fs₁ root f r := by
  obtain ⟨⟨v, hv, child, sibling⟩, st, -⟩ := id h.stands
  obtain ⟨⟨v', hv', ret⟩, rt, -⟩ := id h.returns
  cases hv.symm.trans hv'
  obtain ⟨g, fs₁, own, run, only, hc, hg, hown⟩ := wip_only h.paired hv .null
  have n := h.nodup
  rw [parts_node, List.nodup_cons, List.mem_append, not_or] at n
  have out : ∀ q ∈ r.parts s.fibers, q ∉ [partOf s.fibers root] := fun q hq m => n.1.1 (List.mem_singleton.1 m ▸ hq)
  have part : partOf fs₁ root = partOf s.fibers root := only.parts root (lt_of_some hv)
  have row := only.row st
  have stands := only.stands same_leaves st out
  obtain ⟨alike, has⟩ := h.fine root List.mem_cons_self
  -- the two fibers of the root
  have own_ : Alike v own ∧ own.return_ = none := by
    rcases hown with ⟨a, ho⟩ | ⟨-, -, rfl⟩
    · have ho := (otherOf_some hv a).trans ho
      exact ⟨(alike v own hv ho).1.symm, h.other own ho⟩
    · exact ⟨⟨rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩
  have like : Alike v (wip root v own .null) := ⟨own_.1.tag, own_.1.key, own_.1.type, own_.1.node⟩
  have alt_g : alternateOf fs₁ g = some root := alternateOf_some hg
  have alt_c : alternateOf fs₁ root = some g := alternateOf_some hc
  refine ⟨g, fs₁, run, only, ⟨⟨⟨_, hc, child, sibling⟩, stands, trivial⟩, ⟨⟨_, hc, ret⟩, only.returns same_leaves rt out, trivial⟩, only.paired, ?_, fun x hx => ?_, fun w hw => ?_, fun u hu => ?_⟩,
    alt_g,
    ⟨rfl, ⟨.other hg ⟨⟨rfl, ?_⟩, rfl⟩ rfl hc child child stands, fun w u hw hu => ?_⟩, _, hg, own_.2, sibling⟩⟩
  · rw [parts_node, part, row]; exact (parts_node s.fibers root r .nil) ▸ h.nodup
  · rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨fun w u hw hu => ?_, fun w hw => ?_⟩ <;> cases hc.symm.trans hw
      · rw [otherOf, alt_c] at hu
        cases hg.symm.trans hu
        exact ⟨⟨like.tag.symm, like.key.symm, like.type.symm, like.symm.node⟩, like.hasNode (has v hv)⟩
      · exact has v hv
    · simp only [Row.all, List.append_nil] at hx
      exact only.fine same_leaves h.paired st out (fun g hg => h.fine g (List.mem_cons_of_mem _ (List.mem_append_left _ hg))) x hx
  · cases hc.symm.trans hw; exact h.tag v hv
  · rw [otherOf, alt_c] at hu
    cases hg.symm.trans hu
    exact own_.2
  · show overlaps (v.flags &&& 1206910976) 16 = false
    rw [overlaps, Nat.and_assoc, show 1206910976 &&& 16 = 0 from rfl, Nat.and_zero]; rfl
  · rw [otherOf, alt_g] at hu
    cases hg.symm.trans hw; cases hc.symm.trans hu; rfl

/-- And so it is as long as only lanes change. -/
theorem Begins.only (l : Leaves R) (h : Begins fs root f r) (o : Only R ps fs fs') (out : ∀ q ∈ (Row.node root r .nil).parts fs, q ∉ ps) : Begins fs' root f r := by
  obtain ⟨-, p, -⟩ := h.ready
  have part := p.other h.other
  obtain ⟨⟨-, -⟩, w, hw, -⟩ := h.waits.2
  rw [parts_node, part] at out
  refine ⟨h.shown.only l o (by rw [parts_node, part]; exact out), ?_, o.waits l p h.waits out⟩
  obtain ⟨w', hw', -, -, -, -, a⟩ := o.links l hw (out _ List.mem_cons_self)
  rw [alternateOf_some hw', a, ← alternateOf_some hw]; exact h.other

/-! ## A render is through -/

/-- spec 031 FR9: **what a render makes is a tree as it is shown.** Its root is the other fiber `f` of the root, and the commit finds all that it needs (`Rendered`). One condition is left: each fiber
that the render has gone through has its node now (`HasNode`), which it gets in `completeWork`. -/
theorem Built.shown {t : Work} (b : Built R fs none [(f, r)] fs' t) (h : Begins fs root f r) (nodes : ∀ g ∈ t.done, ∀ w, fs'[g]? = some w → w.HasNode) :
    ∃ r', t.row = .node f r' .nil ∧ Rendered fs' t ∧ Shown fs' f r' ∧ alternateOf fs' f = some root := by
  obtain ⟨waits, p, n, -, inner⟩ := h.ready
  have rendered := b.rendered inner
  obtain ⟨⟨v, hv, -⟩, -⟩ := id h.shown.stands
  obtain ⟨⟨v', hv', ret⟩, -⟩ := id h.shown.returns
  cases hv.symm.trans hv'
  obtain ⟨w, hw⟩ : ∃ w, fs[f]? = some w := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt h.other)⟩
  obtain ⟨w', hw', who⟩ := b.who f List.mem_cons_self w hw
  have other : alternateOf fs' f = some root := by rw [alternateOf_some hw', who.other, ← alternateOf_some hw]; exact h.other
  obtain ⟨r', top⟩ : ∃ r', t.row = .node f r' .nil := by
    have tops := b.tops
    cases ht : t.row with
    | nil => rw [ht] at tops; cases tops
    | node g inside behind =>
      rw [ht] at tops
      cases behind with
      | nil => cases tops; exact ⟨inside, rfl⟩
      | node _ _ _ => cases tops
  have nodup := (List.nodup_append.1 rendered.nodup).1
  have mem : f ∈ t.row.all := by rw [top]; exact List.mem_cons_self
  refine ⟨r', top, rendered, ⟨top ▸ rendered.stands, top ▸ rendered.returns, rendered.paired, top ▸ nodup, top ▸ fun g hg => ⟨b.alike g hg, fun u hu => ?_⟩, fun u hu => ?_, fun u hu => ?_⟩, other⟩
  · by_cases hd : g ∈ t.done
    · exact nodes g hd u hu
    · obtain ⟨x, hx, hg⟩ := b.same g hg hd
      cases List.mem_singleton.1 hx
      have mem : g ∈ (Row.node root r .nil).all := List.mem_cons_of_mem _ (List.mem_append_left _ hg)
      obtain ⟨u₀, hu₀⟩ := h.shown.stands.here g mem
      obtain ⟨_, hu₁, e, -⟩ := b.spares g u₀ hu₀ hd
      cases hu.symm.trans hu₁
      exact (Alike.of e).hasNode ((h.shown.fine g mem).2 u₀ hu₀)
  · cases hw'.symm.trans hu
    have tag : w.tag = 3 := (((h.ready.2.2.2.1 _ List.mem_cons_self).1 w v hw (by rw [otherOf, h.other]; exact hv)).1.tag).trans (h.shown.tag v hv)
    rw [who.sameTag (.inl (by omega)), tag]
  · -- the root that was shown before hasn't been begun
    have no : root ∉ t.done := fun m => (rendered.paired f root other).1 (of_nodup_map nodup root (done_all _ root m) f mem (rendered.paired.other other))
    obtain ⟨_, hu₁, -, up⟩ := b.spares root v hv no
    rw [otherOf, other] at hu
    cases hu.symm.trans hu₁
    refine (up fun m => ?_).trans ret
    have n := h.shown.nodup
    rw [parts_node, List.nodup_cons, List.mem_append, not_or] at n
    simp only [insidesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil] at m
    exact n.1.1 m

/-! ## And then its commit -/

/-- While the DOM changes. All that has gone is cut off, and that's nothing of what is shown. -/
theorem Shown.moved (h : Shown fs root r) (m : Moved (Row.node root r .nil).all fs fs') : Shown fs' root r := by
  have parts := (parts_same m.alternates).1
  have at_ : ∀ g w, fs[g]? = some w → ∃ w', fs'[g]? = some w' ∧ Alike w w' ∧ (w'.return_ = w.return_ ∨ w'.return_ = none) := fun g w hw => by
    obtain ⟨w', _, hw', e, -⟩ := m.same g w hw
    exact ⟨w', hw', e.alike, e.up⟩
  have back : ∀ g w', fs'[g]? = some w' → ∃ w, fs[g]? = some w ∧ Alike w w' ∧ (w'.return_ = w.return_ ∨ w'.return_ = none) := fun g w' hw' => by
    obtain ⟨w, hw⟩ : ∃ w, fs[g]? = some w := ⟨_, Array.getElem?_eq_getElem (by rw [← m.size]; exact lt_of_some hw')⟩
    obtain ⟨_, hw₁, r⟩ := at_ g w hw
    cases hw'.symm.trans hw₁
    exact ⟨w, hw, r⟩
  refine ⟨m.stands h.stands, m.returns h.returns fun _ h => h, (parts_same m.alternates).2 h.paired, ?_, fun g hg => ⟨fun w' v' hw' hv' => ?_, fun w' hw' => ?_⟩, fun w' hw' => ?_, fun v' hv' => ?_⟩
  · rw [show (Row.node root r .nil).parts fs' = _ from List.map_congr_left fun g _ => parts g]; exact h.nodup
  · obtain ⟨w, hw, a, -⟩ := back g w' hw'
    rw [otherOf, m.alternates] at hv'
    obtain ⟨c, hc, hv'⟩ := Option.bind_eq_some_iff.1 hv'
    obtain ⟨v, hv, a', -⟩ := back c v' hv'
    obtain ⟨k, n⟩ := (h.fine g hg).1 w v hw (by rw [otherOf, hc]; exact hv)
    exact ⟨a'.symm.trans (k.trans a), a'.hasNode n⟩
  · obtain ⟨w, hw, a, -⟩ := back g w' hw'
    exact a.hasNode ((h.fine g hg).2 w hw)
  · obtain ⟨w, hw, a, -⟩ := back root w' hw'
    exact a.tag.trans (h.tag w hw)
  · rw [otherOf, m.alternates] at hv'
    obtain ⟨c, hc, hv'⟩ := Option.bind_eq_some_iff.1 hv'
    obtain ⟨v, hv, -, up⟩ := back c v' hv'
    have := h.other v (by rw [otherOf, hc]; exact hv)
    exact up.elim (fun e => e.trans this) id

/-- While the effects of what has gone are cleaned up. Then those fibers are taken apart, and so is the chain of fibers that was in a fiber before. -/
theorem Shown.unmounted {J : Store W → Prop} {s u : Store W} {t : Work} (h : Shown s.fibers root r) (top : t.row = .node root r .nil) (i : Unmounting J s t u) : Shown u.fibers root r := by
  have there : ∀ g ∈ (Row.node root r .nil).all, ∀ w, s.fibers[g]? = some w → ∃ w', u.fibers[g]? = some w' ∧ Settled w w' := fun g hg => i.there g (top ▸ hg)
  have others : ∀ g ∈ (Row.node root r .nil).all, ∀ c v, alternateOf s.fibers g = some c → s.fibers[c]? = some v → ∃ v', u.fibers[c]? = some v' ∧ v'.alone = v.alone := fun g hg c v hc hv =>
    i.others c v hv (by rw [h.paired.other hc, top]; exact List.mem_map_of_mem hg)
  have alternates : ∀ g ∈ (Row.node root r .nil).all, alternateOf u.fibers g = alternateOf s.fibers g := fun g hg => by
    obtain ⟨w, hw⟩ := h.stands.here g hg
    obtain ⟨w', hw', e⟩ := there g hg w hw
    rw [alternateOf_some hw, alternateOf_some hw', e.alternate]
  have both : ∀ g ∈ (Row.node root r .nil).all, ∀ w' v', u.fibers[g]? = some w' → otherOf u.fibers g = some v' →
      ∃ w v, s.fibers[g]? = some w ∧ otherOf s.fibers g = some v ∧ Alike w w' ∧ Alike v v' ∧ v'.return_ = v.return_ := fun g hg w' v' hw' hv' => by
    obtain ⟨w, hw⟩ := h.stands.here g hg
    obtain ⟨_, hw₁, e⟩ := there g hg w hw
    cases hw'.symm.trans hw₁
    rw [otherOf, alternates g hg] at hv'
    obtain ⟨c, hc, hv'⟩ := Option.bind_eq_some_iff.1 hv'
    obtain ⟨v, hv⟩ : ∃ v, s.fibers[c]? = some v := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt (h.paired g c hc).2)⟩
    obtain ⟨_, hv₁, e'⟩ := others g hg c v hc hv
    cases hv'.symm.trans hv₁
    obtain ⟨a, up, -⟩ := alone_same e'
    exact ⟨w, v, hw, by rw [otherOf, hc]; exact hv, settled_leaves.alike e, a, up⟩
  refine ⟨h.stands.keep fun g hg w hw => ?_, h.returns.keep fun g hg w hw => ?_, i.paired, ?_, fun g hg => ⟨fun w' v' hw' hv' => ?_, fun w' hw' => ?_⟩, fun w' hw' => ?_, fun v' hv' => ?_⟩
  · obtain ⟨w', hw', e⟩ := there g hg w hw
    exact ⟨w', hw', by rw [e.1], by rw [e.1]⟩
  · obtain ⟨w', hw', e⟩ := there g hg w hw
    exact ⟨w', hw', by rw [e.1]⟩
  · rw [show (Row.node root r .nil).parts u.fibers = _ from List.map_congr_left fun g hg => by unfold partOf; rw [alternates g hg]]; exact h.nodup
  · obtain ⟨w, v, hw, hv, a, a', -⟩ := both g hg w' v' hw' hv'
    obtain ⟨k, n⟩ := (h.fine g hg).1 w v hw hv
    exact ⟨a'.symm.trans (k.trans a), a'.hasNode n⟩
  · obtain ⟨w, hw⟩ := h.stands.here g hg
    obtain ⟨_, hw₁, e⟩ := there g hg w hw
    cases hw'.symm.trans hw₁
    exact (settled_leaves.alike e).hasNode ((h.fine g hg).2 w hw)
  · obtain ⟨w, hw⟩ := h.stands.here root List.mem_cons_self
    obtain ⟨_, hw₁, e⟩ := there root List.mem_cons_self w hw
    cases hw'.symm.trans hw₁
    exact e.tag.trans (h.tag w hw)
  · obtain ⟨w', hw'⟩ : ∃ w', u.fibers[root]? = some w' := by
      obtain ⟨w, hw⟩ := h.stands.here root List.mem_cons_self
      exact (there root List.mem_cons_self w hw).imp fun _ h => h.1
    obtain ⟨w, v, -, hv, -, -, up⟩ := both root List.mem_cons_self w' v' hw' hv'
    exact up.trans (h.other v hv)

/-! ## An example -/

/-- The root (0) is shown, and an element is in it (1). The other fiber of the root (2) has another one in it, for the same part. -/
private def page : Array FiberNode := #[{ tag := 3, child := some 1, alternate := some 2 }, { tag := 5, return_ := some 0, stateNode := some 1, alternate := some 3 },
  { tag := 3, child := some 3, alternate := some 0 }, { tag := 5, return_ := some 2, stateNode := some 1, alternate := some 1 }]

private theorem page_paired : Paired page := fun g a h => by
  match g with
  | 0 | 1 | 2 | 3 => cases h; exact ⟨by decide, rfl⟩
  | _ + 4 => cases h

example : Shown page 0 (.node 1 .nil .nil) := by
  have all : ∀ w ∈ page.toList, w.HasNode := by simp [page, FiberNode.HasNode]
  refine ⟨⟨⟨_, rfl, rfl, rfl⟩, ⟨⟨_, rfl, rfl, rfl⟩, trivial, trivial⟩, trivial⟩, ⟨⟨_, rfl, rfl⟩, ⟨⟨_, rfl, rfl⟩, trivial, trivial⟩, trivial⟩, page_paired, by decide, fun g hg => ?_,
    fun w h => (by cases h; rfl), fun v h => by cases h; rfl⟩
  have : g = 0 ∨ g = 1 := by simpa [Row.all] using hg
  rcases this with rfl | rfl <;> exact ⟨fun w v h h' => by cases h; cases h'; exact ⟨⟨rfl, rfl, rfl, fun _ => rfl⟩, all _ (by simp [page])⟩, fun w h => by cases h; exact all _ (by simp [page])⟩

/-- When React has forgotten to copy the node, the element would be another one after the next render. That isn't a page as it's shown. -/
example : ¬ Shown (page.modify 3 ({ · with stateNode := none })) 0 (.node 1 .nil .nil) := fun h =>
  nomatch ((h.fine 1 (by simp [Row.all])).1 _ _ rfl rfl).1.node (by decide)

end ReactDom.Client.Tree
