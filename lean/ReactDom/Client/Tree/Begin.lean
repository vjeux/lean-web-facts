import ReactDom.Client.Tree.Built
import ReactDom.Client.Tree.Clone

/-!
# To begin a fiber

`Built.lean` asks of whoever begins a fiber that it keeps to `Begun`. Here is where that comes from:

- **`Makes.begun`**: when the children of a fiber are compared with those of before (`reconcile_gives` in `Children.lean`), or copied (`cloneAll_gives` in `Clone.lean`), what comes out keeps to it.
- **`Still`** is for all that happens before and after that in a fiber: it leaves the links as they are. So it can stand in front of it (`Still.begun`) and behind it (`Begun.still`).
- `Still.skipped`: a fiber that is skipped with all that is in it.
-/

namespace ReactDom.Client.Tree

variable {R : FiberNode → FiberNode → Prop} {fs fs₁ fs' : Array FiberNode}

/-! ## What leaves the tree alone -/

/-- A fiber may have got flags, but no fiber has gone from it, and it has learned nothing of what is in it. -/
def Grows (v w : FiberNode) : Prop := w.deletions = v.deletions ∧ overlaps w.flags 16 = overlaps v.flags 16 ∧ w.subtreeFlags = v.subtreeFlags

theorem Grows.refl (w : FiberNode) : Grows w w := ⟨rfl, rfl, rfl⟩
theorem Grows.trans {u v w : FiberNode} (h : Grows u v) (h' : Grows v w) : Grows u w := ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
theorem Grows.drops {v w : FiberNode} (h : Grows v w) {gone : List Nat} (d : v.Drops gone) : w.Drops gone := ⟨h.1.trans d.1, h.2.1.trans d.2⟩
theorem Grows.fresh {v w : FiberNode} (h : Grows v w) (d : v.Fresh) : w.Fresh := ⟨h.drops d.1, h.2.2.trans d.2⟩
theorem Grows.of_marks {v w : FiberNode} (h : w.marks = v.marks) : Grows v w := by obtain ⟨a, b, c⟩ := marks_same h; exact ⟨c, by rw [a], b⟩

/-- From `fs` to `fs'` all links have stayed. Of other parts than that of `f` only what `R` says has changed, and of the other fiber of `f` nothing that is shown. So it is as long as a component
runs: it changes its own two fibers, the one that is shown only in the updates that wait there, and the lanes of others. And each fiber is still for the same thing (`Remains`). -/
structure Still (R : FiberNode → FiberNode → Prop) (f : Nat) (fs fs' : Array FiberNode) : Prop where
  size : fs'.size = fs.size
  same : ∀ n w, fs[n]? = some w → ∃ w', fs'[n]? = some w' ∧ w'.links = w.links ∧ Grows w w' ∧ Remains w w' ∧ (n ≠ f → w'.shown = w.shown) ∧ (partOf fs n ≠ partOf fs f → R w w')

theorem Still.alternates {f : Nat} (h : Still R f fs fs') : ∀ n, alternateOf fs' n = alternateOf fs n := fun n => by
  unfold alternateOf
  cases hn : fs[n]? with
  | none =>
    have : fs'[n]? = none := by have := h.size; grind
    rw [this]
  | some w =>
    obtain ⟨w', hw', e, -⟩ := h.same n w hn
    rw [hw']; exact congrArg (·.2.2.2) e

theorem Still.parts {f : Nat} (h : Still R f fs fs') : (∀ n, partOf fs' n = partOf fs n) ∧ (Paired fs → Paired fs') := parts_same h.alternates

theorem Still.refl (l : Leaves R) (f : Nat) (fs : Array FiberNode) : Still R f fs fs := ⟨rfl, fun _ w h => ⟨w, h, rfl, .refl w, .of rfl rfl, fun _ => rfl, fun _ => l.refl w⟩⟩

theorem Still.trans (l : Leaves R) {f : Nat} (h : Still R f fs fs₁) (h' : Still R f fs₁ fs') : Still R f fs fs' :=
  ⟨h'.size.trans h.size, fun n w hw => by
    obtain ⟨w₁, hw₁, e₁, g₁, t₁, s₁, r₁⟩ := h.same n w hw
    obtain ⟨w', hw', e', g', t', s', r'⟩ := h'.same n w₁ hw₁
    exact ⟨w', hw', e'.trans e₁, g₁.trans g', t₁.trans t', fun ne => (s' ne).trans (s₁ ne), fun ne => l.trans (r₁ ne) (r' (by rw [h.parts.1, h.parts.1]; exact ne))⟩⟩

/-- A change of `f`, or of its other fiber, that leaves the links alone. `f` is still for the same thing, and of the other one all stays that is shown. -/
theorem Still.change (l : Leaves R) {f g : Nat} {fs₀ fs : Array FiberNode} {change : FiberNode → FiberNode} (h : Still R f fs₀ fs) (part : partOf fs₀ g = partOf fs₀ f)
    (links : ∀ w, (change w).links = w.links) (grows : ∀ w, Grows w (change w))
    (keeps : (g = f ∧ ∀ w, fs[g]? = some w → Remains w (change w)) ∨ ∀ w, (change w).shown = w.shown :=
      by first | exact .inl ⟨rfl, fun _ _ => ⟨⟨rfl, rfl, rfl, rfl, .inl rfl⟩, fun _ _ => rfl⟩⟩ | exact .inr fun _ => rfl) :
    Still R f fs₀ (fs.modify g change) := by
  refine h.trans l ⟨Array.size_modify, fun n w hw => ?_⟩
  by_cases e : n = g
  · subst e
    exact ⟨change w, modify_self hw change, links w, grows w, keeps.elim (fun k => k.2 w hw) fun k => .of (k w) (congrArg (·.2.2.2) (links w) :),
      fun ne => keeps.elim (fun k => (ne k.1).elim) fun k => k w,
      fun ne => (ne (by rw [h.parts.1, h.parts.1]; exact part)).elim⟩
  · exact ⟨w, by rw [modify_others e, hw], rfl, .refl w, .of rfl rfl, fun _ => rfl, fun _ => l.refl w⟩

/-- A change of one fiber that leaves its links alone, and its marks but for new flags -/
theorem Still.write (l : Leaves R) {f : Nat} {change : FiberNode → FiberNode} (links : ∀ w, (change w).links = w.links) (grows : ∀ w, Grows w (change w)) (fs : Array FiberNode)
    (keeps : ∀ w, fs[f]? = some w → Remains w (change w) := by exact fun _ _ => ⟨⟨rfl, rfl, rfl, rfl, .inl rfl⟩, fun _ _ => rfl⟩) : Still R f fs (fs.modify f change) :=
  (Still.refl l f fs).change l rfl links grows (.inl ⟨rfl, keeps⟩)

theorem Still.link {f : Nat} (h : Still R f fs fs') {n : Nat} {w : FiberNode} (hw : fs[n]? = some w) :
    ∃ w', fs'[n]? = some w' ∧ w'.child = w.child ∧ w'.sibling = w.sibling ∧ w'.return_ = w.return_ ∧ w'.alternate = w.alternate ∧ Grows w w' := by
  obtain ⟨w', hw', e, g, -⟩ := h.same n w hw
  simp only [FiberNode.links, Prod.mk.injEq] at e
  exact ⟨w', hw', e.1, e.2.1, e.2.2.1, e.2.2.2, g⟩

theorem Still.stands {f : Nat} (h : Still R f fs fs') {r : Row} (st : Stands fs r) : Stands fs' r := st.keep fun _ _ _ hw => (h.link hw).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
theorem Still.returns {f : Nat} (h : Still R f fs fs') {up : Option Nat} {r : Row} (st : Returns fs up r) : Returns fs' up r := st.keep fun _ _ _ hw => (h.link hw).imp fun _ h => ⟨h.1, h.2.2.2.1⟩
theorem Still.inner {f : Nat} (h : Still R f fs fs') : ∀ {r : Row}, Inner fs r → Inner fs' r
  | .nil, _ => trivial
  | .node _ _ _, i => ⟨h.returns i.1, h.inner i.2⟩
theorem Still.row {f : Nat} (h : Still R f fs fs') (r : Row) : r.parts fs' = r.parts fs := List.map_congr_left fun n _ => h.parts.1 n
/-- Two fibers that are alike stay so, those of `f` too. -/
theorem Still.alikeAt {f : Nat} (h : Still R f fs fs') (p : Paired fs) {g : Nat} (lt : g < fs.size) (k : AlikeAt fs g) : AlikeAt fs' g := fun w' v' hw' hv' => by
  obtain ⟨w, hw⟩ : ∃ w, fs[g]? = some w := ⟨_, Array.getElem?_eq_getElem lt⟩
  obtain ⟨_, hw₁, -, -, r, -⟩ := h.same g w hw
  cases hw'.symm.trans hw₁
  cases ha : w.alternate with
  | none => rw [otherOf, alternateOf_some hw', r.other, ha] at hv'; cases hv'
  | some c =>
    have back := (p g c ((alternateOf_some hw).trans ha)).2
    obtain ⟨v, hv⟩ : ∃ v, fs[c]? = some v := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt back)⟩
    obtain ⟨_, hv₁, -, -, r', -⟩ := h.same c v hv
    rw [otherOf_some hw' (r.other.trans ha), hv₁] at hv'; cases hv'
    obtain ⟨a, n⟩ := k w v hw (by rw [otherOf_some hw ha]; exact hv)
    have a := a.remains n (by rw [ha]; rfl) r
    exact ⟨(a.symm.remains (a.hasNode n) (by rw [← alternateOf_some hv, back]; rfl) r').symm, r'.hasNode n⟩
theorem Still.fine {f : Nat} (h : Still R f fs fs') (p : Paired fs) {r : Row} (st : Stands fs r) (k : Fine fs r) : Fine fs' r := fun g hg => by
  obtain ⟨w, hw⟩ := st.here g hg
  refine ⟨h.alikeAt p (lt_of_some hw) (k g hg).1, fun w' hw' => ?_⟩
  obtain ⟨_, hw₁, -, -, r, -⟩ := h.same g w hw
  cases hw'.symm.trans hw₁
  exact r.hasNode ((k g hg).2 w hw)
theorem Still.holds {f : Nat} (h : Still R f fs fs') {d : Nat × Row} : Holds fs d → Holds fs' d := fun ⟨_, hw, c, st⟩ => by
  obtain ⟨w', hw', c', -⟩ := h.link hw
  exact ⟨w', hw', c'.trans c, h.stands st⟩

theorem Still.only {f : Nat} (h : Still R f fs fs') (p : Paired fs) (ps : List Nat) : Only R (partOf fs f :: ps) fs fs' :=
  ⟨Nat.le_of_eq h.size.symm, h.parts.2 p, fun n _ => h.parts.1 n, fun n w hw out => (h.same n w hw).imp fun _ h => ⟨h.1, h.2.2.2.2.2 fun e => out (e ▸ List.mem_cons_self)⟩⟩

theorem Still.spares {f : Nat} (h : Still R f fs fs') (qs : List Nat) : Spares [f] qs fs fs' := fun n w hw out => by
  obtain ⟨w', hw', e, -, -, s, -⟩ := h.same n w hw
  exact ⟨w', hw', s fun e => out (e ▸ List.mem_cons_self), fun _ => (congrArg (·.2.2.1) e :)⟩

theorem Spares.mono {new new' qs : List Nat} (h : Spares new qs fs fs') (sub : ∀ g ∈ new, g ∈ new') : Spares new' qs fs fs' := fun g w hw out => h g w hw fun m => out (sub g m)

theorem Still.ready {f : Nat} (h : Still R f fs fs') {g : Nat} {was : Row} (r : Ready fs g was) : Ready fs' g was := by
  cases r with
  | new hw fresh no nc => obtain ⟨w', hw', c, -, -, a, g⟩ := h.link hw; exact .new hw' (g.fresh fresh) (a.trans no) (c.trans nc)
  | other hw fresh ha hv cw cv st =>
    obtain ⟨w', hw', c, -, -, a, g⟩ := h.link hw
    obtain ⟨v', hv', c', -⟩ := h.link hv
    exact .other hw' (g.fresh fresh) (a.trans ha) hv' (c.trans cw) (c'.trans cv) (h.stands st)

theorem Still.waits (l : Leaves R) {f : Nat} (h : Still R f fs fs') (p : Paired fs) {up first : Option Nat} {ws : List (Nat × Row)} (w : Waits fs up first ws) (out : partOf fs f ∉ partsOf fs ws) :
    Waits fs' up first ws := (h.only p []).waits l p w fun _ hq m => out (List.mem_singleton.1 m ▸ hq)

theorem Still.partsOf {f : Nat} (h : Still R f fs fs') (ws : List (Nat × Row)) : partsOf fs' ws = partsOf fs ws := by
  unfold Tree.partsOf
  exact congrArg List.flatten (List.map_congr_left fun (g, was) _ => by simp only [h.parts.1, h.row])

theorem Still.shared {f : Nat} (h : Still R f fs fs') {n : Nat} {w w' : FiberNode} (p : Paired fs) (hw : fs[n]? = some w) (hw' : fs'[n]? = some w') : isShared fs' w' = isShared fs w := by
  obtain ⟨v, hv, c, -, -, a, -⟩ := h.link hw
  rw [hw'] at hv; cases hv
  unfold isShared
  rw [a, c]
  cases ha : w.alternate with
  | none => rfl
  | some b =>
    obtain ⟨u, hu⟩ : ∃ u, fs[b]? = some u := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt (p n b ((alternateOf_some hw).trans ha)).2)⟩
    obtain ⟨u', hu', c', -⟩ := h.link hu
    simp only [hu, hu', Option.getD_some, c']

/-- A fiber that is skipped with all that is in it -/
theorem Still.skipped {f : Nat} (h : Still R f fs fs') (p : Paired fs) {was : Row} (ready : Ready fs f was) : Begun R fs f was none fs' := by
  have st := ready.here.2
  obtain ⟨w, hw⟩ : ∃ w, fs[f]? = some w := ⟨_, Array.getElem?_eq_getElem ready.here.1⟩
  obtain ⟨fresh, child⟩ := ready.fresh hw
  refine ⟨h.only p _, fun v hv => ?_, .inl ⟨rfl, ?_, h.stands st, h.inner, h.fine p st, h.spares _⟩⟩
  · obtain ⟨w', hw', e, g, t, -⟩ := h.same f v hv
    simp only [FiberNode.links, Prod.mk.injEq] at e
    exact ⟨w', hw', e.2.1, e.2.2.1, e.2.2.2, g.2.2, t⟩
  · obtain ⟨w', hw', c, -, -, -, g⟩ := h.link hw
    refine ⟨w', hw', c.trans child, g.drops fresh.1, ?_⟩
    rw [h.shared p hw hw']
    cases ready with
    | new _ _ _ _ => exact .inr rfl
    | other hv _ ha hc _ cv _ =>
      rw [hw] at hv; cases hv
      left; unfold isShared; rw [ha]; simp only [hc, Option.getD_some, cv, child, BEq.rfl]

/-- What leaves the tree alone can come before the children do, … -/
theorem Still.begun (l : Leaves R) {f : Nat} (h : Still R f fs fs₁) (p : Paired fs) {was : Row} (here : Stands fs was) {child : Option Nat}
    (b : Begun R fs₁ f was child fs') : Begun R fs f was child fs' := by
  have row := h.row was
  refine ⟨(h.only p (was.parts fs)).trans l b.only fun q hq => .inl (by rw [h.parts.1, row] at hq; exact hq), fun w hw => ?_, ?_⟩
  · obtain ⟨w₁, hw₁, e, g, t, -⟩ := h.same f w hw
    simp only [FiberNode.links, Prod.mk.injEq] at e
    obtain ⟨w', hw', s', u', a', g', t'⟩ := b.self w₁ hw₁
    exact ⟨w', hw', s'.trans e.2.1, u'.trans e.2.2.1, a'.trans e.2.2.2, g'.trans g.2.2, t.trans t'⟩
  · have parts : ∀ g, g < fs.size → partOf fs₁ g = partOf fs g := fun g _ => h.parts.1 g
    rcases b.next with ⟨e, c, st, i, fn, sp⟩ | ⟨ws, gone, lost, waits, c, holds, nodup, sub, i, all, from_, fn, sp, new, twins⟩
    · refine .inl ⟨e, c, st, fun h' => i (h.inner h'), fun k => fn (h.fine p here k), ?_⟩
      rw [row] at sp
      exact ((h.spares _).trans sp parts fun _ _ m => m).mono fun g m => by simpa using m
    · refine .inr ⟨ws, gone, lost, waits, c, holds, nodup, by rw [← row, ← h.size]; exact sub, fun h' => i (h.inner h'), all, from_,
        fun k => fn (h.fine p here k), ?_, by rw [← h.size]; exact new, fun d hd => ?_⟩
      · rw [row] at sp
        exact ((h.spares _).trans sp parts fun _ _ m => m).mono fun g m => by simpa using m
      · have back : ∀ (n : Nat) (v : FiberNode), fs₁[n]? = some v → ∃ v₀ : FiberNode, fs[n]? = some v₀ ∧ v.key = v₀.key ∧ v.index = v₀.index := fun n v hv => by
          have hn : fs[n]? = some _ := Array.getElem?_eq_getElem (by rw [← h.size]; exact lt_of_some hv)
          obtain ⟨_, hv', -, -, who, -⟩ := h.same n _ hn
          cases hv.symm.trans hv'
          exact ⟨_, hn, who.key, who.number⟩
        obtain ⟨o, ho, ne, v, v', hv, hv', key, index⟩ := twins d hd
        obtain ⟨v₀, hv₀, a, b⟩ := back _ v hv
        obtain ⟨v₀', hv₀', a', b'⟩ := back _ v' hv'
        exact ⟨o, ho, ne, v₀, v₀', hv₀, hv₀', by rw [← a, ← a']; exact key, fun no => by rw [← b, ← b']; exact index (a.trans no)⟩

/-- … and behind them. -/
theorem Begun.still (l : Leaves R) {f : Nat} {was : Row} {child : Option Nat} (b : Begun R fs f was child fs₁) (lt : f < fs.size) (h : Still R f fs₁ fs') : Begun R fs f was child fs' := by
  refine ⟨b.only.trans l (h.only b.only.paired []) fun q hq => .inl (by rw [b.only.parts f lt, List.mem_singleton] at hq; rw [hq]; exact List.mem_cons_self), fun w hw => ?_, ?_⟩
  · obtain ⟨w₁, hw₁, s, u, a, g, t⟩ := b.self w hw
    obtain ⟨w', hw', e, g', t', -⟩ := h.same f w₁ hw₁
    simp only [FiberNode.links, Prod.mk.injEq] at e
    exact ⟨w', hw', e.2.1.trans s, e.2.2.1.trans u, e.2.2.2.trans a, g'.2.2.trans g, t.trans t'⟩
  · rcases b.next with ⟨e, ⟨w₁, hw₁, c, d, sh⟩, st, i, fn, sp⟩ | ⟨ws, gone, lost, waits, ⟨w₁, hw₁, c, d, sh⟩, holds, nodup, sub, i, all, from_, fn, sp, new, twins⟩
    · obtain ⟨w', hw', c', -, -, -, g⟩ := h.link hw₁
      exact .inl ⟨e, ⟨w', hw', c'.trans c, g.drops d, by rw [h.shared b.only.paired hw₁ hw']; exact sh⟩, h.stands st, fun h' => h.inner (i h'), fun k => h.fine b.only.paired st (fn k),
        (sp.trans (h.spares _) b.only.parts fun _ _ m => m).mono fun g m => by simpa using m⟩
    · obtain ⟨w', hw', c', -, -, -, g⟩ := h.link hw₁
      have out : partOf fs₁ f ∉ partsOf fs₁ ws := fun m => (List.nodup_cons.1 nodup).1 (by rw [partsOf_append]; exact List.mem_append_left _ m)
      exact .inr ⟨ws, gone, lost, h.waits l b.only.paired waits out, ⟨w', hw', c'.trans c, g.drops d, by rw [h.shared b.only.paired hw₁ hw']; exact sh⟩, fun d hd => h.holds (holds d hd),
        by rw [h.partsOf, h.parts.1]; exact nodup, by rw [h.partsOf]; exact sub, fun h' x hx => h.inner (i h' x hx), fun o ho => by simp only [h.alternates]; exact all o ho,
        fun x hx => by rw [h.alternates]; exact from_ x hx, fun k x hx =>
          have here := (waits_ready waits x hx).here
          ⟨h.alikeAt b.only.paired here.1 (fn k x hx).1, h.fine b.only.paired here.2 (fn k x hx).2⟩,
        (sp.trans (h.spares _) b.only.parts fun _ _ m => m).mono fun g m => by
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m ⊢; exact m.elim .inl fun m => m.elim .inr .inl,
        fun x hx no => new x hx (by rw [← h.alternates]; exact no), twins⟩

/-! ## What is in the fibers at the top of a row -/

theorem insideOf_sublist (c : Nat) : ∀ {r : Row}, c ∈ r.all → (c :: (r.insideOf c).all).Sublist r.all
  | .node f inside behind, h => by
    rw [insideOf_node]
    split
    · next e => subst e; exact (List.sublist_append_left _ _).cons_cons _
    · next e =>
      split
      · next hi => exact ((insideOf_sublist c hi).trans (List.sublist_append_left _ _)).trans (List.sublist_cons_self _ _)
      · next hi =>
        have hb : c ∈ behind.all := ((List.mem_cons.1 h).resolve_left fun h => e h.symm) |> List.mem_append.1 |>.resolve_left hi
        exact ((insideOf_sublist c hb).trans (List.sublist_append_right _ _)).trans (List.sublist_cons_self _ _)

theorem insideOf_top {f c : Nat} {inside behind : Row} (nodup : ((Row.node f inside behind).parts fs).Nodup) (h : c ∈ behind.tops) : (Row.node f inside behind).insideOf c = behind.insideOf c := by
  rw [parts_node, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at nodup
  have hb := behind.tops_all.subset h
  rw [insideOf_node, ite_eq_right (fun e : f = c => nodup.1.2 (e ▸ List.mem_map_of_mem hb)), ite_eq_right fun hi => nodup.2.2.2 _ (List.mem_map_of_mem hi) _ (List.mem_map_of_mem hb) rfl]

theorem insideOf_apart {c c' : Nat} (ne : c ≠ c') : ∀ {r : Row}, c ∈ r.tops → c' ∈ r.tops → (r.parts fs).Nodup →
    ∀ x ∈ c :: (r.insideOf c).all, ∀ y ∈ c' :: (r.insideOf c').all, partOf fs x ≠ partOf fs y
  | .node f inside behind, h, h', nodup, x, hx, y, hy => by
    have whole := nodup
    rw [parts_node, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at nodup
    obtain ⟨⟨n₁, n₂⟩, n₃, n₄, apart⟩ := nodup
    have low : ∀ c, c ∈ behind.tops → ∀ z ∈ c :: (behind.insideOf c).all, partOf fs z ∈ behind.parts fs := fun c hc z hz =>
      List.mem_map_of_mem ((insideOf_sublist c (behind.tops_all.subset hc)).subset hz)
    have high : ∀ z ∈ f :: inside.all, ∀ q ∈ behind.parts fs, partOf fs z ≠ q := fun z hz q hq e => by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact n₂ (e ▸ hq)
      · exact apart _ (List.mem_map_of_mem hz) q hq e
    have self : (Row.node f inside behind).insideOf f = inside := by rw [insideOf_node, ite_eq_left rfl]
    rcases List.mem_cons.1 h with e | hb <;> rcases List.mem_cons.1 h' with e' | hb'
    · exact (ne (e.trans e'.symm)).elim
    · subst e
      rw [self] at hx; rw [insideOf_top whole hb'] at hy
      exact high x hx _ (low c' hb' y hy)
    · subst e'
      rw [self] at hy; rw [insideOf_top whole hb] at hx
      exact (high y hy _ (low c hb x hx)).symm
    · rw [insideOf_top whole hb] at hx; rw [insideOf_top whole hb'] at hy
      exact insideOf_apart ne hb hb' n₄ x hx y hy

theorem Stands.insideOf {c : Nat} {v : FiberNode} (hv : fs[c]? = some v) : ∀ {r : Row}, c ∈ r.all → Stands fs r → v.child = (r.insideOf c).first ∧ Stands fs (r.insideOf c)
  | .node f inside behind, h, ⟨⟨w, hw, hc, _⟩, st, st'⟩ => by
    rw [insideOf_node]
    split
    · next e => subst e; rw [hv] at hw; cases hw; exact ⟨hc, st⟩
    · next e =>
      split
      · next hi => exact st.insideOf hv hi
      · next hi => exact st'.insideOf hv (((List.mem_cons.1 h).resolve_left fun h => e h.symm) |> List.mem_append.1 |>.resolve_left hi)

theorem Inner.insideOf {c : Nat} : ∀ {r : Row}, c ∈ r.all → Inner fs r → Inner fs (r.insideOf c)
  | .node f inside behind, h, ⟨i, i'⟩ => by
    rw [insideOf_node]
    split
    · exact i.inner
    · next e =>
      split
      · next hi => exact i.inner.insideOf hi
      · next hi => exact i'.insideOf (((List.mem_cons.1 h).resolve_left fun h => e h.symm) |> List.mem_append.1 |>.resolve_left hi)

theorem inner_same : ∀ {r : Row}, (∀ x ∈ r.all, fs'[x]? = fs[x]?) → Inner fs r → Inner fs' r
  | .nil, _, _ => trivial
  | .node g inside behind, same, i => ⟨i.1.keep fun x hx w hw => ⟨w, by rw [same x (List.mem_cons_of_mem _ (List.mem_append_left _ hx)), hw], rfl⟩,
      inner_same (fun x hx => same x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))) i.2⟩

/-! ## From the children to what waits -/

/-- The fibers of some children, each with what is in it: what was in the one that stays, and nothing in a new one. -/
def waitsFor (was : Row) : List Nat → List Fate → List (Nat × Row)
  | g :: gs, fate :: fates => (g, match fate.old with | some (c, _) => was.insideOf c | none => .nil) :: waitsFor was gs fates
  | _, _ => []

theorem MadeRow.at_ {r : Nat} {lanes : Lanes} {was : Row} : ∀ {gs : List Nat} {fates : List Fate} {first : Option Nat}, MadeRow fs fs' r lanes first gs fates → ∀ x ∈ waitsFor was gs fates,
    ∃ fate ∈ fates, x.1 ∈ gs ∧ partOf fs' x.1 = fate.part fs x.1 ∧ (x.2 = match fate.old with | some (c, _) => was.insideOf c | none => .nil) ∧ ∃ next, fate.At fs fs' r lanes x.1 next
  | [], [], _, _, _, h => nomatch h
  | g :: gs, fate :: fates, _, ⟨_, p, next, at_, row⟩, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨fate, List.mem_cons_self, List.mem_cons_self, p, rfl, next, at_⟩
    · obtain ⟨f, hf, a, b⟩ := row.at_ x hx
      exact ⟨f, List.mem_cons_of_mem _ hf, List.mem_cons_of_mem _ a, b⟩

/-- And the other way round: each child has such a fiber. -/
theorem MadeRow.of_fate {r : Nat} {lanes : Lanes} {was : Row} : ∀ {gs : List Nat} {fates : List Fate} {first : Option Nat}, MadeRow fs fs' r lanes first gs fates → ∀ fate ∈ fates,
    ∃ x ∈ waitsFor was gs fates, ∃ next, fate.At fs fs' r lanes x.1 next
  | [], [], _, _, _, h => nomatch h
  | [], _ :: _, _, h, _, _ => h.elim
  | _ :: _, [], _, h, _, _ => h.elim
  | g :: gs, fate :: fates, _, ⟨_, _, next, at_, row⟩, fate', h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, next, at_⟩
    · obtain ⟨x, hx, r⟩ := row.of_fate fate' h
      exact ⟨x, List.mem_cons_of_mem _ hx, r⟩

theorem flatMap_nodup {α β : Type} {F : α → List β} : ∀ {l : List α}, (∀ a ∈ l, (F a).Nodup) → l.Pairwise (fun a b => ∀ x ∈ F a, ∀ y ∈ F b, x ≠ y) → (l.flatMap F).Nodup
  | [], _, _ => .nil
  | a :: l, h, p => by
    rw [List.pairwise_cons] at p
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨h a List.mem_cons_self, flatMap_nodup (fun b hb => h b (List.mem_cons_of_mem _ hb)) p.2, fun x hx y hy => ?_⟩
    obtain ⟨b, hb, hy⟩ := List.mem_flatMap.1 hy
    exact p.1 b hb x hx y hy

theorem waitsFor_numbers {r : Nat} {lanes : Lanes} {was : Row} : ∀ {gs : List Nat} {fates : List Fate} {first : Option Nat}, MadeRow fs fs' r lanes first gs fates →
    (waitsFor was gs fates).map (·.1) = gs
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, _, ⟨_, _, _, _, row⟩ => by rw [waitsFor, List.map_cons, waitsFor_numbers row]

/-- What has gone is written down in the fiber. -/
theorem lose_drops {w : FiberNode} (gone : List Nat) (fresh : w.Drops []) : (w.lose gone).Drops gone := by
  have more : ∀ (ds gone : List Nat) (w : FiberNode), ds ≠ [] → w.Drops ds → (w.lose gone).Drops (ds ++ gone) := by
    intro ds gone
    induction gone generalizing ds with
    | nil => intro w _ h; rw [List.append_nil]; exact h
    | cons d gone ih =>
      intro w ne h
      have : (w.loses d).Drops (ds ++ [d]) := by
        obtain ⟨a, b⟩ := h
        have e : ds.isEmpty = false := by simpa using ne
        rw [e] at a b
        unfold FiberNode.loses
        rw [show w.deletions = some ds from a]
        exact ⟨by simp, b.trans (by simp)⟩
      rw [show ds ++ d :: gone = (ds ++ [d]) ++ gone by simp]
      exact ih _ _ (by simp) this
  cases gone with
  | nil => exact fresh
  | cons d gone =>
    refine more [d] gone _ (by simp) ?_
    have none_ : w.deletions = none := fresh.1
    unfold FiberNode.loses
    rw [none_]
    exact ⟨rfl, by show overlaps (w.flags ||| 16) 16 = true; rw [overlaps_or]; simp [overlaps]⟩

theorem gone_partsOf (was : Row) (gone : List Nat) : partsOf fs (gone.map fun d => (d, was.insideOf d)) = gone.flatMap fun d => partOf fs d :: (was.insideOf d).parts fs := by
  unfold partsOf; rw [List.flatMap_map]

/-- **What React makes of the children of a fiber is what a render needs** (`Begun`). The fiber `f` had the row `was` in it, and now it has the new children. Each fiber of before stays once at most,
and then it doesn't go (`fatesOf_apart`). -/
theorem Makes.begun (refl : ∀ w, R w w) {f : Nat} {w w' : FiberNode} (p : Paired fs) (hw : fs[f]? = some w) {was : Row} (ready : Ready fs f was) {olds : List Old} (tops : olds.map (·.1) = was.tops)
    (b : Before fs f none olds) (nodup : (partOf fs f :: was.parts fs).Nodup) {lanes : Lanes} {fates : List Fate} {gone : List Nat} {first : Option Nat} {gs : List Nat}
    (uses : ∀ fate ∈ fates, ∀ o, fate.old = some o → o ∈ olds) (split : (stays fates ++ gone).Nodup ∧ ∀ c ∈ stays fates ++ gone, c ∈ olds.map (·.1))
    (found : ∀ o ∈ olds, o.1 ∈ stays fates ++ gone ∨ ∃ o' ∈ olds, o'.1 ≠ o.1 ∧ SameName o o') (flags : ∀ fate ∈ fates, overlaps fate.flags 16 = false)
    (mk : Makes fs fs₁ f lanes none fates gone first gs) (size : fs'.size = fs₁.size) (others : ∀ n, n ≠ f → fs'[n]? = fs₁[n]?) (hw' : fs'[f]? = some w')
    (links : w'.links = (first, w.sibling, w.return_, w.alternate)) (drops : w'.Drops gone) (sub : w'.subtreeFlags = w.subtreeFlags) (remains : Remains w w') : Begun R fs f was first fs' := by
  have st := ready.here.2
  simp only [FiberNode.links, Prod.mk.injEq] at links
  obtain ⟨child, sibling, ret, alt⟩ := links
  obtain ⟨out, n_was⟩ := List.nodup_cons.1 nodup
  obtain ⟨split, known⟩ := split
  have ltf := lt_of_some hw
  -- the alternates are those that the reconciler has left
  have same := parts_same (fs := fs₁) (fs' := fs') fun n => by
    by_cases e : n = f
    · subst e; rw [alternateOf_some hw', alternateOf_some (mk.up w hw), lose_alternate gone w, alt]
    · unfold alternateOf; rw [others n e]
  have paired := same.2 mk.paired
  have parts : ∀ n, n < fs.size → partOf fs' n = partOf fs n := fun n h => (same.1 n).trans (mk.parts n h)
  have top : ∀ fate ∈ fates, ∀ c v, fate.old = some (c, v) → c ∈ was.tops ∧ fs[c]? = some v := fun fate hf c v ho => by
    have := uses fate hf _ ho
    exact ⟨by rw [← tops]; exact List.mem_map_of_mem this, b.old _ this⟩
  -- those that don't stay, whether they go or not
  obtain ⟨lost, hlost⟩ : ∃ lost, lost = was.tops.filter fun o => !(stays fates ++ gone).contains o := ⟨_, rfl⟩
  have is_lost : ∀ d, d ∈ lost ↔ d ∈ was.tops ∧ d ∉ stays fates ∧ d ∉ gone := fun d => by rw [hlost]; simp
  have away_top : ∀ d ∈ gone ++ lost, d ∈ was.tops := fun d hd => by
    rcases List.mem_append.1 hd with hd | hd
    · rw [← tops]; exact known d (List.mem_append_right _ hd)
    · exact ((is_lost d).1 hd).1
  have stays_in : ∀ fate ∈ fates, ∀ c v, fate.old = some (c, v) → c ∈ stays fates := fun fate hf c v ho => List.mem_filterMap.2 ⟨fate, hf, by rw [ho]; rfl⟩
  have stays_away : ∀ fate ∈ fates, ∀ c v, fate.old = some (c, v) → ∀ d ∈ gone ++ lost, d ≠ c := fun fate hf c v ho d hd e => by
    have hc := stays_in fate hf c v ho
    rcases List.mem_append.1 hd with hd | hd
    · exact (List.nodup_append.1 split).2.2 c hc d hd e.symm
    · exact ((is_lost d).1 hd).2.1 (e ▸ hc)
  have away_nodup : (gone ++ lost).Nodup := by
    rw [List.nodup_append]
    exact ⟨(List.nodup_append.1 split).2.1, by rw [hlost]; exact ((nodup_of_parts n_was).sublist was.tops_all).filter _, fun d hd d' hd' e => ((is_lost d').1 hd').2.2 (e ▸ hd)⟩
  -- what was there and isn't one of the children that stay hasn't changed
  have same_part : ∀ x v, fs[x]? = some v → partOf fs x ∈ was.parts fs → (∀ fate ∈ fates, ∀ c v, fate.old = some (c, v) → partOf fs x ≠ partOf fs c) → fs'[x]? = some v := fun x v hv hx far => by
    have ne : x ≠ f := fun e => out (e ▸ hx)
    rw [others x ne, mk.others x (lt_of_some hv) ne (fun e => nomatch e) far, hv]
  have same_old : ∀ x ∈ was.all, (∀ fate ∈ fates, ∀ c v, fate.old = some (c, v) → partOf fs x ≠ partOf fs c) → fs'[x]? = fs[x]? := fun x hx far => by
    obtain ⟨v, hv⟩ := st.here x hx
    rw [same_part x v hv (List.mem_map_of_mem hx) far, hv]
  have inside : ∀ c ∈ was.tops, ∀ x ∈ (was.insideOf c).all, x ∈ was.all := fun c hc x hx => (insideOf_sublist c (was.tops_all.subset hc)).subset (List.mem_cons_of_mem _ hx)
  have keep_part : ∀ c ∈ was.tops, ∀ x v, fs[x]? = some v → partOf fs x ∈ (was.insideOf c).parts fs → fs'[x]? = some v := fun c hc x v hv hx => by
    obtain ⟨y, hy, part⟩ := List.mem_map.1 hx
    refine same_part x v hv (part ▸ List.mem_map_of_mem (inside c hc y hy)) fun fate hf c' v' ho e => ?_
    obtain ⟨hc', -⟩ := top fate hf c' v' ho
    by_cases cc : c = c'
    · subst cc
      exact (List.nodup_cons.1 (n_was.sublist ((insideOf_sublist c (was.tops_all.subset hc)).map (partOf fs)))).1 (e ▸ hx)
    · exact insideOf_apart cc hc hc' n_was y (List.mem_cons_of_mem _ hy) c' List.mem_cons_self (part.trans e)
  have keep : ∀ c ∈ was.tops, ∀ x ∈ (was.insideOf c).all, fs'[x]? = fs[x]? := fun c hc x hx => by
    obtain ⟨v, hv⟩ := st.here x (inside c hc x hx)
    rw [keep_part c hc x v hv (List.mem_map_of_mem hx), hv]
  have lt_was : ∀ x ∈ was.all, x < fs.size := fun x hx => (st.here x hx).elim fun _ h => lt_of_some h
  have row : ∀ c ∈ was.tops, (was.insideOf c).parts fs' = (was.insideOf c).parts fs := fun c hc => List.map_congr_left fun x hx => parts x (lt_was x (inside c hc x hx))
  have subl : ∀ c ∈ was.tops, (partOf fs c :: (was.insideOf c).parts fs).Sublist (was.parts fs) := fun c hc => (insideOf_sublist c (was.tops_all.subset hc)).map (partOf fs)
  have lt : ∀ p ∈ was.parts fs, p < fs.size := fun p hp => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
    exact Nat.lt_of_le_of_lt (partOf_le _ _) (lt_was g hg)
  -- what one of the new children is for
  have one : ∀ x ∈ waitsFor was gs fates, (∃ fate ∈ fates, ∃ c v, fate.old = some (c, v) ∧ x.2 = was.insideOf c ∧ partOf fs' x.1 :: x.2.parts fs' = partOf fs c :: (was.insideOf c).parts fs ∧
      fs'[c]? = some { v with alternate := some x.1 }) ∨ (fs.size ≤ x.1 ∧ x.2 = .nil ∧ partOf fs' x.1 :: x.2.parts fs' = [x.1] ∧ alternateOf fs' x.1 = none) := fun x hx => by
    obtain ⟨fate, hf, -, p, e, next, at_⟩ := mk.row.at_ x hx
    unfold Fate.part at p
    unfold Fate.At at at_
    cases ho : fate.old with
    | none =>
      simp only [ho] at p e at_
      refine .inr ⟨at_.1, e, by rw [same.1, p, e]; rfl, ?_⟩
      rw [alternateOf_some ((others x.1 fun e => by have := at_.1; omega).trans at_.2), (made_links fate f lanes default next).2.2.2, ho]; rfl
    | some o =>
      obtain ⟨c, v⟩ := o
      simp only [ho] at p e at_
      obtain ⟨hc, -⟩ := top fate hf c v ho
      refine .inl ⟨fate, hf, c, v, ho, e, by rw [same.1, p, e, row c hc], ?_⟩
      rw [others c fun e => out (by rw [← e]; exact List.mem_map_of_mem (was.tops_all.subset hc))]
      exact at_.2.1
  -- what doesn't stay
  have goes : partsOf fs' ((gone ++ lost).map fun d => (d, was.insideOf d)) = (gone ++ lost).flatMap fun d => partOf fs d :: (was.insideOf d).parts fs := by
    rw [gone_partsOf, List.flatMap_def, List.flatMap_def]
    congr 1
    exact List.map_congr_left fun d hd => by rw [parts d (lt_was d (was.tops_all.subset (away_top d hd))), row d (away_top d hd)]
  have disjoint : ∀ p ∈ partsOf fs' (waitsFor was gs fates), ∀ q ∈ partsOf fs' ((gone ++ lost).map fun d => (d, was.insideOf d)), p ≠ q := fun p hp q hq e => by
    rw [goes] at hq
    obtain ⟨d, hd, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 hp
    change p ∈ partOf fs' x.1 :: x.2.parts fs' at hp
    have hq' := lt q ((subl d (away_top d hd)).subset hq)
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 (show q ∈ (d :: (was.insideOf d).all).map (partOf fs) from hq)
    rcases one x hx with ⟨fate, hf, c, v, ho, -, e', -⟩ | ⟨le, -, e', -⟩ <;> rw [e'] at hp
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (show p ∈ (c :: (was.insideOf c).all).map (partOf fs) from hp)
      exact insideOf_apart (stays_away fate hf c v ho d hd).symm (top fate hf c v ho).1 (away_top d hd) n_was z hz z' hz' e
    · rw [List.mem_singleton] at hp; omega
  have from_ : ∀ q ∈ partsOf fs' (waitsFor was gs fates ++ ((gone.map fun d => (d, was.insideOf d)) ++ lost.map fun d => (d, was.insideOf d))), q ∈ was.parts fs ∨ fs.size ≤ q := fun q hq => by
    rw [← List.map_append, partsOf_append] at hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 hq
      change q ∈ partOf fs' x.1 :: x.2.parts fs' at hp
      rcases one x hx with ⟨fate, hf, c, v, ho, -, e, -⟩ | ⟨le, -, e, -⟩ <;> rw [e] at hp
      · exact .inl ((subl c (top fate hf c v ho).1).subset hp)
      · rw [List.mem_singleton.1 hp]; exact .inr le
    · rw [goes] at hq
      obtain ⟨d, hd, hq⟩ := List.mem_flatMap.1 hq
      exact .inl ((subl d (away_top d hd)).subset hq)
  refine ⟨⟨by rw [size]; exact mk.size.1, paired, parts, fun n v hv far => ⟨v, ?_, refl v⟩⟩, fun v hv => ?_,
    .inr ⟨waitsFor was gs fates, gone.map fun d => (d, was.insideOf d), lost.map fun d => (d, was.insideOf d), ?_,
      ⟨w', hw', child, by rw [List.map_map]; exact (List.map_id gone).symm ▸ drops, ?_⟩, fun d hd => ?_,
      List.nodup_cons.2 ⟨fun m => (from_ _ m).elim (by rw [parts f ltf]; exact out) fun h => by have := partOf_le fs' f; omega, ?_⟩, from_, fun i x hx => ?_, fun o ho => ?_, fun x hx => ?_,
        fun a x hx => ?_, fun g v hv no => ?_, fun x hx no => ?_, fun d hd => ?_⟩⟩
  · simp only [List.mem_cons, not_or] at far
    have ne : n ≠ f := fun e => far.1 (by rw [e])
    rw [others n ne, mk.others n (lt_of_some hv) ne (fun e => nomatch e) fun fate hf c v ho e => far.2 (e ▸ List.mem_map_of_mem (was.tops_all.subset (top fate hf c v ho).1)), hv]
  · rw [hw] at hv; cases hv
    exact ⟨w', hw', sibling, ret, alt, sub, remains⟩
  · -- they wait
    have waits : ∀ {gs : List Nat} {fates' : List Fate} {first : Option Nat}, (∀ f ∈ fates', f ∈ fates) → MadeRow fs fs₁ f lanes first gs fates' →
      Waits fs' (some f) first (waitsFor was gs fates') := by
      intro gs
      induction gs with
      | nil =>
        intro fates' first _ h
        cases fates' with
        | nil => exact h
        | cons _ _ => exact h.elim
      | cons g gs ih =>
        intro fates' first mem h
        cases fates' with
        | nil => exact h.elim
        | cons fate fates' =>
          obtain ⟨e, p, next, at_, rest⟩ := h
          have hf := mem fate List.mem_cons_self
          obtain ⟨own, hg⟩ := at_.at_
          obtain ⟨l₁, l₂, l₃, l₄⟩ := made_links fate f lanes own next
          have ne : g ≠ f := fun e => by
            unfold Fate.part at p
            unfold Fate.At at at_
            cases ho : fate.old with
            | none => simp only [ho] at at_; omega
            | some o =>
              simp only [ho] at p
              exact out (by rw [← mk.parts f ltf, ← e, p]; exact List.mem_map_of_mem (was.tops_all.subset (top fate hf o.1 o.2 ho).1))
          have hg' := (others g ne).trans hg
          have fresh : (fate.made f lanes own next).Fresh := by
            unfold Fate.made
            split
            · next c v _ =>
              refine ⟨⟨rfl, ?_⟩, rfl⟩
              show overlaps (v.flags &&& 1206910976 ||| fate.flags) 16 = false
              rw [overlaps_or, flags fate hf, overlaps, Nat.and_assoc, show 1206910976 &&& 16 = 0 from rfl, Nat.and_zero]
              rfl
            · exact ⟨⟨rfl, flags fate hf⟩, rfl⟩
          refine ⟨e, ?_, _, hg', l₃, by rw [l₂]; exact ih (fun f h => mem f (List.mem_cons_of_mem _ h)) rest⟩
          cases ho : fate.old with
          | none =>
            have no : (fate.made f lanes own next).alternate = none := by rw [l₄, ho]; rfl
            exact ⟨.new hg' fresh no (by rw [l₁, ho]; rfl), fun _ _ _ h => by unfold otherOf at h; rw [alternateOf_some hg', no] at h; cases h⟩
          | some o =>
            obtain ⟨c, v⟩ := o
            obtain ⟨hc, hv⟩ := top fate hf c v ho
            obtain ⟨e₁, st'⟩ := st.insideOf hv (was.tops_all.subset hc)
            unfold Fate.At at at_
            simp only [ho] at at_
            have other : (fate.made f lanes own next).alternate = some c := by rw [l₄, ho]; rfl
            have hc' : fs'[c]? = some { v with alternate := some g } := by
              rw [others c fun e => out (by rw [← e]; exact List.mem_map_of_mem (was.tops_all.subset hc))]
              exact at_.2.1
            refine ⟨.other hg' fresh other hc' (by rw [l₁, ho]; exact e₁) e₁ (st'.keep fun x hx w hw => ⟨w, by rw [keep c hc x hx, hw], rfl, rfl⟩), fun w u hw hu => ?_⟩
            rw [hg'] at hw; cases hw
            rw [otherOf_some hg' other, hc'] at hu; cases hu
            unfold Fate.made; rw [ho]; rfl
    exact waits (fun _ h => h) mk.row
  · -- they aren't those that the alternate has
    cases hf₁ : first with
    | none => exact .inr rfl
    | some g =>
      left
      unfold isShared
      rw [alt]
      cases ready with
      | new hv _ no _ => rw [hw] at hv; cases hv; rw [no]
      | @other _ v₀ c₀ _ hv _ ha hv₀ _ cv _ =>
        rw [hw] at hv; cases hv
        obtain ⟨ne, -⟩ := p f c₀ ((alternateOf_some hw).trans ha)
        have part := p.other ((alternateOf_some hw).trans ha)
        have at₀ : fs'[c₀]? = some v₀ := by
          rw [others c₀ ne, mk.others c₀ (lt_of_some hv₀) ne (fun e => nomatch e) fun fate hf c v ho e => out (by
            rw [← part, e]; exact List.mem_map_of_mem (was.tops_all.subset (top fate hf c v ho).1)), hv₀]
        rw [ha]
        simp only [at₀, Option.getD_some, child, hf₁]
        refine beq_eq_false_iff_ne.2 fun e => ?_
        have hg : g ∈ was.tops := by rw [cv] at e; cases was with | nil => cases e | node a b c => cases e; exact List.mem_cons_self
        cases gs with
        | nil => cases fates with
          | nil => have := mk.row; rw [hf₁] at this; cases this
          | cons _ _ => exact mk.row.elim
        | cons g' gs => cases fates with
          | nil => exact mk.row.elim
          | cons fate fates =>
            have hx : (g', match fate.old with | some (c, _) => was.insideOf c | none => .nil) ∈ waitsFor was (g' :: gs) (fate :: fates) := List.mem_cons_self
            have : g = g' := by have := mk.row.1; rw [hf₁] at this; exact Option.some.inj this
            subst this
            rcases one _ hx with ⟨fate', hf', c, v, ho, -, -, hc⟩ | ⟨le, -⟩
            · have back := (paired c g (by rw [alternateOf_some hc])).1
              obtain ⟨hcc, -⟩ := top fate' hf' c v ho
              have := paired.other (f := c) (g := g) (by rw [alternateOf_some hc])
              rw [parts g (lt_was g (was.tops_all.subset hg)), parts c (lt_was c (was.tops_all.subset hcc))] at this
              exact insideOf_apart back hg hcc n_was g List.mem_cons_self c List.mem_cons_self this
            · have := lt_was g (was.tops_all.subset hg); omega
  · rw [← List.map_append] at hd
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
    have hc := away_top d hd'
    obtain ⟨v, hv⟩ := st.here d (was.tops_all.subset hc)
    obtain ⟨e, st'⟩ := st.insideOf hv (was.tops_all.subset hc)
    refine ⟨v, ?_, e, st'.keep fun x hx w hw => ⟨w, by rw [keep d hc x hx, hw], rfl, rfl⟩⟩
    rw [same_old d (was.tops_all.subset hc) fun fate hf c v ho => insideOf_apart (stays_away fate hf c v ho d hd') hc (top fate hf c v ho).1 n_was d List.mem_cons_self c List.mem_cons_self]
    exact hv
  · rw [← List.map_append, partsOf_append, List.nodup_append]
    refine ⟨flatMap_nodup (fun x hx => ?_) ?_, ?_, disjoint⟩
    · rcases one x hx with ⟨fate, hf, c, v, ho, -, e, -⟩ | ⟨-, -, e, -⟩
      · show (partOf fs' x.1 :: x.2.parts fs').Nodup
        rw [e]; exact n_was.sublist (subl c (top fate hf c v ho).1)
      · show (partOf fs' x.1 :: x.2.parts fs').Nodup
        rw [e]; simp
    · have nodup := mk.nodup
      rw [← waitsFor_numbers (was := was) mk.row] at nodup
      refine (List.pairwise_map.1 nodup).imp_of_mem fun {x y} hx hy ne p hp q hq => ?_
      change p ∈ partOf fs' x.1 :: x.2.parts fs' at hp
      change q ∈ partOf fs' y.1 :: y.2.parts fs' at hq
      rcases one x hx with ⟨fate, hf, c, v, ho, -, e, a⟩ | ⟨le, -, e, -⟩ <;> rcases one y hy with ⟨fate', hf', c', v', ho', -, e', a'⟩ | ⟨le', -, e', -⟩ <;> rw [e] at hp <;> rw [e'] at hq
      · have cc : c ≠ c' := fun h => by subst h; rw [a] at a'; exact ne (by simpa using congrArg (Option.map FiberNode.alternate) a')
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (show p ∈ (c :: (was.insideOf c).all).map (partOf fs) from hp)
        obtain ⟨z', hz', rfl⟩ := List.mem_map.1 (show q ∈ (c' :: (was.insideOf c').all).map (partOf fs) from hq)
        exact insideOf_apart cc (top fate hf c v ho).1 (top fate' hf' c' v' ho').1 n_was z hz z' hz'
      · have := lt p ((subl c (top fate hf c v ho).1).subset hp); rw [List.mem_singleton] at hq; omega
      · have := lt q ((subl c' (top fate' hf' c' v' ho').1).subset hq); rw [List.mem_singleton] at hp; omega
      · rw [List.mem_singleton] at hp hq; rw [hp, hq]; exact ne
    · rw [goes]
      refine flatMap_nodup (fun d hd => n_was.sublist (subl d (away_top d hd))) (away_nodup.imp_of_mem fun {d d'} hd hd' ne p hp q hq => ?_)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (show p ∈ (d :: (was.insideOf d).all).map (partOf fs) from hp)
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 (show q ∈ (d' :: (was.insideOf d').all).map (partOf fs) from hq)
      exact insideOf_apart ne (away_top d hd) (away_top d' hd') n_was z hz z' hz'
  · rcases one x hx with ⟨fate, hf, c, v, ho, e, -⟩ | ⟨-, e, -⟩ <;> rw [e]
    · have hc := (top fate hf c v ho).1
      exact inner_same (keep c hc) (i.insideOf (was.tops_all.subset hc))
    · trivial
  · -- each of before stays, goes, or is lost
    rw [← List.map_append, List.map_map]
    by_cases hs : o ∈ stays fates
    · obtain ⟨fate, hf, e⟩ := List.mem_filterMap.1 hs
      obtain ⟨⟨c, v⟩, hold, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      obtain ⟨x, hx, next, at_⟩ := mk.row.of_fate (was := was) fate hf
      unfold Fate.At at at_
      simp only [hold] at at_
      refine .inl ⟨x, hx, (paired _ _ ?_).2⟩
      rw [alternateOf_some ((others c fun e => out (e ▸ List.mem_map_of_mem (was.tops_all.subset ho))).trans at_.2.1)]
    · refine .inr (List.mem_map.2 ⟨o, ?_, rfl⟩)
      by_cases hg : o ∈ gone
      · exact List.mem_append_left _ hg
      · exact List.mem_append_right _ ((is_lost o).2 ⟨ho, hs, hg⟩)
  · rcases one x hx with ⟨fate, hf, c, v, ho, e, -, hc⟩ | ⟨-, e, -, no⟩
    · have mem := (top fate hf c v ho).1
      rw [(paired c x.1 (alternateOf_some hc)).2, e]
      exact ⟨fun c' h => Option.some.inj h ▸ mem, inside c mem⟩
    · rw [no, e]; exact ⟨fun _ h => (nomatch h), fun _ h => nomatch h⟩
  · -- those that were alike are so now
    obtain ⟨fate, hf, -, -, e, next, at_⟩ := mk.row.at_ x hx
    have ne : x.1 ≠ f := fun e => (from_ (partOf fs' f) (by rw [partsOf_append, ← e]; exact List.mem_append_left _ (List.mem_flatMap.2 ⟨x, hx, List.mem_cons_self⟩))).elim
      (by rw [parts f ltf]; exact out) fun h => by have := partOf_le fs' f; omega
    unfold Fate.At at at_
    cases ho : fate.old with
    | none =>
      simp only [ho] at at_ e
      rw [e]
      have no := alternateOf_some ((others x.1 ne).trans at_.2)
      rw [(made_links fate f lanes default next).2.2.2, ho] at no
      exact ⟨fun w u _ hu => (by rw [otherOf, no] at hu; cases hu), fun _ h => nomatch h⟩
    | some o =>
      obtain ⟨c, v⟩ := o
      simp only [ho] at at_ e
      obtain ⟨hv, hc, own, h, hg⟩ := at_
      have mem := (top fate hf c v ho).1
      have all := was.tops_all.subset mem
      rw [← others x.1 ne] at hg
      rw [← others c fun e => out (e ▸ List.mem_map_of_mem all)] at hc
      have other : (fate.made f lanes own next).alternate = some c := by rw [(made_links fate f lanes own next).2.2.2, ho]; rfl
      refine ⟨fun w u hw hu => ?_, fun g hg => ⟨fun w u hw hu => ?_, fun w hw => ?_⟩⟩
      · cases hg.symm.trans hw
        rw [otherOf_some hg other, hc] at hu; cases hu
        have like : Alike v own := by
          rcases h with ⟨h, ho⟩ | ⟨-, -, rfl⟩
          · exact ((a c all).1 v own hv (by rw [otherOf_some hv h]; exact ho)).1.symm
          · exact .refl _
        unfold Fate.made; rw [ho]; exact ⟨⟨like.tag, like.key, like.type, like.node⟩, (a c all).2 v hv⟩
      · -- and what is in it hasn't changed
        rw [e] at hg
        have hw₀ := (keep c mem g hg).symm.trans hw
        refine (a g (inside c mem g hg)).1 w u hw₀ ?_
        cases ha : w.alternate with
        | none => rw [otherOf, alternateOf_some hw, ha] at hu; cases hu
        | some b =>
          obtain ⟨u₀, hu₀⟩ : ∃ u, fs[b]? = some u := ⟨_, Array.getElem?_eq_getElem (alternateOf_lt (p g b ((alternateOf_some hw₀).trans ha)).2)⟩
          have := keep_part c mem b u₀ hu₀ (by rw [p.other ((alternateOf_some hw₀).trans ha)]; exact List.mem_map_of_mem hg)
          rw [otherOf_some hw ha, this] at hu; cases hu
          rw [otherOf_some hw₀ ha, hu₀]
      · rw [e] at hg
        exact (a g (inside c mem g hg)).2 w ((keep c mem g hg).symm.trans hw)
  · rw [waitsFor_numbers mk.row, List.mem_cons, not_or] at no
    obtain ⟨gf, no⟩ := no
    by_cases used : ∃ fate ∈ fates, ∃ c v', fate.old = some (c, v') ∧ partOf fs g = partOf fs c
    · obtain ⟨fate, hf, c, v', hold, e⟩ := used
      obtain ⟨x, hx, next, at_⟩ := mk.row.of_fate (was := was) fate hf
      have hx : x.1 ∈ gs := by rw [← waitsFor_numbers (was := was) mk.row]; exact List.mem_map_of_mem hx
      unfold Fate.At at at_
      simp only [hold] at at_
      obtain ⟨hc, h₁, own, h, -⟩ := at_
      rcases p.same e with rfl | ha
      · rw [hc] at hv; cases hv
        exact ⟨_, (others g gf).trans h₁, rfl, fun _ => rfl⟩
      · rw [alternateOf_some hc] at ha
        rcases h with ⟨h, -⟩ | ⟨h, -⟩
        · rw [ha] at h; cases h; exact (no hx).elim
        · rw [ha] at h; cases h
    · refine ⟨v, ?_, rfl, fun _ => rfl⟩
      rw [others g gf, mk.others g (lt_of_some hv) gf (fun e => nomatch e) fun fate hf c v' ho e => used ⟨fate, hf, c, v', ho, e⟩, hv]
  · rcases one x hx with ⟨_, _, c, _, _, -, -, hc⟩ | ⟨le, -⟩
    · rw [(paired c x.1 (alternateOf_some hc)).2] at no; cases no
    · exact le
  · obtain ⟨d, mem, rfl⟩ := List.mem_map.1 hd
    obtain ⟨ht, hs, hg⟩ := (is_lost d).1 mem
    rw [← tops] at ht
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ht
    obtain ⟨o', ho', ne, name⟩ := (found o ho).resolve_left fun m => (List.mem_append.1 m).elim hs hg
    refine ⟨o'.1, by rw [← tops]; exact List.mem_map_of_mem ho', ne, o.2, o'.2, b.old o ho, b.old o' ho', ?_⟩
    unfold SameName nameFor at name
    cases k : o.2.key <;> cases k' : o'.2.key <;> rw [k, k'] at name <;> simp at name ⊢ <;> exact name

section
variable {W : Type}

/-- `reconcileChildren` in a fiber that waits, when each child of now is described. `olds` are the fibers of before. -/
theorem reconcile_begun (refl : ∀ w, R w w) (P : Page W) {s : Store W} {f : Nat} {was : Row} {w : FiberNode} (p : Paired s.fibers) (hw : s.fibers[f]? = some w) (ready : Ready s.fibers f was)
    (nodup : (partOf s.fibers f :: was.parts s.fibers).Nodup) {olds : List Old} (line : Line was.first olds) (tops : olds.map (·.1) = was.tops) (b : Before s.fibers f none olds) {v : Val}
    {made : List Fate × List Nat} (says : fatesOf w.alternate.isSome olds (contentIn v) = some made) :
    ∃ first fs₁ gs, Gives (reconcileChildren P w.alternate f v) s () (s.put (fs₁.modify f ({ · with child := first }))) ∧
      Makes s.fibers fs₁ f s.entangledRenderLanes none made.1 made.2 first gs ∧ Begun R s.fibers f was first (fs₁.modify f ({ · with child := first })) := by
  have t : w.alternate.isSome = true ∨ olds = [] := by
    cases ready with
    | new hv _ _ _ => right; cases was_tops : olds with
      | nil => rfl
      | cons _ _ => rw [was_tops] at tops; cases tops
    | other hv _ ha _ _ _ _ => rw [hw] at hv; cases hv; rw [ha]; exact .inl rfl
  obtain ⟨first, fs₁, gs, run, mk⟩ := reconcile_gives P w.alternate.isSome b t line says
  refine ⟨first, fs₁, gs, ?_, mk, ?_⟩
  · have start : (reconcileChildren P w.alternate f v).run.run s = (do let child ← reconcileChildFibers P w.alternate.isSome f was.first v; write f ({ · with child }) : React W Unit).run.run s := by
      unfold reconcileChildren
      cases ready with
      | new hv _ no _ => rw [hw] at hv; cases hv; rw [no]; rfl
      | other hv _ ha hc _ cv _ =>
        rw [hw] at hv; cases hv
        rw [ha]
        simp only [Option.isSome_some, run_bind, run_read hc, cv]
    unfold Gives at *
    rw [start, run_bind, run]; rfl
  · obtain ⟨u, hu⟩ : ∃ u, u = w.lose made.2 := ⟨_, rfl⟩
    have at_ : (fs₁.modify f ({ · with child := first }))[f]? = some { u with child := first } := by rw [Array.getElem?_modify, ite_eq_left rfl, mk.up w hw, hu]; rfl
    have l := lose_links made.2 w
    rw [← hu] at l
    simp only [FiberNode.links, Prod.mk.injEq] at l
    have fresh := (ready.fresh hw).1
    have d := lose_drops made.2 fresh.1
    rw [← hu] at d
    have same : u.subtreeFlags = w.subtreeFlags ∧ Remains w u := by rw [hu, lose_is]; exact ⟨rfl, ⟨⟨rfl, rfl, rfl, rfl, .inl rfl⟩, fun _ _ => rfl⟩⟩
    have once : (olds.map (·.1)).Nodup := by rw [tops]; exact (nodup_of_parts (List.nodup_cons.1 nodup).2).sublist was.tops_all
    exact mk.begun refl p hw ready tops b nodup (fatesOf_uses says) (fatesOf_apart says once) (fatesOf_all says once)
      (fun fate hf => by
        have := fatesOf_flags says fate hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with h | h | h | h <;> rw [h] <;> rfl)
      (by rw [Array.size_modify]) (fun n ne => by rw [Array.getElem?_modify, ite_eq_right (Ne.symm ne)]) at_ (by simp only [FiberNode.links, l]) d same.1
      ⟨⟨same.2.key, same.2.number, same.2.type, same.2.other, same.2.tag⟩, same.2.node⟩

end

/-! ## An example -/

/-- A root that is shown with an element in it, and the other fiber of the root -/
private def shown : Array FiberNode := #[{ tag := 3, child := some 1, alternate := some 2 }, { tag := 5, return_ := some 0 }, { tag := 3, child := some 1, alternate := some 0 }]

-- A render can't say that the very element that is shown waits for it. It needs another fiber for that.
example : ¬ Begun (· = ·) shown 2 (.node 1 .nil .nil) (some 1) shown := fun h => by
  rcases h.next with ⟨e, -⟩ | ⟨ws, gone, lost, goes⟩
  · cases e
  · have waits := goes.waits
    cases ws with
    | nil => cases waits
    | cons x _ =>
      obtain ⟨g, was⟩ := x
      obtain ⟨e, -, w, hw, ret, -⟩ := waits
      cases e; cases hw; cases ret

end ReactDom.Client.Tree
