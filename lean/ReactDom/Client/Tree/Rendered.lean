import ReactDom.Client.Tree.Turns

/-!
# What a render leaves for the commit

`Works.built` says what has become of the fibers when a render is through, and what it has done: a tree `t : Work`. Here is the same in one piece (`Rendered`), as the phases of a commit want it. What
of that is still so when they have begun to change the fibers is `Finished`.

- **`Work.goneFrom f`** is what has gone from the fiber `f`. All that has gone has gone from one fiber (`gone_is_from`), and that's what the fiber has in its `deletions` (`goneFrom_drops`).
- **`Finished.goneApart`**: what has gone from one fiber is nothing of what is still there, and nothing of what has gone from another one.
-/

namespace ReactDom.Client.Tree

variable {α β : Type}

/-! ## What has gone from which fiber -/

/-- What has gone from the fiber `f` -/
def Work.goneFrom (f : Nat) : Work → List (Nat × Row)
  | .nil => []
  | .skipped g _ behind => if g = f then [] else behind.goneFrom f
  | .through g gone _ inside behind => if g = f then gone else if f ∈ inside.done then inside.goneFrom f else behind.goneFrom f

theorem flatMap_same {g h : α → List β} : ∀ {as : List α}, (∀ a ∈ as, g a = h a) → as.flatMap g = as.flatMap h
  | [], _ => rfl
  | a :: as, e => by rw [List.flatMap_cons, List.flatMap_cons, e a List.mem_cons_self, flatMap_same fun b hb => e b (List.mem_cons_of_mem _ hb)]

theorem flatMap_sub {g : α → List β} : ∀ {as bs : List α}, as.Sublist bs → (as.flatMap g).Sublist (bs.flatMap g)
  | _, _, .slnil => .refl _
  | _, _, .cons _ h => (flatMap_sub h).trans (List.sublist_append_right _ _)
  | _, _, .cons_cons _ h => .append (.refl _) (flatMap_sub h)

/-- All that has gone has gone from one of the fibers that the render has begun. -/
theorem gone_is_from : ∀ {t : Work}, t.done.Nodup → t.gone = t.done.flatMap t.goneFrom
  | .nil, _ => rfl
  | .skipped g inside behind, n => by
    obtain ⟨new, n⟩ := List.nodup_cons.1 n
    rw [Work.gone, Work.done, List.flatMap_cons, gone_is_from n]
    simp only [Work.goneFrom, ite_true, List.nil_append]
    exact flatMap_same fun f hf => by rw [ite_eq_right]; rintro rfl; exact new hf
  | .through g gone _ inside behind, n => by
    obtain ⟨new, n⟩ := List.nodup_cons.1 n
    obtain ⟨n₁, n₂, apart⟩ := List.nodup_append.1 n
    rw [Work.gone, Work.done, List.flatMap_cons, List.flatMap_append, gone_is_from n₁, gone_is_from n₂]
    simp only [Work.goneFrom, ite_true]
    congr 2
    · exact flatMap_same fun f hf => by rw [ite_eq_right (by rintro rfl; exact new (List.mem_append_left _ hf)), ite_eq_left hf]
    · exact flatMap_same fun f hf => by rw [ite_eq_right (by rintro rfl; exact new (List.mem_append_right _ hf)), ite_eq_right fun m => apart f m f hf rfl]

theorem goneFrom_drops {fs : Array FiberNode} : ∀ {t : Work}, Marked fs t → t.done.Nodup → ∀ f ∈ t.done, ∃ w, fs[f]? = some w ∧ w.Drops ((t.goneFrom f).map (·.1))
  | .skipped g inside behind, ⟨⟨w, hw, drops, _⟩, m⟩, n, f, hf => by
    obtain ⟨new, n⟩ := List.nodup_cons.1 n
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨w, hw, by simpa [Work.goneFrom] using drops⟩
    · rw [Work.goneFrom, ite_eq_right (by rintro rfl; exact new hf)]; exact goneFrom_drops m n f hf
  | .through g gone _ inside behind, ⟨⟨w, hw, drops, _⟩, _, m₁, m₂⟩, n, f, hf => by
    obtain ⟨new, n⟩ := List.nodup_cons.1 n
    obtain ⟨n₁, n₂, apart⟩ := List.nodup_append.1 n
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨w, hw, by simpa [Work.goneFrom] using drops⟩
    · rw [Work.goneFrom, ite_eq_right (by rintro rfl; exact new hf)]
      rcases List.mem_append.1 hf with hf | hf
      · rw [ite_eq_left hf]; exact goneFrom_drops m₁ n₁ f hf
      · rw [ite_eq_right fun m => apart f m f hf rfl]; exact goneFrom_drops m₂ n₂ f hf

theorem pairwise_two {R : α → α → Prop} (symm : ∀ {a b}, R a b → R b a) : ∀ {as : List α}, as.Pairwise R → ∀ a ∈ as, ∀ b ∈ as, a ≠ b → R a b
  | c :: as, h, a, ha, b, hb, ne => by
    obtain ⟨first, h⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with rfl | ma <;> rcases List.mem_cons.1 hb with rfl | mb
    · exact absurd rfl ne
    · exact first b mb
    · exact symm (first a ma)
    · exact pairwise_two symm h a ma b mb ne

/-- All fibers in these rows -/
def fibersOf (ds : List (Nat × Row)) : List Nat := ds.flatMap fun d => d.1 :: d.2.all

theorem partsOf_fibers (fs : Array FiberNode) (ds : List (Nat × Row)) : partsOf fs ds = (fibersOf ds).map (partOf fs) := by
  unfold partsOf fibersOf Row.parts
  rw [List.map_flatMap]; rfl

theorem goneFrom_none {f : Nat} : ∀ {t : Work}, f ∉ t.done → t.goneFrom f = []
  | .nil, _ => rfl
  | .skipped g _ behind, no => by
    simp only [Work.done, List.mem_cons, not_or] at no
    rw [Work.goneFrom]; split <;> first | rfl | exact goneFrom_none no.2
  | .through g _ _ inside behind, no => by
    simp only [Work.done, List.mem_cons, List.mem_append, not_or] at no
    rw [Work.goneFrom, ite_eq_right (Ne.symm no.1), ite_eq_right no.2.1]; exact goneFrom_none no.2.2

/-- The fibers that were in the fiber `f` before the render: the first one is the child of its alternate, and the others come behind it. -/
inductive Former (fs : Array FiberNode) (f : Nat) : Nat → Prop where
  | first {c x : Nat} {v : FiberNode} : alternateOf fs f = some c → fs[c]? = some v → v.child = some x → Former fs f x
  | next {x y : Nat} {w : FiberNode} : Former fs f x → fs[x]? = some w → w.sibling = some y → Former fs f y

/-- All of them are in such a chain. -/
theorem Former.chain {fs : Array FiberNode} {f : Nat} {now away : List Nat} (h : Replaced fs f now away) {x : Nat} (o : Former fs f x) : (∃ y ∈ now, alternateOf fs y = some x) ∨ x ∈ away := by
  have next : ∀ {os : List Nat} {first : Option Nat}, Chain fs first os → (∀ x, first = some x → x ∈ os) ∧ ∀ x ∈ os, ∀ w, fs[x]? = some w → ∀ y, w.sibling = some y → y ∈ os := by
    intro os
    induction os with
    | nil =>
      intro first c
      refine ⟨fun x e => ?_, fun _ h => nomatch h⟩
      rw [show first = none from c] at e; cases e
    | cons o os ih =>
      rintro first ⟨rfl, w, hw, c⟩
      obtain ⟨a, b⟩ := ih c
      refine ⟨fun x e => by cases e; exact List.mem_cons_self, fun x hx v hv y hy => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hw.symm.trans hv; exact List.mem_cons_of_mem _ (a y hy)
      · exact List.mem_cons_of_mem _ (b x hx v hv y hy)
  have all : ∃ c v olds, alternateOf fs f = some c ∧ fs[c]? = some v ∧ Chain fs v.child olds ∧ (∀ o ∈ olds, (∃ g ∈ now, alternateOf fs g = some o) ∨ o ∈ away) ∧ x ∈ olds := by
    induction o with
    | @first c x v a hv e =>
      obtain ⟨olds, chain, all⟩ := h c v a hv
      exact ⟨c, v, olds, a, hv, chain, all, (next chain).1 x e⟩
    | @next x y w _ hw e ih =>
      obtain ⟨c, v, olds, a, hv, chain, all, hx⟩ := ih
      exact ⟨c, v, olds, a, hv, chain, all, (next chain).2 x hx w hw y e⟩
  obtain ⟨_, _, _, _, _, _, all, hx⟩ := all
  exact all x hx

/-- What isn't in the fiber `f` any more -/
def Work.awayFrom (f : Nat) : Work → List (Nat × Row)
  | .nil => []
  | .skipped g _ behind => if g = f then [] else behind.awayFrom f
  | .through g gone lost inside behind => if g = f then gone ++ lost else if f ∈ inside.done then inside.awayFrom f else behind.awayFrom f

theorem away_is_from : ∀ {t : Work}, t.done.Nodup → t.away = t.done.flatMap t.awayFrom
  | .nil, _ => rfl
  | .skipped g inside behind, n => by
    obtain ⟨new, n⟩ := List.nodup_cons.1 n
    rw [Work.away, Work.done, List.flatMap_cons, away_is_from n]
    simp only [Work.awayFrom, ite_true, List.nil_append]
    exact flatMap_same fun f hf => by rw [ite_eq_right]; rintro rfl; exact new hf
  | .through g gone lost inside behind, n => by
    obtain ⟨new, n⟩ := List.nodup_cons.1 n
    obtain ⟨n₁, n₂, apart⟩ := List.nodup_append.1 n
    rw [Work.away, Work.done, List.flatMap_cons, List.flatMap_append, away_is_from n₁, away_is_from n₂]
    simp only [Work.awayFrom, ite_true]
    congr 2
    · exact flatMap_same fun f hf => by rw [ite_eq_right (by rintro rfl; exact new (List.mem_append_left _ hf)), ite_eq_left hf]
    · exact flatMap_same fun f hf => by rw [ite_eq_right (by rintro rfl; exact new (List.mem_append_right _ hf)), ite_eq_right fun m => apart f m f hf rfl]

theorem goneFrom_awayFrom (f : Nat) : ∀ t : Work, ∀ d ∈ t.goneFrom f, d ∈ t.awayFrom f
  | .nil, _, h => nomatch h
  | .skipped g _ behind, d, h => by
    unfold Work.goneFrom at h; unfold Work.awayFrom
    split at h
    · cases h
    · next e => rw [ite_eq_right e]; exact goneFrom_awayFrom f behind d h
  | .through g gone lost inside behind, d, h => by
    unfold Work.goneFrom at h; unfold Work.awayFrom
    split at h
    · next e => rw [ite_eq_left e]; exact List.mem_append_left _ h
    · next e =>
      rw [ite_eq_right e]
      split at h
      · next e => rw [ite_eq_left e]; exact goneFrom_awayFrom f inside d h
      · next e => rw [ite_eq_right e]; exact goneFrom_awayFrom f behind d h

/-- When something has gone from a fiber, the render went into it. So what was in it has been replaced. -/
theorem replaced_from {fs : Array FiberNode} : ∀ {t : Work}, Marked fs t → t.done.Nodup → ∀ g ∈ t.done, hasFlag fs 16 g = true →
    ∃ now, (∀ y ∈ now, y ∈ t.row.all) ∧ Replaced fs g now ((t.awayFrom g).map (·.1))
  | .skipped g inside behind, ⟨⟨w, hw, drops, _⟩, m⟩, n, f, hf, flag => by
    obtain ⟨new, n⟩ := List.nodup_cons.1 n
    rcases List.mem_cons.1 hf with rfl | hf
    · simp only [hasFlag, hw, Option.map_some, Option.getD_some] at flag
      rw [drops.2] at flag; cases flag
    · obtain ⟨now, sub, r⟩ := replaced_from m n f hf flag
      exact ⟨now, fun y hy => List.mem_cons_of_mem _ (List.mem_append_right _ (sub y hy)), by rw [Work.awayFrom, ite_eq_right (by rintro rfl; exact new hf)]; exact r⟩
  | .through g gone lost inside behind, ⟨_, r, m₁, m₂⟩, n, f, hf, flag => by
    obtain ⟨new, n⟩ := List.nodup_cons.1 n
    obtain ⟨n₁, n₂, apart⟩ := List.nodup_append.1 n
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨_, fun y hy => List.mem_cons_of_mem _ (List.mem_append_left _ (inside.row.tops_all.subset hy)), by rw [Work.awayFrom, ite_eq_left rfl]; exact r⟩
    · rw [Work.awayFrom, ite_eq_right (by rintro rfl; exact new hf)]
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨now, sub, r⟩ := replaced_from m₁ n₁ f hf flag
        exact ⟨now, fun y hy => List.mem_cons_of_mem _ (List.mem_append_left _ (sub y hy)), by rw [ite_eq_left hf]; exact r⟩
      · obtain ⟨now, sub, r⟩ := replaced_from m₂ n₂ f hf flag
        exact ⟨now, fun y hy => List.mem_cons_of_mem _ (List.mem_append_right _ (sub y hy)), by rw [ite_eq_right fun m => apart f m f hf rfl]; exact r⟩

/-! ## A finished render -/

/-- The fibers as a render leaves them, for as long as the commit is at work: they stand for a row, each part of the page is there once, and what has gone is still there, each in the `deletions` of
the fiber that it has gone from. -/
structure Finished (fs : Array FiberNode) (t : Work) : Prop where
  stands : Stands fs t.row
  paired : Paired fs
  nodup : (t.row.parts fs ++ partsOf fs t.gone).Nodup
  gone : ∀ d ∈ t.gone, Holds fs d
  drops : ∀ f ∈ t.done, ∃ w, fs[f]? = some w ∧ w.Drops ((t.goneFrom f).map (·.1))
  /-- When something has gone from a fiber, those that were in it before are other ones than those that are there now, and than those that have gone from somewhere else. -/
  old : ∀ g ∈ t.done, hasFlag fs 16 g = true → ∀ x, Former fs g x → x ∉ t.row.all ∧ ∀ h ∈ t.done, h ≠ g → x ∉ fibersOf (t.goneFrom h)

/-- The same before the commit, when every pointer up is right, and every fiber knows by its flags whether there is something to do in it -/
structure Rendered (fs : Array FiberNode) (t : Work) : Prop extends Finished fs t where
  returns : Returns fs none t.row
  marked : Marked fs t

section
variable {fs : Array FiberNode} {t : Work}

theorem Finished.once (h : Finished fs t) : t.row.all.Nodup := nodup_of_parts (List.nodup_append.1 h.nodup).1
theorem done_once (h : t.row.all.Nodup) : t.done.Nodup := by rw [← begun_all]; exact (begun_sublist t).nodup h

theorem Built.rendered {R : FiberNode → FiberNode → Prop} {fs₀ : Array FiberNode} {ws : List (Nat × Row)} (b : Built R fs₀ none ws fs t) (right : ∀ w ∈ ws, Inner fs₀ w.2) : Rendered fs t := by
  have p := b.only.paired
  obtain ⟨rows, aways, apart⟩ := List.nodup_append.1 (show (t.row.parts fs ++ partsOf fs t.away).Nodup from b.nodup)
  have n := done_once (nodup_of_parts rows)
  have gone : (partsOf fs t.gone).Sublist (partsOf fs t.away) := by rw [partsOf_fibers, partsOf_fibers]; exact (flatMap_sub (gone_away t)).map _
  refine { stands := b.stands, paired := p, nodup := b.nodup.sublist (.append (.refl _) gone), gone := fun d hd => b.away d ((gone_away t).subset hd), returns := b.returns right, marked := b.marked
           drops := goneFrom_drops b.marked n, old := fun g hg flag x o => ?_ }
  obtain ⟨now, sub, r⟩ := replaced_from b.marked n g hg flag
  have from_ : ∀ f ∈ t.done, ∀ y ∈ fibersOf (t.awayFrom f), partOf fs y ∈ partsOf fs t.away := fun f hf y hy => by
    obtain ⟨d, hd, hy⟩ := List.mem_flatMap.1 hy
    rw [partsOf_fibers, away_is_from n]
    exact List.mem_map_of_mem (List.mem_flatMap.2 ⟨d, List.mem_flatMap.2 ⟨f, hf, hd⟩, hy⟩)
  have goneAway : ∀ f, ∀ y ∈ fibersOf (t.goneFrom f), y ∈ fibersOf (t.awayFrom f) := fun f y hy => by
    obtain ⟨d, hd, hy⟩ := List.mem_flatMap.1 hy
    exact List.mem_flatMap.2 ⟨d, goneFrom_awayFrom f t d hd, hy⟩
  rcases o.chain r with ⟨y, hy, a⟩ | m
  · -- it's the alternate of one that is there now
    have hy := sub y hy
    have same := p.other a
    refine ⟨fun hx => (p y x a).1 (of_nodup_map rows x hx y hy same), fun h hh _ m => ?_⟩
    exact apart _ (List.mem_map_of_mem hy) _ (from_ h hh x (goneAway h x m)) same.symm
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 m
    have mem : d.1 ∈ fibersOf (t.awayFrom g) := List.mem_flatMap.2 ⟨d, hd, List.mem_cons_self⟩
    refine ⟨fun hx => apart _ (List.mem_map_of_mem hx) _ (from_ g hg _ mem) rfl, fun h hh ne m => ?_⟩
    have parts : (t.done.flatMap fun f => (fibersOf (t.awayFrom f)).map (partOf fs)).Nodup := by
      rw [partsOf_fibers, away_is_from n] at aways
      have : (fibersOf (t.done.flatMap t.awayFrom)).map (partOf fs) = t.done.flatMap fun f => (fibersOf (t.awayFrom f)).map (partOf fs) := by
        unfold fibersOf; rw [List.flatMap_assoc, List.map_flatMap]
      rwa [this] at aways
    exact pairwise_two (fun h x hx y hy => (h y hy x hx).symm) (List.pairwise_flatMap.1 parts).2 g hg h hh ne.symm _ (List.mem_map_of_mem mem) _ (List.mem_map_of_mem (goneAway h _ m)) rfl

/-- What has gone from one fiber is no part of what has gone from another one, and none of what is still there. -/
theorem Finished.goneApart (h : Finished fs t) {f : Nat} (hf : f ∈ t.done) :
    (∀ d ∈ t.goneFrom f, d ∈ t.gone) ∧ ((fibersOf (t.goneFrom f)).map (partOf fs)).Nodup ∧ (∀ x ∈ fibersOf (t.goneFrom f), ∀ y ∈ t.row.all, partOf fs x ≠ partOf fs y) ∧
      ∀ g ∈ t.done, g ≠ f → ∀ x ∈ fibersOf (t.goneFrom f), ∀ y ∈ fibersOf (t.goneFrom g), partOf fs x ≠ partOf fs y := by
  have n := done_once h.once
  have all := gone_is_from n
  have sub : ∀ f ∈ t.done, ∀ d ∈ t.goneFrom f, d ∈ t.gone := fun f hf d hd => by rw [all]; exact List.mem_flatMap.2 ⟨f, hf, hd⟩
  obtain ⟨-, n', apart⟩ := List.nodup_append.1 h.nodup
  have parts : (t.done.flatMap fun f => (fibersOf (t.goneFrom f)).map (partOf fs)).Nodup := by
    rw [partsOf_fibers, all] at n'
    have : (fibersOf (t.done.flatMap t.goneFrom)).map (partOf fs) = t.done.flatMap fun f => (fibersOf (t.goneFrom f)).map (partOf fs) := by
      unfold fibersOf; rw [List.flatMap_assoc, List.map_flatMap]
    rwa [this] at n'
  obtain ⟨each, two⟩ := List.pairwise_flatMap.1 parts
  refine ⟨sub f hf, each f hf, fun x hx y hy e => ?_, fun g hg ne x hx y hy => ?_⟩
  · obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 hx
    refine apart _ (List.mem_map_of_mem hy) _ ?_ e.symm
    rw [partsOf_fibers]
    exact List.mem_map_of_mem (List.mem_flatMap.2 ⟨d, sub f hf d hd, hx⟩)
  · exact pairwise_two (fun h x hx y hy => (h y hy x hx).symm) two f hf g hg ne.symm _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)

/-- And neither is its alternate. -/
theorem Finished.apart (h : Finished fs t) {f : Nat} (hf : f ∈ t.done) {d : Nat × Row} (hd : d ∈ t.goneFrom f) :
    (d.1 :: d.2.all).Nodup ∧ d.1 ∉ t.row.all ∧ ∀ a, alternateOf fs d.1 = some a → a ∉ t.row.all := by
  obtain ⟨-, n, there, -⟩ := h.goneApart hf
  have mem : d.1 ∈ fibersOf (t.goneFrom f) := List.mem_flatMap.2 ⟨d, hd, List.mem_cons_self⟩
  refine ⟨?_, fun m => there _ mem _ m rfl, fun a ha m => there _ mem a m (h.paired.other ha).symm⟩
  have := (List.pairwise_map.1 n).imp (S := (· ≠ ·)) fun ne e => ne (by rw [e])
  exact (List.pairwise_flatMap.1 this).1 d hd

end

end ReactDom.Client.Tree
