import ReactDom.Client.Tree.Fates
import ReactDom.Client.Tree.Rows
import ReactDom.Client.Tree.Runs

/-!
# Which fibers stay, on a store

`reconcile_gives`: what `reconcileChildFibers` does on a store is what `fatesOf` (`Fates.lean`) says of lists, for fibers with any tag.

- Before (`Before`), `olds` are the fibers that are in the fiber `r` now, one behind the other (`Line`), and each of them is for another part of the page. A row that stands has such fibers at its top
  (`before_of`).
- Afterwards (`Makes`), the fibers `gs` stand one behind the other in `r`, one for each child that shows something. `MadeRow` has all that is in them: it's what `Fate.made` says. Where a fiber stays,
  the child has its alternate (`Fate.At`), with the same states, the same node, and the same fibers in it. What goes is in `deletions` of `r`. Nothing else has changed.

The loops of React add one child at a time. `step_gives` is such a step on the store, `Makes.cons` puts a step in front of the others, and so each loop is one induction (`Comes.cons`).
-/

namespace ReactDom.Client.Tree

/-! ## On a store -/

/-- What `createWorkInProgress`, line 2668, makes of the fiber `c`: all that this one has, but what the next render finds out again. `own` is what the other fiber was before. -/
def wip (c : Nat) (v own : FiberNode) (props : Val) : FiberNode := { v with
  tag := own.tag, key := own.key, elementType := own.elementType, stateNode := own.stateNode, return_ := own.return_, alternate := some c
  pendingProps := props, flags := v.flags &&& 1206910976, subtreeFlags := 0, deletions := none }

/-- The fiber of a child in the fiber `r`. `own` is what this fiber was before, when it isn't a new one. -/
def Fate.made (fate : Fate) (r : Nat) (lanes : Lanes) (own : FiberNode) (sibling : Option Nat) : FiberNode := match fate.old with
  | some (c, v) => { wip c v own fate.form.gets with index := fate.index, sibling, return_ := some r, ref := fate.form.ref.getD v.ref, flags := v.flags &&& 1206910976 ||| fate.flags }
  | none =>
    { tag := fate.form.tag, pendingProps := fate.form.gets, key := fate.form.key, elementType := fate.form.type, type := fate.form.type, lanes, return_ := some r, ref := fate.form.ref.getD .null
      index := fate.index, sibling, flags := fate.flags }

/-- `g` is the fiber of a child now: a new one, or the alternate of the one that stays. That's a new one, too, when there was none. -/
def Fate.At (fate : Fate) (fs fs' : Array FiberNode) (r : Nat) (lanes : Lanes) (g : Nat) (sibling : Option Nat) : Prop := match fate.old with
  | none => fs.size ≤ g ∧ fs'[g]? = some (fate.made r lanes default sibling)
  | some (c, v) => fs[c]? = some v ∧ fs'[c]? = some { v with alternate := some g } ∧
    ∃ own : FiberNode, (v.alternate = some g ∧ fs[g]? = some own ∨ v.alternate = none ∧ fs.size ≤ g ∧ own = v) ∧ fs'[g]? = some (fate.made r lanes own sibling)

theorem made_links (fate : Fate) (r : Nat) (lanes : Lanes) (own : FiberNode) (sibling : Option Nat) : (fate.made r lanes own sibling).child = fate.old.bind (·.2.child) ∧
    (fate.made r lanes own sibling).sibling = sibling ∧ (fate.made r lanes own sibling).return_ = some r ∧ (fate.made r lanes own sibling).alternate = fate.old.map (·.1) := by
  unfold Fate.made; split <;> next h => rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem Fate.At.at_ {fate : Fate} {fs fs' : Array FiberNode} {r : Nat} {lanes : Lanes} {g : Nat} {sibling : Option Nat} (h : fate.At fs fs' r lanes g sibling) : ∃ own,
    fs'[g]? = some (fate.made r lanes own sibling) := by
  unfold Fate.At at h
  split at h
  · exact ⟨_, h.2⟩
  · exact h.2.2.imp fun _ h => h.2

/-- `deleteChild`, line 3583 -/
def _root_.ReactDom.Client.FiberNode.loses (w : FiberNode) (child : Nat) : FiberNode := match w.deletions with
  | none => { w with deletions := some [child], flags := w.flags ||| 16 }
  | some ds => { w with deletions := some (ds ++ [child]) }

def _root_.ReactDom.Client.FiberNode.lose (w : FiberNode) (gone : List Nat) : FiberNode := gone.foldl FiberNode.loses w

theorem lose_is (gone : List Nat) : ∀ w : FiberNode, w.lose gone = { w with flags := (w.lose gone).flags, deletions := (w.lose gone).deletions } := by
  induction gone with
  | nil => exact fun _ => rfl
  | cons d gone ih =>
    intro w
    have one : w.loses d = { w with flags := (w.loses d).flags, deletions := (w.loses d).deletions } := by unfold FiberNode.loses; split <;> rfl
    show (w.loses d).lose gone = { w with flags := ((w.loses d).lose gone).flags, deletions := ((w.loses d).lose gone).deletions }
    rw [ih (w.loses d)]
    rw [one]

theorem lose_links (gone : List Nat) (w : FiberNode) : (w.lose gone).links = w.links := by rw [lose_is]; rfl

theorem lose_alternate (gone : List Nat) (w : FiberNode) : (w.lose gone).alternate = w.alternate := congrArg (·.2.2.2) (lose_links gone w)

theorem lose_append (w : FiberNode) (as bs : List Nat) : w.lose (as ++ bs) = (w.lose as).lose bs := List.foldl_append

/-- One child has come: `g` stands behind `prev` in the fiber `r`, and `gone` has been taken away from that one. -/
structure Step (fs fs' : Array FiberNode) (r : Nat) (lanes : Lanes) (prev : Option Nat) (fate : Fate) (gone : List Nat) (g : Nat) : Prop where
  here : fate.At fs fs' r lanes g none
  before : ∀ p pw, prev = some p → fs[p]? = some pw → fs'[p]? = some { pw with sibling := some g }
  up : ∀ rw, fs[r]? = some rw → fs'[r]? = some (rw.lose gone)
  others : ∀ n, n < fs.size → n ≠ g → n ≠ r → prev ≠ some n → (∀ c v, fate.old = some (c, v) → n ≠ c) → fs'[n]? = fs[n]?
  size : fs.size ≤ fs'.size ∧ g < fs'.size ∧ ∀ n, fs.size ≤ n → n < fs'.size → n = g

/-- What is so before some children come: the fiber `r` that they come into, the one behind which they stand, and the fibers of before are for parts of their own. -/
structure Before (fs : Array FiberNode) (r : Nat) (prev : Option Nat) (olds : List Old) : Prop where
  paired : Paired fs
  up : ∃ rw, fs[r]? = some rw
  before : ∀ p, prev = some p → ∃ pw, fs[p]? = some pw ∧ pw.sibling = none
  old : ∀ o ∈ olds, fs[o.1]? = some o.2
  nodup : ((r :: (prev.toList ++ olds.map (·.1))).map (partOf fs)).Nodup

theorem Before.apart {fs : Array FiberNode} {r : Nat} {prev : Option Nat} {olds : List Old} (b : Before fs r prev olds) :
    (∀ p, prev = some p → partOf fs p ≠ partOf fs r) ∧ (∀ o ∈ olds, partOf fs o.1 ≠ partOf fs r ∧ ∀ p, prev = some p → partOf fs o.1 ≠ partOf fs p) ∧ (olds.map fun o => partOf fs o.1).Nodup := by
  have := b.nodup
  simp only [List.map_cons, List.map_append, List.nodup_cons, List.mem_append, List.mem_map, not_or, not_exists, not_and, List.nodup_append, Option.mem_toList, List.map_map] at this
  obtain ⟨⟨a₁, a₂⟩, -, a₃, a₄⟩ := this
  refine ⟨fun p e => a₁ p e, fun o ho => ⟨a₂ o ho, fun p e => (a₄ _ ⟨p, e, rfl⟩ _ ⟨o, ho, rfl⟩).symm⟩, a₃⟩

theorem Step.alternates {fs fs' : Array FiberNode} {r : Nat} {lanes : Lanes} {prev : Option Nat} {fate : Fate} {gone : List Nat} {g : Nat} (h : Step fs fs' r lanes prev fate gone g) {olds : List Old}
    (b : Before fs r prev olds) :
    ∀ n, alternateOf fs' n = if n = g then fate.old.map (·.1) else if fate.old.map (·.1) = some n then some g else alternateOf fs n := by
  obtain ⟨a₁, a₂, -⟩ := b.apart
  obtain ⟨rw, hr⟩ := b.up
  intro n
  by_cases e : n = g
  · subst e
    have := h.here
    unfold Fate.At Fate.made at this
    rw [ite_eq_left rfl]
    split at this
    · next ho => rw [alternateOf_some this.2, ho]; rfl
    · next c v ho => obtain ⟨-, -, own, -, e⟩ := this; rw [alternateOf_some e, ho]; rfl
  rw [ite_eq_right e]
  by_cases hc : fate.old.map (·.1) = some n
  · rw [ite_eq_left hc]
    obtain ⟨⟨c, v⟩, ho, rfl⟩ := Option.map_eq_some_iff.1 hc
    have := h.here
    unfold Fate.At at this
    rw [ho] at this
    rw [alternateOf_some this.2.1]
  rw [ite_eq_right hc]
  by_cases er : n = r
  · subst er
    rw [alternateOf_some (h.up rw hr), alternateOf_some hr, lose_alternate gone rw]
  by_cases ep : prev = some n
  · obtain ⟨pw, hp, -⟩ := b.before n ep
    rw [alternateOf_some (h.before n pw ep hp), alternateOf_some hp]
  by_cases lt : n < fs.size
  · unfold alternateOf
    rw [h.others n lt e er ep fun c v ho hn => hc (by rw [ho, hn]; rfl)]
  · have : ¬ n < fs'.size := fun lt' => e (h.size.2.2 n (Nat.le_of_not_lt lt) lt')
    unfold alternateOf
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt lt), Array.getElem?_eq_none (Nat.le_of_not_lt this)]

/-- The fibers of before are for the same parts as before, and the new one is for that of the one that stays, or for one of its own. -/
theorem Step.parts {fs fs' : Array FiberNode} {r : Nat} {lanes : Lanes} {prev : Option Nat} {fate : Fate} {gone : List Nat} {g : Nat} (h : Step fs fs' r lanes prev fate gone g) {olds : List Old}
    (b : Before fs r prev olds) :
    Paired fs' ∧ (∀ n, n < fs.size → partOf fs' n = partOf fs n) ∧ partOf fs' g = (match fate.old with | some (c, _) => partOf fs c | none => g) := by
  have alt := h.alternates b
  have p := b.paired
  have here := h.here
  unfold Fate.At at here
  cases ho : fate.old with
  | none =>
    simp only [ho, Option.map_none, reduceCtorEq, ite_false] at alt here
    have new : ∀ n, alternateOf fs n = some g → False := fun n e => by
      have := alternateOf_lt (p n g e).2; omega
    have gone : alternateOf fs g = none := by unfold alternateOf; rw [Array.getElem?_eq_none here.1]; rfl
    refine ⟨fun f a e => ?_, fun n lt => ?_, ?_⟩
    · rw [alt] at e ⊢
      split at e
      · cases e
      · obtain ⟨ne, back⟩ := p f a e
        rw [ite_eq_right fun e' : a = g => new f (e' ▸ e)]; exact ⟨ne, back⟩
    · unfold partOf; rw [alt, ite_eq_right (by omega)]
    · exact partOf_new (by rw [alt, ite_eq_left rfl])
  | some o =>
    obtain ⟨c, v⟩ := o
    simp only [ho, Option.map_some, Option.some.injEq] at alt here
    obtain ⟨hv, -, own, hg, -⟩ := here
    have vc : alternateOf fs c = v.alternate := alternateOf_some hv
    have ltc := lt_of_some hv
    have cg : c ≠ g ∧ (∀ n, n ≠ c → alternateOf fs n = some g → False) ∧ (∀ n, alternateOf fs g = some n → n = c) ∧ (g < fs.size → alternateOf fs g = some c) := by
      rcases hg with ⟨a, hown⟩ | ⟨a, le, -⟩
      · obtain ⟨ne, back⟩ := p c g (vc.trans a)
        exact ⟨ne.symm, fun n hn e => hn (by have := (p n g e).2; rw [back] at this; cases this; rfl), fun n e => by rw [back] at e; cases e; rfl, fun _ => back⟩
      · exact ⟨by omega, fun n _ e => by have := alternateOf_lt (p n g e).2; omega, fun n e => by have := alternateOf_lt e; omega, fun _ => by omega⟩
    obtain ⟨ne, c₁, c₂, c₃⟩ := cg
    have parts : ∀ n, n < fs.size → partOf fs' n = partOf fs n := fun n lt => by
      unfold partOf; rw [alt]
      by_cases e : n = g
      · subst e; rw [ite_eq_left rfl, c₃ lt]
      · rw [ite_eq_right e]
        by_cases e' : c = n
        · subst e'; rw [ite_eq_left rfl, vc]
          rcases hg with ⟨a, -⟩ | ⟨a, le, -⟩
          · rw [a]
          · rw [a]; simp only; omega
        · rw [ite_eq_right e']
    have paired : Paired fs' := fun f a e => by
      rw [alt] at e ⊢
      split at e
      · next hf => cases e; subst hf; exact ⟨ne, by rw [ite_eq_right ne, ite_eq_left rfl]⟩
      · next hf =>
        split at e
        · next hc => cases e; subst hc; exact ⟨ne.symm, ite_eq_left rfl⟩
        · next hc =>
          obtain ⟨n₁, back⟩ := p f a e
          have a₁ : a ≠ g := fun h => c₁ f (Ne.symm hc) (h ▸ e)
          have a₂ : c ≠ a := fun h => by subst h; exact hf (by
            rw [vc] at back
            rcases hg with ⟨a, -⟩ | ⟨a, -⟩
            · rw [a] at back; cases back; rfl
            · rw [a] at back; cases back)
          rw [ite_eq_right a₁, ite_eq_right a₂]; exact ⟨n₁, back⟩
    refine ⟨paired, parts, ?_⟩
    simp only
    rw [← parts c ltc]
    exact paired.other (by rw [alt, ite_eq_right ne, ite_eq_left rfl])

/-- The part of the page that a child is for -/
def Fate.part (fate : Fate) (fs : Array FiberNode) (g : Nat) : Nat := match fate.old with
  | some (c, _) => partOf fs c
  | none => g

theorem Step.lt_or {fs fs' : Array FiberNode} {r : Nat} {lanes : Lanes} {prev : Option Nat} {fate : Fate} {gone : List Nat} {g : Nat} (h : Step fs fs' r lanes prev fate gone g) (p : Paired fs) :
    (fs.size ≤ g) ∨ (∃ c v, fate.old = some (c, v) ∧ partOf fs g = partOf fs c) := by
  have := h.here
  unfold Fate.At at this
  split at this
  · exact .inl this.1
  · next c v ho =>
    obtain ⟨hv, -, own, (⟨a, -⟩ | ⟨-, le, -⟩), -⟩ := this
    · exact .inr ⟨c, v, ho, p.other ((alternateOf_some hv).trans a)⟩
    · exact .inl le

theorem Step.keeps {fs fs' : Array FiberNode} {r : Nat} {lanes : Lanes} {prev : Option Nat} {fate : Fate} {gone : List Nat} {g : Nat} (h : Step fs fs' r lanes prev fate gone g) (p : Paired fs)
    {n : Nat} (lt : n < fs.size) (nr : n ≠ r) (np : prev ≠ some n) (out : ∀ c v, fate.old = some (c, v) → partOf fs n ≠ partOf fs c) : fs'[n]? = fs[n]? := by
  refine h.others n lt (fun e => ?_) nr np fun c v ho e => out c v ho (by rw [e])
  rcases h.lt_or p with le | ⟨c, v, ho, e'⟩
  · omega
  · exact out c v ho (by rw [e, e'])

/-- What is so before the next child comes -/
theorem Before.next {fs fs' : Array FiberNode} {r : Nat} {lanes : Lanes} {prev : Option Nat} {fate : Fate} {gone : List Nat} {g : Nat} {olds rest : List Old} (b : Before fs r prev olds)
    (h : Step fs fs' r lanes prev fate gone g) (mem : ∀ o, fate.old = some o → o ∈ olds) (sub : rest.Sublist olds) (ne : ∀ o ∈ rest, fate.old ≠ some o) : Before fs' r (some g) rest := by
  obtain ⟨paired, parts, part⟩ := h.parts b
  obtain ⟨a₁, a₂, a₃⟩ := b.apart
  obtain ⟨rw, hr⟩ := b.up
  have lt : ∀ o ∈ rest, o.1 < fs.size := fun o ho => lt_of_some (b.old o (sub.subset ho))
  have far : ∀ o ∈ rest, ∀ c v, fate.old = some (c, v) → partOf fs o.1 ≠ partOf fs c := fun o ho c v hc e =>
    ne o ho (by rw [hc, of_nodup_map (f := fun o : Old => partOf fs o.1) a₃ o (sub.subset ho) (c, v) (mem _ hc) e])
  refine ⟨paired, ⟨_, h.up rw hr⟩, fun p e => ?_, fun o ho => ?_, ?_⟩
  · cases e
    obtain ⟨own, hg⟩ := h.here.at_
    exact ⟨_, hg, (made_links ..).2.1⟩
  · rw [h.keeps b.paired (lt o ho) (fun e => (a₂ o (sub.subset ho)).1 (by rw [e])) (fun e => (a₂ o (sub.subset ho)).2 _ e rfl) (far o ho)]
    exact b.old o (sub.subset ho)
  · have same : rest.map (fun o => partOf fs' o.1) = rest.map fun o => partOf fs o.1 := List.map_congr_left fun o ho => parts _ (lt o ho)
    simp only [Option.toList_some, List.singleton_append, List.map_cons, List.map_map, List.nodup_cons, List.mem_cons, not_or]
    rw [show (partOf fs' ∘ fun x : Old => x.1) = fun o => partOf fs' o.1 from rfl, same]
    have gr : partOf fs' g ≠ partOf fs r ∧ ∀ o ∈ rest, partOf fs' g ≠ partOf fs o.1 := by
      rw [part]
      cases ho : fate.old with
      | none =>
        have here := h.here
        unfold Fate.At at here
        rw [ho] at here
        have le := partOf_le fs r
        have := lt_of_some hr
        exact ⟨by simp only; omega, fun o ho => by have := partOf_le fs o.1; have := lt o ho; simp only; omega⟩
      | some o => exact ⟨(a₂ o (mem o ho)).1, fun o' ho' e => far o' ho' o.1 o.2 ho e.symm⟩
    refine ⟨⟨by rw [parts r (lt_of_some hr)]; exact gr.1.symm, fun m => ?_⟩, fun m => ?_, a₃.sublist (sub.map _)⟩
    · obtain ⟨o, ho, e⟩ := List.mem_map.1 m
      exact (a₂ o (sub.subset ho)).1 (by rw [e, parts r (lt_of_some hr)])
    · obtain ⟨o, ho, e⟩ := List.mem_map.1 m
      exact gr.2 o ho e.symm

/-- The fibers `gs`, one behind the other from `first` on, are those of some children now. -/
def MadeRow (fs fs' : Array FiberNode) (r : Nat) (lanes : Lanes) : (first : Option Nat) → List Nat → List Fate → Prop
  | first, [], [] => first = none
  | first, g :: gs, fate :: fates => first = some g ∧ partOf fs' g = fate.part fs g ∧ ∃ next, fate.At fs fs' r lanes g next ∧ MadeRow fs fs' r lanes next gs fates
  | _, _, _ => False

/-- Some children have come: the fibers `gs` stand behind `prev` in the fiber `r`, and `gone` have been taken away from that one. -/
structure Makes (fs fs' : Array FiberNode) (r : Nat) (lanes : Lanes) (prev : Option Nat) (fates : List Fate) (gone : List Nat) (first : Option Nat) (gs : List Nat) : Prop where
  row : MadeRow fs fs' r lanes first gs fates
  before : ∀ p pw, prev = some p → fs[p]? = some pw → fs'[p]? = some { pw with sibling := first }
  up : ∀ rw, fs[r]? = some rw → fs'[r]? = some (rw.lose gone)
  others : ∀ n, n < fs.size → n ≠ r → prev ≠ some n → (∀ fate ∈ fates, ∀ c v, fate.old = some (c, v) → partOf fs n ≠ partOf fs c) → fs'[n]? = fs[n]?
  size : fs.size ≤ fs'.size ∧ ∀ n, fs.size ≤ n → n < fs'.size → n ∈ gs
  nodup : gs.Nodup
  paired : Paired fs'
  parts : ∀ n, n < fs.size → partOf fs' n = partOf fs n

/-- Nothing comes any more, and some fibers go. -/
theorem Makes.nil {fs : Array FiberNode} {r : Nat} {lanes : Lanes} {prev : Option Nat} {olds : List Old} (b : Before fs r prev olds) {fs' : Array FiberNode} {gone : List Nat}
    (size : fs'.size = fs.size) (up : ∀ rw, fs[r]? = some rw → fs'[r]? = some (rw.lose gone)) (others : ∀ n, n ≠ r → fs'[n]? = fs[n]?) : Makes fs fs' r lanes prev [] gone none [] := by
  have same := parts_same (fs := fs) (fs' := fs') fun n => by
    by_cases e : n = r
    · subst e
      obtain ⟨rw, hr⟩ := b.up
      rw [alternateOf_some hr, alternateOf_some (up rw hr), lose_alternate gone rw]
    · unfold alternateOf; rw [others n e]
  refine ⟨rfl, fun p pw e hp => ?_, up, fun n _ nr _ _ => others n nr, ⟨Nat.le_of_eq size.symm, fun n h h' => by omega⟩, .nil, same.2 b.paired, fun n _ => same.1 n⟩
  obtain ⟨pw', hp', e'⟩ := b.before p e
  rw [hp] at hp'; cases hp'
  rw [others p fun h => b.apart.1 p e (by rw [h]), hp, ← e']

theorem MadeRow.mem {fs fs' : Array FiberNode} {r : Nat} {lanes : Lanes} : ∀ {first : Option Nat} {gs : List Nat} {fates : List Fate}, MadeRow fs fs' r lanes first gs fates → ∀ g ∈ gs,
    ∃ fate ∈ fates, ∃ next, fate.At fs fs' r lanes g next ∧ partOf fs' g = fate.part fs g
  | _, g :: gs, fate :: fates, ⟨_, p, next, at_, row⟩, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨fate, List.mem_cons_self, next, at_, p⟩
    · obtain ⟨fate', h, r⟩ := row.mem x hx
      exact ⟨fate', List.mem_cons_of_mem _ h, r⟩

/-- One child comes, and then the others. -/
theorem Makes.cons {fs fs₂ fs' : Array FiberNode} {r : Nat} {lanes : Lanes} {prev : Option Nat} {fate : Fate} {fates : List Fate} {gone gone' : List Nat} {g : Nat} {first : Option Nat} {gs : List Nat}
    {olds rest : List Old} (b : Before fs r prev olds) (st : Step fs fs₂ r lanes prev fate gone g) (mem : ∀ o, fate.old = some o → o ∈ olds) (sub : rest.Sublist olds)
    (ne : ∀ o ∈ rest, fate.old ≠ some o) (uses : ∀ f ∈ fates, ∀ o, f.old = some o → o ∈ rest) (mk : Makes fs₂ fs' r lanes (some g) fates gone' first gs) :
    Makes fs fs' r lanes prev (fate :: fates) (gone ++ gone') (some g) (g :: gs) := by
  have b₂ := b.next st mem sub ne
  obtain ⟨paired₂, parts₂, part₂⟩ := st.parts b
  obtain ⟨a₁, a₂, a₃⟩ := b.apart
  obtain ⟨rw, hr⟩ := b.up
  have ltr := lt_of_some hr
  have lt : ∀ o ∈ olds, o.1 < fs.size := fun o ho => lt_of_some (b.old o ho)
  -- a fiber of another part than those that stay behind it
  have keep : ∀ n, n < fs₂.size → n ≠ r → n ≠ g → (∀ o ∈ rest, partOf fs₂ n ≠ partOf fs₂ o.1) → fs'[n]? = fs₂[n]? := fun n hn nr ng out =>
    mk.others n hn nr (fun e => ng (Option.some.inj e).symm) fun f hf c v ho => out (c, v) (uses f hf _ ho)
  have parts : ∀ n, n < fs.size → partOf fs' n = partOf fs n := fun n h => (mk.parts n (Nat.lt_of_lt_of_le h st.size.1)).trans (parts₂ n h)
  have far : ∀ o ∈ rest, ∀ c v, fate.old = some (c, v) → partOf fs o.1 ≠ partOf fs c := fun o ho c v hc e =>
    ne o ho (by rw [hc, of_nodup_map (f := fun o : Old => partOf fs o.1) a₃ o (sub.subset ho) (c, v) (mem _ hc) e])
  obtain ⟨own, hg⟩ := st.here.at_
  have hg' : fs'[g]? = some (fate.made r lanes own first) := by
    rw [mk.before g _ rfl hg]
    unfold Fate.made; split <;> rfl
  -- the row behind the first one, seen from the beginning
  have row : ∀ {first : Option Nat} {gs : List Nat} {fates : List Fate}, (∀ f ∈ fates, ∀ o, f.old = some o → o ∈ rest) → MadeRow fs₂ fs' r lanes first gs fates →
    MadeRow fs fs' r lanes first gs fates := by
    intro first gs fates
    induction gs generalizing first fates with
    | nil => intro _ h; cases fates <;> exact h
    | cons x gs ih =>
      intro u h
      cases fates with
      | nil => exact h
      | cons f fates =>
        obtain ⟨e, p, next, at_, row⟩ := h
        have u' : ∀ o, f.old = some o → o ∈ rest := u f List.mem_cons_self
        refine ⟨e, ?_, next, ?_, ih (fun f hf => u f (List.mem_cons_of_mem _ hf)) row⟩
        · rw [p]; unfold Fate.part
          cases ho : f.old with
          | none => rfl
          | some o => exact parts₂ _ (lt o (sub.subset (u' o ho)))
        · unfold Fate.At at at_ ⊢
          cases ho : f.old with
          | none => simp only [ho] at at_ ⊢; exact ⟨Nat.le_trans st.size.1 at_.1, at_.2⟩
          | some o =>
            obtain ⟨c, v⟩ := o
            have hc := u' _ ho
            simp only [ho] at at_ ⊢
            obtain ⟨hv, hc', own', hx, hx'⟩ := at_
            refine ⟨b.old _ (sub.subset hc), hc', own', ?_, hx'⟩
            rcases hx with ⟨a, hx⟩ | ⟨a, le, e⟩
            · refine .inl ⟨a, ?_⟩
              have hv₀ := b.old _ (sub.subset hc)
              have px : partOf fs x = partOf fs c := b.paired.other ((alternateOf_some hv₀).trans a)
              have ltx := alternateOf_lt (b.paired c x ((alternateOf_some hv₀).trans a)).2
              rw [← hx]
              exact (st.keeps b.paired ltx (fun e => (a₂ _ (sub.subset hc)).1 (by rw [← px, e])) (fun e => (a₂ _ (sub.subset hc)).2 x e px.symm) fun c' v' h => by rw [px]; exact far _ hc c' v' h).symm
            · exact .inr ⟨a, Nat.le_trans st.size.1 le, e⟩
  refine ⟨⟨rfl, ?_, first, ?_, row uses mk.row⟩, fun p pw e hp => ?_, fun rw h => ?_, fun n hn nr np out => ?_, ⟨Nat.le_trans st.size.1 mk.size.1, fun n h h' => ?_⟩, ?_, mk.paired, parts⟩
  · rw [mk.parts g st.size.2.1, part₂]; rfl
  · have here := st.here
    unfold Fate.At at here ⊢
    cases ho : fate.old with
    | none => simp only [ho] at here ⊢; exact ⟨here.1, by rw [hg']; simp only [Fate.made, ho]⟩
    | some o =>
      obtain ⟨c, v⟩ := o
      simp only [ho] at here ⊢
      obtain ⟨hv, hc, own', hx, hx'⟩ := here
      have hco := mem _ ho
      refine ⟨hv, ?_, own', hx, ?_⟩
      · rw [← hc]
        have ltc := lt _ hco
        refine keep c (Nat.lt_of_lt_of_le ltc st.size.1) (fun e => (a₂ _ hco).1 (by rw [e])) (fun e => ?_) fun o ho' => ?_
        · rcases hx with ⟨a, -⟩ | ⟨-, le, -⟩
          · exact (b.paired c g ((alternateOf_some hv).trans a)).1 e.symm
          · omega
        · rw [parts₂ _ ltc, parts₂ _ (lt _ (sub.subset ho'))]; exact (far o ho' c v ho).symm
      · rw [mk.before g _ rfl hx']
        simp only [Fate.made, ho]
  · obtain ⟨pw', hp', -⟩ := b.before p e
    rw [hp] at hp'; cases hp'
    rw [← st.before p pw e hp]
    have ltp := lt_of_some hp
    refine keep p (Nat.lt_of_lt_of_le ltp st.size.1) (fun e' => a₁ p e (by rw [e'])) (fun e' => ?_) fun o ho => ?_
    · rcases st.lt_or b.paired with le | ⟨c, v, ho, e''⟩
      · omega
      · exact (a₂ _ (mem _ ho)).2 p e (by rw [e', e''])
    · rw [parts₂ _ ltp, parts₂ _ (lt _ (sub.subset ho))]; exact ((a₂ o (sub.subset ho)).2 p e).symm
  · rw [lose_append]; exact mk.up _ (st.up rw h)
  · have := st.keeps b.paired hn nr np fun c v ho => out fate List.mem_cons_self c v ho
    rw [← this]
    refine mk.others n (Nat.lt_of_lt_of_le hn st.size.1) nr (fun e => ?_) fun f hf c v ho => ?_
    · rcases st.lt_or b.paired with le | ⟨c, v, ho, e'⟩
      · cases e; omega
      · exact out fate List.mem_cons_self c v ho (by rw [← Option.some.inj e, e'])
    · rw [parts₂ n hn, parts₂ c (lt _ (sub.subset (uses f hf _ ho)))]; exact out f (List.mem_cons_of_mem _ hf) c v ho
  · by_cases h₂ : n < fs₂.size
    · rw [st.size.2.2 n h h₂]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mk.size.2 n (Nat.le_of_not_lt h₂) h')
  · refine List.nodup_cons.2 ⟨fun m => ?_, mk.nodup⟩
    obtain ⟨f, hf, next, at_, p⟩ := mk.row.mem g m
    unfold Fate.At at at_
    have p' := (mk.parts g st.size.2.1).symm.trans p
    unfold Fate.part at p'
    cases ho : f.old with
    | none => simp only [ho] at at_; have := st.size.2.1; omega
    | some o =>
      rw [ho] at p'
      exact b₂.apart.2.1 o (uses f hf o ho) |>.2 g rfl p'.symm

section
variable {W : Type}

theorem newFiber_gives (r : Nat) (form : Form) (s : Store W) : ∃ fs', Gives (newFiber r form) s s.fibers.size (s.put fs') ∧ fs'.size = s.fibers.size + 1 ∧
    fs'[s.fibers.size]? = some (Fate.made ⟨form, 0, none, 0⟩ r s.entangledRenderLanes default none) ∧ ∀ n, n < s.fibers.size → fs'[n]? = s.fibers[n]? := by
  unfold Gives newFiber
  simp only [run_bind, run_createFiber, write_puts, put_fibers, put_put, run_pure]
  refine ⟨_, rfl, by simp, ?_, fun n h => ?_⟩
  · simp only [Array.getElem?_modify, Array.getElem?_push]; grind [Fate.made]
  · simp only [Array.getElem?_modify, Array.getElem?_push]; grind

theorem reuseFiber_gives (r : Nat) {c : Nat} (form : Form) {v : FiberNode} {s : Store W} (hv : s.fibers[c]? = some v) (p : Paired s.fibers) :
    ∃ g fs', Gives (reuseFiber r c form) s g (s.put fs') ∧ s.fibers.size ≤ fs'.size ∧ g < fs'.size ∧ (∀ n, s.fibers.size ≤ n → n < fs'.size → n = g) ∧
      Fate.At ⟨form, 0, some (c, v), 0⟩ s.fibers fs' r s.entangledRenderLanes g none ∧ ∀ n, n ≠ g → n ≠ c → n < s.fibers.size → fs'[n]? = s.fibers[n]? := by
  have hc := lt_of_some hv
  unfold Gives reuseFiber useFiber createWorkInProgress
  cases ha : v.alternate with
  | none =>
    simp only [run_bind, run_read hv, ha, run_createFiber, write_puts, put_fibers, put_put, run_pure]
    refine ⟨s.fibers.size, _, rfl, by simp, by simp, fun n h h' => by simp at h'; omega, ?_, fun n h h' lt => ?_⟩
    · refine ⟨hv, ?_, v, .inr ⟨ha, Nat.le_refl _, rfl⟩, ?_⟩
      · simp only [Array.getElem?_modify, Array.getElem?_push]; grind
      · have ne : ¬ c = s.fibers.size := by omega
        simp only [Array.getElem?_modify, Array.getElem?_push, ne, Fate.made, wip, Nat.or_zero, ite_true, ite_false, Option.map_some]
    · simp only [Array.getElem?_modify, Array.getElem?_push]; grind
  | some a =>
    obtain ⟨ne, back⟩ := p c a ((alternateOf_some hv).trans ha)
    have lta := alternateOf_lt back
    obtain ⟨u, hu⟩ : ∃ u, s.fibers[a]? = some u := ⟨_, Array.getElem?_eq_getElem lta⟩
    rw [alternateOf_some hu] at back
    simp only [run_bind, run_read hv, ha, write_puts, put_fibers, put_put, run_pure]
    refine ⟨a, _, rfl, by simp, by simpa using lta, fun n h h' => by simp at h'; omega, ?_, fun n h h' lt => ?_⟩
    · refine ⟨hv, ?_, u, .inl ⟨ha, hu⟩, ?_⟩
      · simp only [Array.getElem?_modify, ite_eq_right ne, hv]; rw [← ha]
      · simp only [Array.getElem?_modify, Fate.made, wip, Nat.or_zero]; grind
    · simp only [Array.getElem?_modify]; grind

/-- What `updateSame` finds: the fiber of before that has the form of the child, if there is one. -/
def Finds (fs : Array FiberNode) (form : Form) (current : Option Nat) (old : Option Old) : Prop := match old with
  | some (c, v) => current = some c ∧ fs[c]? = some v ∧ v.isFor form = true
  | none => ∀ c, current = some c → ∃ v, fs[c]? = some v ∧ v.isFor form = false

theorem updateSame_gives (r : Nat) {form : Form} {current : Option Nat} {old : Option Old} {s : Store W} (finds : Finds s.fibers form current old) (p : Paired s.fibers) :
    ∃ g fs', Gives (updateSame r current form) s g (s.put fs') ∧ s.fibers.size ≤ fs'.size ∧ g < fs'.size ∧ (∀ n, s.fibers.size ≤ n → n < fs'.size → n = g) ∧
      Fate.At ⟨form, 0, old, 0⟩ s.fibers fs' r s.entangledRenderLanes g none ∧ ∀ n, n ≠ g → (∀ c v, old = some (c, v) → n ≠ c) → n < s.fibers.size → fs'[n]? = s.fibers[n]? := by
  unfold Finds at finds
  cases old with
  | some o =>
    obtain ⟨c, v⟩ := o
    obtain ⟨rfl, hv, is⟩ := finds
    obtain ⟨g, fs', run, a, b, c', d, e⟩ := reuseFiber_gives r form hv p
    refine ⟨g, fs', ?_, a, b, c', d, fun n h h' => e n h (h' c v rfl)⟩
    unfold Gives updateSame
    simp only [run_bind, run_read hv, is, ite_true]
    exact run
  | none =>
    obtain ⟨fs', run, a, b, c⟩ := newFiber_gives r form s
    refine ⟨_, fs', ?_, by omega, by omega, fun n h h' => by omega, ⟨Nat.le_refl _, b⟩, fun n _ _ => c n⟩
    unfold Gives updateSame
    cases current with
    | none => exact run
    | some c' =>
      obtain ⟨v, hv, no⟩ := finds c' rfl
      simp only [run_bind, run_read hv, no, Bool.false_eq_true, ite_false]
      exact run

theorem placeChild_gives (tracks : Bool) {g : Nat} (last index : Nat) {w : FiberNode} {s : Store W} (hw : s.fibers[g]? = some w) {old : Option Old} (ha : w.alternate = old.map (·.1))
    (ho : ∀ c v, old = some (c, v) → c ≠ g ∧ ∃ v', s.fibers[c]? = some v' ∧ v'.index = v.index) : ∃ fs', Gives (placeChild tracks g last index) s (placed tracks old last).2 (s.put fs') ∧
      fs'.size = s.fibers.size ∧ fs'[g]? = some { w with index, flags := w.flags ||| (placed tracks old last).1 } ∧ ∀ n, n ≠ g → fs'[n]? = s.fibers[n]? := by
  have h₁ : (s.fibers.modify g ({ · with index }))[g]? = some { w with index } := by rw [Array.getElem?_modify, ite_eq_left rfl, hw]; rfl
  have r₁ : (read g : React W FiberNode).run.run (s.put (s.fibers.modify g ({ · with index }))) = some (.ok { w with index }, s.put (s.fibers.modify g ({ · with index }))) := run_read h₁
  have twice (fl : Nat) : ((s.fibers.modify g ({ · with index })).modify g fun f => { f with flags := f.flags ||| fl })[g]? = some { w with index, flags := w.flags ||| fl } := by
    rw [Array.getElem?_modify, ite_eq_left rfl, h₁]; rfl
  have far (fl : Nat) (n : Nat) (h : n ≠ g) : ((s.fibers.modify g ({ · with index })).modify g fun f => { f with flags := f.flags ||| fl })[n]? = s.fibers[n]? := by
    simp only [Array.getElem?_modify, ite_eq_right (Ne.symm h)]
  cases tracks with
  | false => exact ⟨_, rfl, by simp, twice _, far _⟩
  | true =>
    cases old with
    | none =>
      refine ⟨_, ?_, ?_, twice _, far _⟩
      · unfold Gives placeChild placed
        simp only [run_bind, write_puts, Bool.not_true, Bool.false_eq_true, ite_false, r₁, ha, Option.map_none]; rfl
      · simp
    | some o =>
      obtain ⟨c, v⟩ := o
      obtain ⟨ne, v', hv', e⟩ := ho c v rfl
      have r₂ : (read c : React W FiberNode).run.run (s.put (s.fibers.modify g ({ · with index }))) = some (.ok v', s.put (s.fibers.modify g ({ · with index }))) :=
        run_read (by rw [put_fibers, Array.getElem?_modify, ite_eq_right (Ne.symm ne), hv'])
      have run : (placeChild true g last index).run.run s = (if v.index < last then (do write g fun (f : FiberNode) => { f with flags := f.flags ||| 2 }; return last) else return v.index :
        React W Nat).run.run
          (s.put (s.fibers.modify g ({ · with index }))) := by
        unfold placeChild
        simp only [run_bind, write_puts, Bool.not_true, Bool.false_eq_true, ite_false, r₁, ha, Option.map_some, r₂, e]
      unfold Gives
      rw [run]
      by_cases lt : v.index < last
      · simp only [placed, ite_eq_left lt]
        exact ⟨_, rfl, by simp [put_fibers], twice _, far _⟩
      · simp only [placed, ite_eq_right lt]
        refine ⟨_, rfl, by simp, ?_, fun n h => ?_⟩
        · rw [h₁, Nat.or_zero]
        · simp only [Array.getElem?_modify, ite_eq_right (Ne.symm h)]

theorem chain_gives (prev first : Option Nat) (g : Nat) (s : Store W) : ∃ fs', Gives (chain prev first g) s (if prev.isNone then some g else first) (s.put fs') ∧ fs'.size = s.fibers.size ∧
    (∀ p pw, prev = some p → s.fibers[p]? = some pw → fs'[p]? = some { pw with sibling := some g }) ∧ ∀ n, prev ≠ some n → fs'[n]? = s.fibers[n]? := by
  cases prev with
  | none => exact ⟨s.fibers, rfl, rfl, fun _ _ e => (nomatch e), fun _ _ => rfl⟩
  | some p =>
    refine ⟨_, rfl, by simp, fun q pw e hp => ?_, fun n h => ?_⟩
    · cases e; rw [Array.getElem?_modify, ite_eq_left rfl, hp]; rfl
    · rw [Array.getElem?_modify, ite_eq_right fun e => h (by rw [e])]

end

section
variable {W : Type}

/-- The fiber `r` has lost a child, or not. -/
def lost (r : Nat) (del : Option Nat) (fs : Array FiberNode) : Array FiberNode := match del with
  | some o => fs.modify r (·.loses o)
  | none => fs

theorem lost_at (r : Nat) (del : Option Nat) (fs : Array FiberNode) : (lost r del fs).size = fs.size ∧ (∀ rw, fs[r]? = some rw → (lost r del fs)[r]? = some (rw.lose del.toList)) ∧ ∀ n, n ≠ r →
    (lost r del fs)[n]? = fs[n]? := by
  unfold lost
  cases del with
  | none => exact ⟨rfl, fun _ h => h, fun _ _ => rfl⟩
  | some o => exact ⟨by simp, fun rw h => by simp only [Array.getElem?_modify, ite_true, h]; rfl, fun n h => by simp only [Array.getElem?_modify, ite_eq_right (Ne.symm h)]⟩

theorem deleteChild_gives (r o : Nat) (s : Store W) : Gives (deleteChild true r o) s () (s.put (lost r (some o) s.fibers)) := rfl

/-- **One child comes:** it gets its fiber, maybe another one goes, it's put at its place, and it stands behind the one before it. -/
theorem step_gives {s : Store W} {r : Nat} {prev : Option Nat} {olds : List Old} (b : Before s.fibers r prev olds) {form : Form} {current : Option Nat} {old : Option Old}
    (finds : Finds s.fibers form current old) (mem : ∀ o, old = some o → o ∈ olds) (tracks : Bool) (index last : Nat) (first : Option Nat) :
    ∃ g fs₁ own, Gives (updateSame r current form) s g (s.put fs₁) ∧ fs₁[g]? = some (Fate.made ⟨form, 0, old, 0⟩ r s.entangledRenderLanes own none) ∧
      (∀ c v, old = some (c, v) → fs₁[c]? = some { v with alternate := some g }) ∧ ∀ del : Option Nat, ∃ fs₂ fs₃,
        Gives (placeChild tracks g last index) (s.put (lost r del fs₁)) (placed tracks old last).2 (s.put fs₂) ∧ Gives (chain prev first g) (s.put fs₂) (if prev.isNone then some g else first)
          (s.put fs₃) ∧
        Step s.fibers fs₃ r s.entangledRenderLanes prev ⟨form, index, old, (placed tracks old last).1⟩ del.toList g := by
  obtain ⟨g, fs₁, run, size, ltg, new, at_, same⟩ := updateSame_gives r finds b.paired
  obtain ⟨own, hg, hown⟩ : ∃ own, fs₁[g]? = some (Fate.made ⟨form, 0, old, 0⟩ r s.entangledRenderLanes own none) ∧
      ∀ c v, old = some (c, v) → v.alternate = some g ∧ s.fibers[g]? = some own ∨ v.alternate = none ∧ s.fibers.size ≤ g ∧ own = v := by
    unfold Fate.At at at_
    cases ho : old with
    | none => simp only [ho] at at_; exact ⟨_, at_.2, fun _ _ e => nomatch e⟩
    | some o => simp only [ho] at at_; obtain ⟨-, -, own, hx, hg⟩ := at_; exact ⟨own, hg, fun c v e => by cases e; exact hx⟩
  obtain ⟨a₁, a₂, -⟩ := b.apart
  obtain ⟨rw, hr⟩ := b.up
  have ltr := lt_of_some hr
  have hold : ∀ c v, old = some (c, v) → s.fibers[c]? = some v ∧ fs₁[c]? = some { v with alternate := some g } ∧ c ≠ g ∧ c ≠ r ∧ prev ≠ some c := fun c v ho => by
    unfold Fate.At at at_
    simp only [ho] at at_
    obtain ⟨hv, hc, -⟩ := at_
    have := mem _ ho
    refine ⟨hv, hc, ?_, fun e => (a₂ _ this).1 (by rw [e]), fun e => (a₂ _ this).2 c e rfl⟩
    rcases hown c v ho with ⟨a, -⟩ | ⟨-, le, -⟩
    · exact (b.paired c g ((alternateOf_some hv).trans a)).1.symm
    · have := lt_of_some hv; omega
  have lt_or : ∀ n, n < s.fibers.size → (∀ c v, old = some (c, v) → partOf s.fibers n ≠ partOf s.fibers c) → n ≠ g := fun n lt out e => by
    subst e
    unfold Fate.At at at_
    cases ho : old with
    | none => simp only [ho] at at_; omega
    | some o =>
      obtain ⟨c, v⟩ := o
      simp only [ho] at at_
      obtain ⟨hv, -⟩ := at_
      rcases hown c v ho with ⟨a, -⟩ | ⟨-, le, -⟩
      · exact out c v ho (b.paired.other ((alternateOf_some hv).trans a))
      · omega
  have gr : r ≠ g := lt_or r ltr fun c v ho => ((a₂ _ (mem _ ho)).1).symm
  have gp : ∀ p, prev = some p → p ≠ g := fun p e => lt_or p ((b.before p e).elim fun _ h => lt_of_some h.1) fun c v ho => ((a₂ _ (mem _ ho)).2 p e).symm
  refine ⟨g, fs₁, own, run, hg, fun c v ho => (hold c v ho).2.1, fun del => ?_⟩
  obtain ⟨size', up', same'⟩ := lost_at r del fs₁
  have hg' : (lost r del fs₁)[g]? = some (Fate.made ⟨form, 0, old, 0⟩ r s.entangledRenderLanes own none) := by rw [same' g gr.symm, hg]
  obtain ⟨fs₂, run₂, size₂, at₂, same₂⟩ := placeChild_gives tracks last index (s := s.put (lost r del fs₁)) hg' (old := old) (made_links ..).2.2.2 fun c v ho => by
    obtain ⟨-, h, ne, nr, -⟩ := hold c v ho
    exact ⟨ne, _, (same' c nr).trans h, rfl⟩
  obtain ⟨fs₃, run₃, size₃, at₃, same₃⟩ := chain_gives prev first g (s.put fs₂)
  rw [put_fibers] at size₂ same₂ size₃ same₃ at₃
  have gp' : prev ≠ some g := fun e => gp g e rfl
  have rp : prev ≠ some r := fun e => a₁ r e rfl
  have at_g : fs₃[g]? = some (Fate.made ⟨form, index, old, (placed tracks old last).1⟩ r s.entangledRenderLanes own none) := by
    rw [same₃ g gp', at₂]
    unfold Fate.made
    cases old <;> simp
  refine ⟨fs₂, fs₃, run₂, run₃, ?_, fun p pw e hp => ?_, fun rw' h => ?_, fun n lt ng nr np nc => ?_, ?_, ?_, fun n h h' => ?_⟩
  · unfold Fate.At at at_ ⊢
    cases ho : old with
    | none => simp only [ho] at at_ at_g ⊢; exact ⟨at_.1, at_g⟩
    | some o =>
      obtain ⟨c, v⟩ := o
      obtain ⟨hv, hc, ne, nr, np⟩ := hold c v ho
      have hx := hown c v ho
      simp only [ho] at at_g ⊢
      exact ⟨hv, by rw [same₃ c np, same₂ c ne, same' c nr, hc], own, hx, at_g⟩
  · have lt := lt_of_some hp
    refine at₃ p pw e ?_
    rw [same₂ p (gp p e), same' p (fun h => a₁ p e (by rw [h])), same p (gp p e) (fun c v ho h => (hold c v ho).2.2.2.2 (by rw [e, h])) lt, hp]
  · rw [same₃ r rp, same₂ r gr]
    exact up' rw' (by rw [same r gr (fun c v ho h => (hold c v ho).2.2.2.1 h.symm) ltr, h])
  · rw [same₃ n np, same₂ n ng, same' n nr, same n ng nc lt]
  · omega
  · omega
  · exact new n h (by omega)

end

theorem mapM_cons {child : Val} {items : List Val} {forms : List (Option Form)} (h : (child :: items).mapM formOf = some forms) :
    ∃ form rest, forms = form :: rest ∧ formOf child = some form ∧ items.mapM formOf = some rest := by
  rw [List.mapM_cons] at h
  cases hf : formOf child with
  | none => rw [hf] at h; cases h
  | some form =>
    rw [hf] at h
    cases hr : items.mapM formOf with
    | none => rw [hr] at h; cases h
    | some rest => rw [hr] at h; cases h; exact ⟨form, rest, rfl, rfl, rfl⟩

section
variable {W : Type}

/-- What a loop of the reconciler gives: these children have come behind `prev`, and the first one of all comes back. -/
def Comes (x : React W (Option Nat)) (s : Store W) (r : Nat) (prev first : Option Nat) (made : List Fate × List Nat) : Prop :=
  ∃ fs' gs first', Gives x s (if prev.isNone then first' else first) (s.put fs') ∧ Makes s.fibers fs' r s.entangledRenderLanes prev made.1 made.2 first' gs

theorem Comes.nil {s : Store W} {r : Nat} {prev first : Option Nat} {olds : List Old} (b : Before s.fibers r prev olds)
    (start : prev = none → first = none) : Comes (return first) s r prev first ([], []) :=
  ⟨s.fibers, [], none, by cases prev <;> simp_all [Gives, put_self], .nil b rfl (fun _ h => h) fun _ _ => rfl⟩

/-- One child, and then the rest of a loop -/
theorem Comes.cons {s : Store W} {r : Nat} {prev : Option Nat} {olds rest : List Old} (b : Before s.fibers r prev olds) {form : Form} {current : Option Nat} {old : Option Old}
    (finds : Finds s.fibers form current old) (mem : ∀ o, old = some o → o ∈ olds) (sub : rest.Sublist olds) (ne : ∀ o ∈ rest, old ≠ some o) (tracks : Bool) (index last : Nat) (first : Option Nat)
      (del : Option Nat)
    {made : List Fate × List Nat} (uses : ∀ f ∈ made.1, ∀ o, f.old = some o → o ∈ rest) {k : Nat → React W (Option Nat)} {go : Nat → Nat → Option Nat → React W (Option Nat)}
    (then_ : ∀ g fs₁ w, fs₁[g]? = some w → w.alternate = old.map (·.1) → (∀ c v, old = some (c, v) → fs₁[c]? = some { v with alternate := some g }) →
      (k g).run.run (s.put fs₁) = (do let last ← placeChild tracks g last index; go g last (← chain prev first g) : React W (Option Nat)).run.run (s.put (lost r del fs₁)))
    (next : ∀ g fs', Before fs' r (some g) rest → Comes (go g (placed tracks old last).2 (if prev.isNone then some g else first)) (s.put fs') r (some g) (if prev.isNone then some g else first) made) :
    Comes (updateSame r current form >>= k) s r prev first (⟨form, index, old, (placed tracks old last).1⟩ :: made.1, del.toList ++ made.2) := by
  obtain ⟨g, fs₁, own, run, hg, hold, all⟩ := step_gives b finds mem tracks index last first
  obtain ⟨fs₂, fs₃, run₂, run₃, step⟩ := all del
  obtain ⟨fs', gs, first', run', mk⟩ := next g fs₃ (b.next step mem sub ne)
  refine ⟨fs', g :: gs, some g, ?_, .cons b step mem sub ne uses mk⟩
  unfold Gives at *
  rw [run_bind, run]
  simp only
  rw [then_ g fs₁ _ hg (made_links ..).2.2.2 hold, run_bind, run₂]
  simp only
  rw [run_bind, run₃]
  simp only
  rw [run']
  cases prev <;> rfl

theorem createRemaining_gives (tracks : Bool) (r : Nat) : ∀ (items : List Val) {forms : List (Option Form)}, items.mapM formOf = some forms → ∀ (index last : Nat) (prev first : Option Nat)
    (s : Store W),
    Before s.fibers r prev [] → (prev = none → first = none) → Comes (createRemaining tracks r items index last prev first) s r prev first (byName tracks [] index last forms)
  | [], forms, h, index, last, prev, first, s, b, start => by cases h; exact .nil b start
  | child :: items, forms, h, index, last, prev, first, s, b, start => by
    obtain ⟨form, rest, rfl, hc, hr⟩ := mapM_cons h
    cases form with
    | none =>
      obtain ⟨fs', gs, first', run, mk⟩ := createRemaining_gives tracks r items hr (index + 1) last prev first s b start
      refine ⟨fs', gs, first', ?_, mk⟩
      unfold Gives at *
      rw [createRemaining, createChild, run_bind, run_formOf, hc]
      exact run
    | some form =>
      have := Comes.cons (k := fun new => do
          let last ← placeChild tracks new last index
          createRemaining tracks r items (index + 1) last (some new) (← chain prev first new)) (go := fun new last first => createRemaining tracks r items (index + 1) last (some new) first)
        (made := byName tracks [] (index + 1) (placed tracks none last).2 rest) b (form := form) (current := none) (old := none) (fun _ e => nomatch e) (fun _ e => nomatch e) (.refl _)
          (fun _ h => nomatch h)
        tracks index last first none (byName_uses tracks rest [] _ _)
          (fun _ _ _ _ _ _ => rfl) fun g fs' b' => createRemaining_gives tracks r items hr (index + 1) _ (some g) _ (s.put fs') b' fun e => nomatch e
      obtain ⟨fs', gs, first', run, mk⟩ := this
      refine ⟨fs', gs, first', ?_, mk⟩
      unfold Gives at *
      rw [← run, createRemaining, createChild, run_bind, run_formOf, hc]
      simp only
      rw [run_bind, run_bind, updateSame]
      cases (newFiber r form).run.run s with
      | none => rfl
      | some p => obtain ⟨a | a, s'⟩ := p <;> simp only [run_pure]

end

section
variable {W : Type}

/-- Some fibers go. -/
def Loses (fs fs' : Array FiberNode) (r : Nat) (gone : List Nat) : Prop := fs'.size = fs.size ∧ (∀ rw, fs[r]? = some rw → fs'[r]? = some (rw.lose gone)) ∧ ∀ n, n ≠ r → fs'[n]? = fs[n]?

theorem Loses.nil (fs : Array FiberNode) (r : Nat) : Loses fs fs r [] := ⟨rfl, fun _ h => h, fun _ _ => rfl⟩

theorem Loses.cons {fs fs' : Array FiberNode} {r o : Nat} {gone : List Nat} (h : Loses (lost r (some o) fs) fs' r gone) : Loses fs fs' r (o :: gone) := by
  obtain ⟨a, b, c⟩ := lost_at r (some o) fs
  exact ⟨h.1.trans a, fun rw hr => h.2.1 _ (b rw hr), fun n ne => (h.2.2 n ne).trans (c n ne)⟩

theorem deleteRemaining_gives (r : Nat) : ∀ (olds : List Old) (room : Nat) (first : Option Nat) (s : Store W), Line first olds →
    (∀ o ∈ olds, s.fibers[o.1]? = some o.2 ∧ o.1 ≠ r) → olds.length ≤ room →
    ∃ fs', Gives (deleteRemainingChildren true r room first) s () (s.put fs') ∧ Loses s.fibers fs' r (olds.map (·.1))
  | [], room, first, s, line, _, _ => by
    cases line
    exact ⟨s.fibers, by cases room <;> rfl, .nil _ _⟩
  | (c, v) :: olds, 0, _, _, _, _, h => by simp at h
  | (c, v) :: olds, room + 1, first, s, ⟨e, line⟩, here, h => by
    subst e
    obtain ⟨hv, ne⟩ := here (c, v) List.mem_cons_self
    obtain ⟨-, -, same⟩ := lost_at r (some c) s.fibers
    obtain ⟨fs', run, l⟩ := deleteRemaining_gives r olds room v.sibling (s.put (lost r (some c) s.fibers)) line (fun o ho => by
      obtain ⟨a, b⟩ := here o (List.mem_cons_of_mem _ ho)
      exact ⟨(same _ b).trans a, b⟩) (by simpa using h)
    refine ⟨fs', ?_, l.cons⟩
    have hv' : (s.put (lost r (some c) s.fibers)).fibers[c]? = some v := (same _ ne).trans hv
    unfold Gives at *
    rw [deleteRemainingChildren]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [run_bind, deleteChild_gives]
    simp only
    rw [run_bind, run_read hv']
    exact run

/-- The map, as the functions have it: with the numbers of the fibers only -/
def numbers (map : OldMap) : List ((Nat ⊕ Units) × Nat) := map.map fun e => (e.1, e.2.1)

theorem remaining_gives : ∀ (olds : List Old) (room : Nat) (first : Option Nat) (map : OldMap) (s : Store W), Line first olds → (∀ o ∈ olds, s.fibers[o.1]? = some o.2) →
    olds.length ≤ room → Gives (remaining room first (numbers map)) s (numbers (named olds map)) s
  | [], room, first, map, s, line, _, _ => by cases line; cases room <;> rfl
  | (c, v) :: olds, 0, _, _, _, _, _, h => by simp at h
  | (c, v) :: olds, room + 1, first, map, s, ⟨e, line⟩, here, h => by
    subst e
    have hv := here (c, v) List.mem_cons_self
    have := remaining_gives olds room v.sibling (if map.any (·.1 == nameFor v.index v.key) then map.map fun e => if e.1 == nameFor v.index v.key then (nameFor v.index v.key,
      (c, v)) else e else map ++ [(nameFor v.index v.key, (c, v))]) s
      line (fun o ho => here o (List.mem_cons_of_mem _ ho)) (by simpa using h)
    have step : (remaining (W := W) (room + 1) (some c) (numbers map)).run.run s = (remaining room v.sibling (if (numbers map).any (·.1 == nameFor v.index v.key) then
        (numbers map).map fun e => if e.1 == nameFor v.index v.key then (nameFor v.index v.key, c) else e else numbers map ++ [(nameFor v.index v.key, c)])).run.run s := by
      rw [remaining, run_bind, run_read hv]; rfl
    unfold Gives at *
    rw [step, named, ← this]
    congr 3
    have any : (numbers map).any (fun x => x.1 == nameFor v.index v.key) = map.any fun x => x.1 == nameFor v.index v.key := by unfold numbers; rw [List.any_map]; rfl
    rw [any]
    split
    · unfold numbers
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp]
      split <;> rfl
    · unfold numbers; rw [List.map_append]; rfl

theorem deleteAll_gives (r : Nat) : ∀ (map : List ((Nat ⊕ Units) × Nat)) (s : Store W), ∃ fs', Gives (do for (_, f) in map do deleteChild true r f : React W Unit) s ()
    (s.put fs') ∧ Loses s.fibers fs' r (map.map (·.2))
  | [], s => ⟨s.fibers, rfl, .nil _ _⟩
  | (name, o) :: map, s => by
    obtain ⟨fs', run, l⟩ := deleteAll_gives r map (s.put (lost r (some o) s.fibers))
    refine ⟨fs', ?_, l.cons⟩
    unfold Gives at *
    simp only [List.forIn_cons, bind_assoc, pure_bind]
    rw [run_bind, deleteChild_gives]
    exact run

theorem lookup_numbers (map : OldMap) (name : Nat ⊕ Units) : (numbers map).lookup name = (map.lookup name).map (·.1) := by
  unfold numbers
  induction map with
  | nil => rfl
  | cons e map ih =>
    obtain ⟨n, c, v⟩ := e
    simp only [List.map_cons, List.lookup_cons]
    cases name == n with
    | true => rfl
    | false => exact ih

end

section
variable {W : Type}

theorem nameFor_same {index i : Nat} {key k : Option Units} (h : nameFor i k = nameFor index key) : nameFor index k = nameFor index key := by cases k <;> cases key <;> simp_all [nameFor]

theorem updateRemaining_gives (r : Nat) : ∀ (items : List Val) {forms : List (Option Form)}, items.mapM formOf = some forms → ∀ (map : OldMap) (index last : Nat) (prev first : Option Nat)
    (s : Store W), Before s.fibers r prev (map.map (·.2)) → (∀ e ∈ map, e.1 = nameFor e.2.2.index e.2.2.key) → (prev = none → first = none) →
    Comes (updateRemaining true r items (numbers map) index last prev first) s r prev first (byName true map index last forms)
  | [], forms, h, map, index, last, prev, first, s, b, names, start => by
    cases h
    obtain ⟨fs', run, size, up, others⟩ := deleteAll_gives r (numbers map) s
    have e : (numbers map).map (·.2) = map.map (·.2.1) := by unfold numbers; rw [List.map_map]; rfl
    refine ⟨fs', [], none, ?_, .nil b size (by rw [e] at up; exact up) others⟩
    unfold Gives at *
    rw [updateRemaining]
    simp only [ite_true]
    rw [run_bind]
    simp only [bind_pure_unit] at run
    rw [run]
    cases prev with
    | none => rw [start rfl]; rfl
    | some _ => rfl
  | child :: items, forms, h, map, index, last, prev, first, s, b, names, start => by
    obtain ⟨form, rest, rfl, hc, hr⟩ := mapM_cons h
    cases form with
    | none =>
      obtain ⟨fs', gs, first', run, mk⟩ := updateRemaining_gives r items hr map (index + 1) last prev first s b names start
      refine ⟨fs', gs, first', ?_, mk⟩
      unfold Gives at *
      rw [updateRemaining, updateFromMap, run_bind, run_formOf, hc]
      exact run
    | some form =>
      have hl : ∀ o, map.lookup (nameFor index form.key) = some o → (nameFor index form.key, o) ∈ map := fun o h => by
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
        rw [e]; simp
      have finds : Finds s.fibers form ((map.lookup (nameFor index form.key)).map (·.1)) ((map.lookup (nameFor index form.key)).filter (·.2.isFor form)) := by
        cases h : map.lookup (nameFor index form.key) with
        | none => exact fun _ e => nomatch e
        | some o =>
          have hv := b.old _ (List.mem_map_of_mem (hl o h))
          cases is : o.2.isFor form with
          | true => simp only [Option.filter_some, is, ite_true, Option.map_some]; exact ⟨rfl, hv, is⟩
          | false => simp only [Option.filter_some, is, Bool.false_eq_true, ite_false, Option.map_some]; exact fun c e => by cases e; exact ⟨_, hv, is⟩
      have from_ : ∀ o, (map.lookup (nameFor index form.key)).filter (·.2.isFor form) = some o → (nameFor index form.key, o) ∈ map := fun o h => hl o (Option.filter_eq_some_iff.1 h).1
      generalize ho : (map.lookup (nameFor index form.key)).filter (·.2.isFor form) = old at finds from_
      obtain ⟨left, hleft⟩ : ∃ left, left = if old.isSome then map.filter (·.1 != nameFor index form.key) else map := ⟨_, rfl⟩
      have sub : left.Sublist map := by rw [hleft]; split; · exact List.filter_sublist
                                        · exact .refl _
      have := Comes.cons (k := fun new => do
          let map ← match true, (← read new).alternate with
            | true, some c => do
              let name := match (← read c).key with | some k => .inr k | none => .inl index
              pure ((numbers map).filter (·.1 != name))
            | _, _ => pure (numbers map)
          let last ← placeChild true new last index
          updateRemaining true r items map (index + 1) last (some new) (← chain prev first new))
            (go := fun new last first => updateRemaining true r items (numbers left) (index + 1) last (some new) first)
        b finds (fun o h => List.mem_map_of_mem (from_ o h)) (sub.map (·.2)) (fun o hm e => by
          subst e
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
          rw [hleft] at he
          simp only [Option.isSome_some, ite_true, List.mem_filter, bne_iff_ne] at he
          exact he.2 ((names e he.1).trans (names _ (from_ _ rfl)).symm)) true index last first none (byName_uses true rest left _ _) (fun g fs₁ w hw ha hold => ?_)
        fun g fs' b' => updateRemaining_gives r items hr left (index + 1) _ (some g) _ (s.put fs') b' (fun e he => names e (sub.subset he)) fun e => nomatch e
      · obtain ⟨fs', gs, first', run, mk⟩ := this
        refine ⟨fs', gs, first', ?_, ?_⟩
        · unfold Gives at *
          have slot : (updateFromMap (numbers map) r index child).run.run s =
              (do return some (← updateSame r ((map.lookup (nameFor index form.key)).map (·.1)) form) : React W (Option Nat)).run.run s := by
            rw [updateFromMap, run_formOf, hc, ← lookup_numbers]; rfl
          rw [← run, updateRemaining, run_bind, slot, run_bind, run_bind]
          generalize (updateSame r ((map.lookup (nameFor index form.key)).map (·.1)) form).run.run s = q
          rcases q with _ | ⟨_ | g, s'⟩ <;> rfl
        · rw [byName]
          simp only [ho, ← hleft]
          exact mk
      · simp only
        rw [run_bind, run_read (s := s.put fs₁) hw]
        cases old with
        | none =>
          simp only [ha, Option.map_none, pure_bind]
          rw [hleft]; rfl
        | some o =>
          obtain ⟨c, v⟩ := o
          have hv := hold c v rfl
          simp only [ha, Option.map_some, pure_bind]
          rw [run_bind, run_read (s := s.put fs₁) hv]
          have name : (match v.key with | some k => .inr k | none => .inl index : Nat ⊕ Units) = nameFor index form.key :=
            (show _ = nameFor index v.key by cases v.key <;> rfl).trans (nameFor_same (names _ (from_ _ rfl)).symm)
          simp only
          rw [name, hleft]
          simp only [Option.isSome_some, ite_true]
          have : numbers (map.filter (·.1 != nameFor index form.key)) = (numbers map).filter (·.1 != nameFor index form.key) := by unfold numbers; rw [List.filter_map]; rfl
          rw [this]; rfl

end

theorem Before.length {fs : Array FiberNode} {r : Nat} {prev : Option Nat} {olds : List Old} (b : Before fs r prev olds) : olds.length ≤ fs.size := by
  have nodup : (olds.map (·.1)).Nodup := by
    have := List.pairwise_map.1 b.apart.2.2
    exact List.pairwise_map.2 (this.imp fun ne e => ne (by rw [e]))
  have := nodup.length_le_of_subset (l₂ := List.range fs.size) fun x hx => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (lt_of_some (b.old o ho))
  simpa using this

/-- Some of the fibers of before, in any order -/
theorem Before.sub {fs : Array FiberNode} {r : Nat} {prev : Option Nat} {olds rest : List Old} (b : Before fs r prev olds) (sub : ∀ o ∈ rest, o ∈ olds) (nodup : rest.Nodup) : Before fs r prev rest :=
    by
  obtain ⟨a₁, a₂, a₃⟩ := b.apart
  refine ⟨b.paired, b.up, b.before, fun o ho => b.old o (sub o ho), ?_⟩
  simp only [List.map_cons, List.map_append, List.nodup_cons, List.mem_append, List.mem_map, not_or, not_exists, not_and, List.nodup_append, Option.mem_toList, List.map_map]
  refine ⟨⟨fun p e => a₁ p e, fun o ho => (a₂ o (sub o ho)).1⟩, ?_, ?_, ?_⟩
  · cases prev <;> simp
  · refine List.pairwise_map.2 (nodup.imp_of_mem fun ha hb ne e => ne (of_nodup_map (f := fun o : Old => partOf fs o.1) a₃ _ (sub _ ha) _ (sub _ hb) e))
  · rintro _ ⟨p, e, rfl⟩ _ ⟨o, ho, rfl⟩
    exact ((a₂ o (sub o ho)).2 p e).symm

theorem Before.named {fs : Array FiberNode} {r : Nat} {prev : Option Nat} {olds : List Old} (b : Before fs r prev olds) : Before fs r prev ((named olds []).map (·.2)) := by
  obtain ⟨nodup, names, mem⟩ := named_right olds [] .nil fun _ h => nomatch h
  refine b.sub (fun o ho => ?_) ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    exact (mem e he).resolve_right fun h => nomatch h
  · have := List.pairwise_map.1 nodup
    exact List.pairwise_map.2 (this.imp_of_mem fun ha hb ne e => ne (by rw [names _ ha, names _ hb, e]))

/-- From a row that stands to the fibers of before: they are the ones at its top. -/
theorem before_of {fs : Array FiberNode} (p : Paired fs) {r : Nat} {rw : FiberNode} (hr : fs[r]? = some rw) {was : Row} (st : Stands fs was) (nodup : (partOf fs r :: was.parts fs).Nodup) :
    ∃ olds, Line was.first olds ∧ olds.map (·.1) = was.tops ∧ Before fs r none olds := by
  have all : ∀ {was : Row}, Stands fs was → ∃ olds : List Old, Line was.first olds ∧ olds.map (·.1) = was.tops ∧ ∀ o ∈ olds, fs[o.1]? = some o.2 := by
    intro was
    induction was with
    | nil => exact fun _ => ⟨[], rfl, rfl, fun _ h => nomatch h⟩
    | node f inside behind _ ih =>
      rintro ⟨⟨w, hw, -, hs⟩, -, st⟩
      obtain ⟨olds, line, tops, here⟩ := ih st
      refine ⟨(f, w) :: olds, ⟨rfl, hs ▸ line⟩, by rw [List.map_cons, tops]; rfl, fun o ho => ?_⟩
      rcases List.mem_cons.1 ho with rfl | ho
      · exact hw
      · exact here o ho
  obtain ⟨olds, line, tops, here⟩ := all st
  refine ⟨olds, line, tops, p, ⟨rw, hr⟩, fun _ e => (nomatch e), here, ?_⟩
  rw [Option.toList_none, List.nil_append, tops]
  exact nodup.sublist ((was.tops_all.map _).cons_cons _)

section
variable {W : Type}

theorem reconcileArray_gives (tracks : Bool) (r : Nat) : ∀ (items : List Val) {forms : List (Option Form)}, items.mapM formOf = some forms →
    ∀ (olds : List Old) (index last : Nat) (old prev first : Option Nat)
    (s : Store W), (tracks = true ∨ olds = []) → Line old olds → Before s.fibers r prev olds → (prev = none → first = none) →
    Comes (reconcileChildrenArray tracks r items index last old prev first) s r prev first (inOrder tracks olds index last forms)
  | [], forms, h, olds, index, last, old, prev, first, s, t, line, b, start => by
    obtain rfl : forms = [] := by simpa using h.symm
    obtain ⟨fs', run, size, up, others⟩ : ∃ fs', Gives (deleteRemainingChildren tracks r s.nextFiber old) s () (s.put fs') ∧ Loses s.fibers fs' r (olds.map (·.1)) := by
      rcases t with rfl | rfl
      · exact deleteRemaining_gives r olds _ _ s line (fun o ho => ⟨b.old o ho, fun e => (b.apart.2.1 o ho).1 (by rw [e])⟩) b.length
      · cases line; exact ⟨s.fibers, by cases s.nextFiber <;> rfl, .nil _ _⟩
    rw [inOrder_nil]
    refine ⟨fs', [], none, ?_, .nil b size up others⟩
    unfold Gives at *
    rw [reconcileChildrenArray, run_bind, run_get]
    simp only
    rw [run_bind, run]
    cases prev with
    | none => rw [start rfl]; rfl
    | some _ => rfl
  | child :: items, forms, h, [], index, last, old, prev, first, s, t, line, b, start => by
    cases line
    obtain ⟨fs', gs, first', run, mk⟩ := createRemaining_gives tracks r (child :: items) h index last prev first s b start
    obtain ⟨form, rest, rfl, -, -⟩ := mapM_cons h
    rw [inOrder_new]
    refine ⟨fs', gs, first', ?_, mk⟩
    unfold Gives at *
    rw [reconcileChildrenArray, run]
    exact fun h => nomatch h
  | child :: items, forms, h, o :: olds, index, last, old, prev, first, s, t, ⟨e, line⟩, b, start => by
    subst e
    obtain rfl : tracks = true := t.resolve_right fun h => nomatch h
    obtain ⟨form, rest, rfl, hc, hr⟩ := mapM_cons h
    have ho := b.old o List.mem_cons_self
    obtain ⟨next, line', step⟩ : ∃ next, Line next (nextOld index o olds).2 ∧ (reconcileChildrenArray true r (child :: items) index last (some o.1) prev first).run.run s =
        (do match ← updateSlot r ((nextOld index o olds).1.map (·.1)) child with
          | none => updateRemaining true r (child :: items) (← remaining (← get).nextFiber (some o.1) []) index last prev first
          | some new => do
            if let some o := (nextOld index o olds).1.map (·.1) then if true && (← read new).alternate.isNone then deleteChild true r o
            let last ← placeChild true new last index
            reconcileChildrenArray true r items (index + 1) last next (some new) (← chain prev first new) : React W (Option Nat)).run.run s := by
      rw [reconcileChildrenArray, run_bind, run_read ho]
      rcases nextOld_is index o olds with ⟨e, lt⟩ | ⟨e, le⟩ <;> rw [e]
      · exact ⟨some o.1, ⟨rfl, line⟩, by simp only [ite_eq_left (show o.2.index > index from lt)]; rfl⟩
      · exact ⟨o.2.sibling, line, by simp only [ite_eq_right (show ¬ o.2.index > index from Nat.not_lt.2 le)]; rfl⟩
    -- the rest by the keys
    have byKey : (updateSlot r ((nextOld index o olds).1.map (·.1)) child).run.run s = some (.ok none, s) →
        Comes (reconcileChildrenArray true r (child :: items) index last (some o.1) prev first) s r prev first (byName true (named (o :: olds) []) index last (form :: rest)) := fun slot => by
      obtain ⟨fs', gs, first', run, mk⟩ := updateRemaining_gives r (child :: items) h (named (o :: olds) []) index last prev first s b.named (named_right (o :: olds)
        [] .nil fun _ h => nomatch h).2.1 start
      refine ⟨fs', gs, first', ?_, mk⟩
      have all := remaining_gives (o :: olds) s.nextFiber (some o.1) [] s ⟨rfl, line⟩ b.old b.length
      unfold Gives at *
      rw [step, run_bind, slot]
      simp only
      rw [run_bind, run_get]
      simp only
      rw [run_bind, show (remaining s.nextFiber (some o.1) []).run.run s = _ from all]
      exact run
    have slot : (updateSlot r ((nextOld index o olds).1.map (·.1)) child).run.run s = (match form with
        | none => return none
        | some form => if form.key = (nextOld index o olds).1.bind (·.2.key) then return some (← updateSame r ((nextOld index o olds).1.map (·.1)) form) else return none :
          React W (Option Nat)).run.run s := by
      unfold updateSlot
      rcases nextOld_is index o olds with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · simp only [Option.map_none, pure_bind]; rw [run_formOf, hc]; rfl
      · simp only [Option.map_some, pure_bind]; rw [run_bind, run_read ho]; simp only; rw [run_formOf, hc]; rfl
    cases form with
    | none =>
      rw [show inOrder true (o :: olds) index last (none :: rest) = byName true (named (o :: olds) []) index last (none :: rest) by unfold inOrder; rfl]
      exact byKey slot
    | some form =>
      simp only at slot
      unfold inOrder
      simp only
      split
      · next same =>
        rw [ite_eq_left same] at slot
        have parts : (nextOld index o olds).2.Sublist (o :: olds) ∧ (∀ x, (nextOld index o olds).1 = some x → x = o ∧ (nextOld index o olds).2 = olds) := by
          rcases nextOld_is index o olds with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
          · exact ⟨.refl _, fun _ h => nomatch h⟩
          · exact ⟨List.sublist_cons_self _ _, fun _ h => by cases h; exact ⟨rfl, rfl⟩⟩
        generalize nextOld index o olds = n at *
        obtain ⟨here, later⟩ := n
        obtain ⟨sub, only⟩ := parts
        simp only at *
        have finds : Finds s.fibers form (here.map (·.1)) (here.filter (·.2.isFor form)) := by
          cases here with
          | none => exact fun _ e => nomatch e
          | some x =>
            obtain ⟨rfl, -⟩ := only x rfl
            cases is : x.2.isFor form with
            | true => simp only [Option.filter_some, is, ite_true, Option.map_some]; exact ⟨rfl, ho, is⟩
            | false => simp only [Option.filter_some, is, Bool.false_eq_true, ite_false, Option.map_some]; exact fun c e => by cases e; exact ⟨_, ho, is⟩
        have from_ : ∀ x, here.filter (·.2.isFor form) = some x → here = some x := fun x h => (Option.filter_eq_some_iff.1 h).1
        have dels : (if (here.filter (·.2.isFor form)).isNone = true then here.toList.map (·.1) else []) = (if (here.filter (·.2.isFor form)).isNone = true then here.map (·.1) else none).toList := by
          split <;> cases here <;> rfl
        rw [dels]
        generalize here.filter (·.2.isFor form) = stays at *
        have := Comes.cons (k := fun new => do
            if let some o := here.map (·.1) then if true && (← read new).alternate.isNone then deleteChild true r o
            let last ← placeChild true new last index
            reconcileChildrenArray true r items (index + 1) last next (some new) (← chain prev first new))
          (go := fun new last first => reconcileChildrenArray true r items (index + 1) last next (some new) first) b finds (fun x h => (only x (from_ x h)).1 ▸ List.mem_cons_self) sub
          (fun x hx e => by
            obtain ⟨rfl, rfl⟩ := only x (from_ x e)
            have := b.apart.2.2
            rw [List.map_cons, List.nodup_cons] at this
            exact this.1 (List.mem_map_of_mem (f := fun o : Old => partOf s.fibers o.1) hx)) true index last first (if stays.isNone then here.map (·.1) else none) (inOrder_uses true rest later _ _)
          (fun g fs₁ w hw ha hold => ?_) fun g fs' b' => reconcileArray_gives true r items hr later (index + 1) _ next (some g) _ (s.put fs') (.inl rfl) line' b' fun e => nomatch e
        · obtain ⟨fs', gs, first', run, mk⟩ := this
          refine ⟨fs', gs, first', ?_, mk⟩
          unfold Gives at *
          rw [← run, step, run_bind, slot, run_bind, run_bind]
          generalize (updateSame r (here.map (·.1)) form).run.run s = q
          rcases q with _ | ⟨_ | g, s'⟩ <;> rfl
        · cases here with
          | none => cases stays <;> rfl
          | some x =>
            simp only [Option.map_some, Bool.true_and]
            rw [run_bind, run_read (s := s.put fs₁) hw]
            simp only [ha]
            cases stays <;> rfl
      · next other =>
        rw [ite_eq_right other] at slot
        exact byKey slot
termination_by items => items.length

end

section
variable {W : Type}

/-- `x` makes the fiber of a child. -/
def Creates (x : React W Nat) (s : Store W) (r : Nat) (form : Form) (old : Option Old) : Prop :=
  ∃ g fs', Gives x s g (s.put fs') ∧ s.fibers.size ≤ fs'.size ∧ g < fs'.size ∧ (∀ n, s.fibers.size ≤ n → n < fs'.size → n = g) ∧
    Fate.At ⟨form, 0, old, 0⟩ s.fibers fs' r s.entangledRenderLanes g none ∧ ∀ n, n ≠ g → (∀ c v, old = some (c, v) → n ≠ c) → n < s.fibers.size → fs'[n]? = s.fibers[n]?

theorem newFiber_creates (r : Nat) (form : Form) (s : Store W) : Creates (newFiber r form) s r form none := by
  obtain ⟨fs', run, a, b, c⟩ := newFiber_gives r form s
  exact ⟨_, fs', run, by omega, by omega, fun n h h' => by omega, ⟨Nat.le_refl _, b⟩, fun n _ _ => c n⟩

theorem reuseFiber_creates (r : Nat) {c : Nat} (form : Form) {v : FiberNode} {s : Store W} (hv : s.fibers[c]? = some v)
    (p : Paired s.fibers) : Creates (reuseFiber r c form) s r form (some (c, v)) := by
  obtain ⟨g, fs', run, a, b, c', d, e⟩ := reuseFiber_gives r form hv p
  exact ⟨g, fs', run, a, b, c', d, fun n h h' => e n h (h' c v rfl)⟩

/-- Some fibers go, and then one child comes. -/
theorem placeSingle_gives {s : Store W} {r : Nat} {olds : List Old} (b : Before s.fibers r none olds) {form : Form} {old : Option Old} (mem : ∀ o, old = some o → o ∈ olds)
    {fs₁ : Array FiberNode} {gone : List Nat} (l : Loses s.fibers fs₁ r gone)
      {x : React W Nat} (create : Paired fs₁ → (∀ c v, old = some (c, v) → fs₁[c]? = some v) → Creates x (s.put fs₁) r form old) (tracks : Bool) :
    ∃ g fs', Gives (do placeSingleChild tracks (← x))
      (s.put fs₁) g (s.put fs') ∧ Makes s.fibers fs' r s.entangledRenderLanes none [⟨form, 0, old, if tracks && old.isNone then 134217730 else 0⟩] gone (some g) [g] := by
  obtain ⟨-, a₂, -⟩ := b.apart
  obtain ⟨rw, hr⟩ := b.up
  have same := parts_same (fs := s.fibers) (fs' := fs₁) fun n => by
    by_cases e : n = r
    · subst e; rw [alternateOf_some hr, alternateOf_some (l.2.1 rw hr), lose_alternate gone rw]
    · unfold alternateOf; rw [l.2.2 n e]
  have hc : ∀ c v, old = some (c, v) → c ≠ r ∧ fs₁[c]? = some v := fun c v ho => by
    have := mem _ ho
    have ne : c ≠ r := fun e => (a₂ _ this).1 (by rw [e])
    exact ⟨ne, (l.2.2 c ne).trans (b.old _ this)⟩
  obtain ⟨g, fs₂, run, size, ltg, new, at_, others⟩ := create (same.2 b.paired) fun c v ho => (hc c v ho).2
  rw [put_fibers] at size new at_ others
  rw [l.1] at size new
  have gr : g ≠ r := by
    unfold Fate.At at at_
    have := lt_of_some hr
    cases ho : old with
    | none => simp only [ho] at at_; have := l.1; omega
    | some o =>
      obtain ⟨c, v⟩ := o
      simp only [ho] at at_
      obtain ⟨hv, -, -, (⟨a, -⟩ | ⟨-, le, -⟩), -⟩ := at_
      · intro e; subst e
        exact (a₂ _ (mem _ ho)).1 (b.paired.other ((alternateOf_some (b.old _ (mem _ ho))).trans a)).symm
      · have := l.1; omega
  -- the flags
  obtain ⟨own, hg⟩ : ∃ own, fs₂[g]? = some (Fate.made ⟨form, 0, old, 0⟩ r s.entangledRenderLanes own none) := at_.at_
  obtain ⟨fs', run', at₃, same₃, size₃⟩ : ∃ fs', (placeSingleChild tracks g : React W Nat).run.run (s.put fs₂) = some (.ok g, s.put fs') ∧
      (∀ own, fs₂[g]? = some (Fate.made ⟨form, 0, old, 0⟩ r s.entangledRenderLanes own none) →
        fs'[g]? = some (Fate.made ⟨form, 0, old, if tracks && old.isNone then 134217730 else 0⟩ r s.entangledRenderLanes own none)) ∧ (∀ n, n ≠ g → fs'[n]? = fs₂[n]?) ∧ fs'.size = fs₂.size := by
    have isNew : (Fate.made ⟨form, 0, old, 0⟩ r s.entangledRenderLanes own none).alternate.isNone = old.isNone := by rw [(made_links ..).2.2.2]; cases old <;> rfl
    have run : (placeSingleChild tracks g : React W Nat).run.run (s.put fs₂) = (do if tracks && old.isNone then write g fun (f : FiberNode) => { f with flags := f.flags ||| 134217730 }
                                                                                   return g : React W Nat).run.run (s.put fs₂) := by
      unfold placeSingleChild; rw [run_bind, run_read (s := s.put fs₂) hg]; simp only [isNew]
    cases h : tracks && old.isNone with
    | false => rw [run, h]; exact ⟨fs₂, rfl, fun _ h => h, fun _ _ => rfl, rfl⟩
    | true =>
      rw [run, h]
      refine ⟨_, rfl, fun own h => ?_, fun n ne => ?_, by simp [put_fibers]⟩
      · obtain rfl : old = none := by cases old <;> simp_all
        rw [put_fibers, Array.getElem?_modify, ite_eq_left rfl, h]; simp [Fate.made]
      · rw [put_fibers, Array.getElem?_modify, ite_eq_right (Ne.symm ne)]
  have st : Step s.fibers fs' r s.entangledRenderLanes none ⟨form, 0, old, if tracks && old.isNone then 134217730 else 0⟩ gone g := by
    refine ⟨?_, fun _ _ e => (nomatch e), fun rw' h => ?_, fun n lt ng nr _ nc => ?_, by omega, by omega, fun n h h' => new n h (by omega)⟩
    · unfold Fate.At at at_ ⊢
      cases ho : old with
      | none => simp only [ho] at at_ at₃ ⊢; exact ⟨l.1 ▸ at_.1, at₃ _ at_.2⟩
      | some o =>
        obtain ⟨c, v⟩ := o
        simp only [ho] at at_ at₃ ⊢
        obtain ⟨-, hc', own', hx, hx'⟩ := at_
        have cg : c ≠ g := fun e => by
          rcases hx with ⟨a, -⟩ | ⟨-, le, -⟩
          · exact (b.paired c g ((alternateOf_some (b.old _ (mem _ ho))).trans a)).1 e.symm
          · have := lt_of_some (b.old _ (mem _ ho)); have := l.1; omega
        refine ⟨b.old _ (mem _ ho), by rw [same₃ c cg, hc'], own', ?_, at₃ own' hx'⟩
        rcases hx with ⟨a, hx⟩ | ⟨a, le, e⟩
        · exact .inl ⟨a, by rw [← hx, l.2.2 g gr]⟩
        · exact .inr ⟨a, l.1 ▸ le, e⟩
    · have ltr := lt_of_some hr
      rw [same₃ r gr.symm, others r gr.symm (fun c v ho => (hc c v ho).1.symm) (by rw [l.1]; exact ltr)]
      exact l.2.1 rw' h
    · rw [same₃ n ng, others n ng nc (by rw [l.1]; exact lt), l.2.2 n nr]
  refine ⟨g, fs', ?_, ?_⟩
  · unfold Gives at *
    rw [run_bind, run]; exact run'
  · have next := b.next st mem (List.nil_sublist _) fun _ h => nomatch h
    have := Makes.cons b st mem (List.nil_sublist _) (fun _ h => nomatch h) (fun _ h => nomatch h) (.nil next rfl (fun _ h => h) fun _ _ => rfl) (gone' := []) (fates := [])
    rw [List.append_nil] at this
    exact this

end

section
variable {W : Type}

/-- What a function does before it makes the fiber of one child: some fibers go. -/
def Picks (x : React W Nat) (s : Store W) (r : Nat) (form : Form) (made : Option Old × List Nat) : Prop :=
  ∃ (y : React W Nat) (fs₁ : Array FiberNode), x.run.run s = y.run.run (s.put fs₁) ∧ Loses s.fibers fs₁ r made.2 ∧
    (Paired fs₁ → (∀ c v, made.1 = some (c, v) → fs₁[c]? = some v) → Creates y (s.put fs₁) r form made.1)

theorem reconcileSingle_gives (r : Nat) {form : Form} (text : form.tag ≠ 6) : ∀ (olds : List Old) (room : Nat) (first : Option Nat) (s : Store W), Line first olds →
    (∀ o ∈ olds, s.fibers[o.1]? = some o.2 ∧ o.1 ≠ r) → olds.length ≤ room → Picks (reconcileSingle true r form room first) s r form (pick olds form)
  | [], room, first, s, line, _, _ => by
    cases line
    refine ⟨newFiber r form, s.fibers, by cases room <;> rfl, ?_, fun _ _ => ?_⟩
    · unfold pick; simp only [List.drop_nil]; exact .nil _ _
    · unfold pick; simp only [List.drop_nil]; exact newFiber_creates r form _
  | (c, v) :: olds, 0, _, _, _, _, h => by simp at h
  | (c, v) :: olds, room + 1, first, s, ⟨e, line⟩, here, h => by
    subst e
    obtain ⟨hv, ne⟩ := here (c, v) List.mem_cons_self
    have here' : ∀ o ∈ olds, s.fibers[o.1]? = some o.2 ∧ o.1 ≠ r := fun o ho => here o (List.mem_cons_of_mem _ ho)
    have short : olds.length ≤ room := by simpa using h
    rw [pick_cons text]
    by_cases key : v.key = form.key
    · rw [ite_eq_left key]
      by_cases is : v.isFor form = true
      · rw [ite_eq_left is]
        obtain ⟨fs₁, run, l⟩ := deleteRemaining_gives r olds room v.sibling s line here' short
        refine ⟨reuseFiber r c form, fs₁, ?_, l, fun p hold => reuseFiber_creates r form (hold c v rfl) p⟩
        unfold Gives at run
        rw [reconcileSingle, run_bind, run_read hv]
        simp only [ite_eq_left key, is, ite_true]
        rw [run_bind, run]
      · rw [ite_eq_right is]
        obtain ⟨fs₁, run, l⟩ := deleteRemaining_gives r ((c, v) :: olds) (room + 1) (some c) s ⟨rfl, line⟩ here h
        refine ⟨newFiber r form, fs₁, ?_, l, fun _ _ => newFiber_creates r form _⟩
        unfold Gives at run
        rw [reconcileSingle, run_bind, run_read hv]
        simp only [ite_eq_left key, is, Bool.false_eq_true, ite_false]
        rw [run_bind, run]
    · rw [ite_eq_right key]
      obtain ⟨-, -, same⟩ := lost_at r (some c) s.fibers
      obtain ⟨y, fs₁, run, l, create⟩ := reconcileSingle_gives r text olds room v.sibling (s.put (lost r (some c) s.fibers)) line (fun o ho => ⟨(same _ (here' o ho).2).trans (here' o ho).1,
        (here' o ho).2⟩) short
      refine ⟨y, fs₁, ?_, l.cons, create⟩
      rw [reconcileSingle, run_bind, run_read hv]
      simp only [ite_eq_right key]
      rw [run_bind, deleteChild_gives]
      exact run

end

section
variable {W : Type}

/-- `reconcileChildFibersImpl`, when the child isn't a list -/
def reconcileOne (tracks : Bool) (returnFiber room : Nat) (current : Option Nat) (form : Form) : React W (Option Nat) := do
  let isText ← match current with | some c => do pure (decide ((← read c).tag = 6)) | none => pure false
  match form.tag, isText, current with
  | 6, true, some c =>
    deleteRemainingChildren tracks returnFiber room (← read c).sibling
    return some (← placeSingleChild tracks (← reuseFiber returnFiber c form))
  | 6, _, _ =>
    deleteRemainingChildren tracks returnFiber room current
    return some (← placeSingleChild tracks (← newFiber returnFiber form))
  | _, _, _ => return some (← placeSingleChild tracks (← reconcileSingle tracks returnFiber form room current))

theorem reconcileOne_gives (tracks : Bool) {s : Store W} {r : Nat} {olds : List Old} (b : Before s.fibers r none olds) (t : tracks = true ∨ olds = []) {current : Option Nat} (line : Line current olds)
    (form : Form) : ∃ g fs', Gives (reconcileOne tracks r s.nextFiber current form) s (some g) (s.put fs') ∧
      Makes s.fibers fs' r s.entangledRenderLanes none (single tracks olds form).1 (single tracks olds form).2 (some g) [g] := by
  have here : ∀ o ∈ olds, s.fibers[o.1]? = some o.2 ∧ o.1 ≠ r := fun o ho => ⟨b.old o ho, fun e => (b.apart.2.1 o ho).1 (by rw [e])⟩
  -- all of them go, or nothing was there
  have all : ∃ fs₁, Gives (deleteRemainingChildren tracks r s.nextFiber current) s () (s.put fs₁) ∧ Loses s.fibers fs₁ r (olds.map (·.1)) := by
    rcases t with rfl | rfl
    · exact deleteRemaining_gives r olds _ _ s line here b.length
    · cases line; exact ⟨s.fibers, by cases s.nextFiber <;> rfl, .nil _ _⟩
  have picks : ∃ x : React W Nat, Picks x s r form (pick olds form) ∧
      (reconcileOne tracks r s.nextFiber current form).run.run s = (do return some (← placeSingleChild tracks (← x)) : React W (Option Nat)).run.run s := by
    by_cases text : form.tag = 6
    · obtain ⟨fs₁, run, l⟩ := all
      cases olds with
      | nil =>
        cases line
        refine ⟨do deleteRemainingChildren tracks r s.nextFiber none; newFiber r form, ⟨newFiber r form, fs₁, by unfold Gives at run; rw [run_bind, run], ?_, fun _ _ => ?_⟩, ?_⟩
        · unfold pick; simp only [List.drop_nil]; exact l
        · unfold pick; simp only [List.drop_nil]; exact newFiber_creates r form _
        · unfold reconcileOne; simp only [text, pure_bind, bind_assoc]
      | cons o olds =>
        obtain ⟨c, v⟩ := o
        obtain ⟨rfl, line⟩ := line
        obtain rfl : tracks = true := t.resolve_right fun h => nomatch h
        have hv := b.old (c, v) List.mem_cons_self
        by_cases is : v.tag = 6
        · obtain ⟨fs₁, run, l⟩ := deleteRemaining_gives r olds s.nextFiber v.sibling s line (fun o ho => here o (List.mem_cons_of_mem _ ho)) (Nat.le_of_succ_le b.length)
          refine ⟨do deleteRemainingChildren true r s.nextFiber v.sibling; reuseFiber r c form, ⟨reuseFiber r c form, fs₁, by unfold Gives at run; rw [run_bind, run], ?_, fun p hold => ?_⟩, ?_⟩
          · unfold pick; simp [text, is]; exact l
          · unfold pick at hold ⊢; simp only [text, is, ite_true, List.length_nil, List.drop_zero, beq_self_eq_true] at hold ⊢; exact reuseFiber_creates r form (hold c v rfl) p
          · unfold reconcileOne
            simp only [text, bind_assoc, pure_bind]
            rw [run_bind, run_read hv]
            simp only [is, decide_true]
            rw [run_bind, run_read hv]
        · refine ⟨do deleteRemainingChildren true r s.nextFiber (some c); newFiber r form, ⟨newFiber r form, fs₁, by unfold Gives at run; rw [run_bind, run], ?_, fun _ _ => ?_⟩, ?_⟩
          · unfold pick; simp [text, is]; exact l
          · unfold pick; simp [text, is]; exact newFiber_creates r form _
          · unfold reconcileOne
            simp only [text, bind_assoc, pure_bind]
            rw [run_bind, run_read hv]
            simp only [is, decide_false]
    · refine ⟨reconcileSingle tracks r form s.nextFiber current, ?_, ?_⟩
      · rcases t with rfl | rfl
        · exact reconcileSingle_gives r text olds _ _ s line here b.length
        · cases line
          refine ⟨newFiber r form, s.fibers, by cases s.nextFiber <;> rfl, ?_, fun _ _ => ?_⟩
          · unfold pick; simp only [List.drop_nil]; exact .nil _ _
          · unfold pick; simp only [List.drop_nil]; exact newFiber_creates r form _
      · unfold reconcileOne
        have other : ∀ isText : Bool, (match form.tag, isText, current with
            | 6, true, some c => do
              deleteRemainingChildren tracks r s.nextFiber (← read c).sibling
              return some (← placeSingleChild tracks (← reuseFiber r c form))
            | 6, _, _ => do
              deleteRemainingChildren tracks r s.nextFiber current
              return some (← placeSingleChild tracks (← newFiber r form))
            | _, _, _ => do return some (← placeSingleChild tracks (← reconcileSingle tracks r form s.nextFiber current)) : React W (Option Nat)) =
            (do return some (← placeSingleChild tracks (← reconcileSingle tracks r form s.nextFiber current))) := fun isText => by
          split <;> first | exact absurd ‹form.tag = 6› text | rfl
        cases olds with
        | nil => cases line; simp only [pure_bind]; rw [other]
        | cons o olds =>
          obtain ⟨c, v⟩ := o
          obtain ⟨rfl, line⟩ := line
          simp only [pure_bind]
          rw [run_bind, run_read (b.old (c, v) List.mem_cons_self)]
          simp only
          rw [other]
  obtain ⟨x, ⟨y, fs₁, run, l, create⟩, eq⟩ := picks
  obtain ⟨g, fs', run', mk⟩ := placeSingle_gives b (pick_mem olds) l create tracks
  refine ⟨g, fs', ?_, mk⟩
  unfold Gives at *
  rw [eq, run_bind, run]
  rw [run_bind] at run'
  generalize y.run.run (s.put fs₁) = q at run' ⊢
  rcases q with _ | ⟨_ | a, s'⟩
  · cases run'
  · cases run'
  · simp only at run' ⊢
    rw [run_bind, run']; rfl

/-- What has a form stands for itself: it's no context, and nothing that React has to wait for. -/
theorem unwrap_same (P : Page W) (r room : Nat) {v : Val} (h : (formOf v).isSome = true) : unwrap P r false (room + 1) v = return v := by
  cases v with
  | obj n what => cases what <;> first | rfl | cases h
  | _ => rfl

theorem unwrap_top (P : Page W) (r room : Nat) {v : Val} (h : (formOf (contentIn v)).isSome = true) : unwrap P r true (room + 1) v = return contentIn v := by
  have content : ∀ u : Val, (formOf u).isSome = true → (match u with
      | .obj _ .context => do unwrap P r true room (← readContextDuringReconciliation r u)
      | .obj _ .promise | .obj _ (.lazy _) => do unwrap P r true room (← unwrapChild P u)
      | _ => return u : React W Val) = return u := fun u h => by
    cases u with
    | obj n what => cases what <;> first | rfl | cases h
    | _ => rfl
  cases v with
  | obj n what => cases what with
    | element type key props => cases key with
      | none => exact content _ h
      | some _ => rfl
    | _ => first | rfl | cases h
  | _ => rfl

theorem forms_some : ∀ {items : List Val} {forms : List (Option Form)}, items.mapM formOf = some forms → ∀ v ∈ items, (formOf v).isSome = true
  | [], _, _, _, h => nomatch h
  | item :: items, forms, e, v, h => by
    rw [List.mapM_cons] at e
    cases hi : formOf item with
    | none => rw [hi] at e; cases e
    | some form => cases hs : items.mapM formOf with
      | none => rw [hi, hs] at e; cases e
      | some forms' =>
        rcases List.mem_cons.1 h with rfl | h
        · rw [hi]; rfl
        · exact forms_some hs v h

theorem mapM_same {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} {f : α → m α} : ∀ {l : List α}, (∀ a ∈ l, f a = pure a) → l.mapM f = pure l
  | [], _ => by simp
  | a :: l, h => by rw [List.mapM_cons, h a List.mem_cons_self, mapM_same fun b hb => h b (List.mem_cons_of_mem _ hb)]; simp

/-- spec 031 FR9: **what `reconcileChildFibersImpl` does is what `fatesOf` says of lists.** `olds` are the fibers of before, from `current` on. `fatesOf` has an answer where each child is described.
So none of them is a context or something that React has to wait for. -/
theorem reconcile_gives (P : Page W) (tracks : Bool) {s : Store W} {r : Nat} {olds : List Old} (b : Before s.fibers r none olds) (t : tracks = true ∨ olds = [])
    {current : Option Nat} (line : Line current olds) {child : Val} {made : List Fate × List Nat} (says : fatesOf tracks olds (contentIn child) = some made) :
    ∃ first fs' gs, Gives (reconcileChildFibers P tracks r current child) s first (s.put fs') ∧ Makes s.fibers fs' r s.entangledRenderLanes none made.1 made.2 first gs := by
  have known : (formOf (contentIn child)).isSome = true := by
    unfold fatesOf at says
    split at says
    · next e => rw [e]; rfl
    · cases h : formOf (contentIn child) with
      | none => rw [h] at says; cases says
      | some _ => rfl
  have top : (reconcileChildFibers P tracks r current child).run.run s = (match contentIn child with
      | .obj _ (.list items) => do reconcileChildrenArray tracks r (← items.mapM (unwrap P r false (s.nextObject + 1))) 0 0 current none none
      | child => do match ← (formOf child : Option _) with
        | none => deleteRemainingChildren tracks r s.nextFiber current; return none
        | some form => reconcileOne tracks r s.nextFiber current form : React W (Option Nat)).run.run s := by
    unfold reconcileChildFibers
    rw [run_bind, run_get]
    simp only
    rw [run_bind, run_get]
    simp only
    rw [unwrap_top P r _ known, pure_bind]
    generalize contentIn child = content
    cases content with
    | obj _ what => cases what <;> rfl
    | _ => rfl
  have start : ∀ x : React W (Option Nat), (reconcileChildFibers P tracks r current child).run.run s = x.run.run s → Comes x s r none none made →
    ∃ first fs' gs, Gives (reconcileChildFibers P tracks r current child) s first (s.put fs') ∧
      Makes s.fibers fs' r s.entangledRenderLanes none made.1 made.2 first gs := fun x e ⟨fs', gs, first', run, mk⟩ => ⟨first', fs', gs, by unfold Gives at *; rw [e, run]; rfl, mk⟩
  generalize contentIn child = content at *
  unfold fatesOf at says
  split at says
  · next n items =>
    cases hf : items.mapM formOf with
    | none => rw [hf] at says; cases says
    | some forms =>
      rw [hf] at says; cases says
      refine start _ top ?_
      simp only
      rw [mapM_same fun v hv => unwrap_same P r _ (forms_some hf v hv), pure_bind]
      exact reconcileArray_gives tracks r items hf olds 0 0 current none none s t line b fun _ => rfl
  · next notList =>
    cases hf : formOf content with
    | none => rw [hf] at says; cases says
    | some form =>
      have top' : (reconcileChildFibers P tracks r current child).run.run s = (match (generalizing := false) form with
          | none => do deleteRemainingChildren tracks r s.nextFiber current; return none
          | some form => reconcileOne tracks r s.nextFiber current form : React W (Option Nat)).run.run s := by
        rw [top]
        split
        · next n items => exact (notList n items rfl).elim
        · rw [run_formOf, hf]
      rw [hf] at says
      cases form with
      | none =>
        cases says
        have here : ∀ o ∈ olds, s.fibers[o.1]? = some o.2 ∧ o.1 ≠ r := fun o ho => ⟨b.old o ho, fun e => (b.apart.2.1 o ho).1 (by rw [e])⟩
        obtain ⟨fs₁, run, l⟩ : ∃ fs₁, Gives (deleteRemainingChildren tracks r s.nextFiber current) s () (s.put fs₁) ∧ Loses s.fibers fs₁ r (olds.map (·.1)) := by
          rcases t with rfl | rfl
          · exact deleteRemaining_gives r olds _ _ s line here b.length
          · cases line; exact ⟨s.fibers, by cases s.nextFiber <;> rfl, .nil _ _⟩
        refine ⟨none, fs₁, [], ?_, .nil b l.1 l.2.1 l.2.2⟩
        unfold Gives at *
        rw [top']
        simp only
        rw [run_bind, run]; rfl
      | some form =>
        cases says
        obtain ⟨g, fs', run, mk⟩ := reconcileOne_gives tracks b t line form
        exact ⟨some g, fs', [g], by unfold Gives at *; rw [top']; exact run, mk⟩

end

/-! ## An example -/

/-- A list that is shown with the items `a` (1) and `b` (2), and its alternate (3), which is begun with the same items the other way round -/
private def list : Store Unit := { page := (), fibers := #[
  { tag := 5, child := some 1, alternate := some 3 }, { tag := 5, key := some "a", elementType := .text "li", type := .text "li", return_ := some 0, sibling := some 2 },
  { tag := 5, key := some "b", elementType := .text "li", type := .text "li", return_ := some 0, index := 1 }, { tag := 5, child := some 1, alternate := some 0 }] }
private def li (n : Nat) (key : Units) : Val := .obj n (.element (.text "li") (some key) .null)

-- `b` stays where it is and comes first, with the new fiber 4 as its alternate. `a` is moved behind it: the fiber 5, with 2 in its flags.
#guard match (reconcileChildFibers { call := fun _ _ => stops } true 3 (some 1) (.obj 9 (.list [li 7 "b", li 8 "a"]))).run.run list with
  | some (.ok first, s) => (first, s.fibers.toList.map fun w => (w.alternate, w.sibling, w.flags)) =
      (some 4, [(some 3, none, 0), (some 5, some 2, 0), (some 4, none, 0), (some 0, none, 0), (some 2, some 5, 0), (some 1, none, 2)])
  | _ => false
-- And that's what `fatesOf` says.
#guard (fatesOf true [(1, list.fibers[1]!), (2, list.fibers[2]!)] (.obj 9 (.list [li 7 "b", li 8 "a"]))).map (fun r => (r.1.map fun f => (f.old.map (·.1), f.flags), r.2)) =
  some ([(some 2, 0), (some 1, 2)], [])

end ReactDom.Client.Tree
