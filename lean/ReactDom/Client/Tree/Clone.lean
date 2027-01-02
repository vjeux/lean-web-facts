import ReactDom.Client.Tree.Children

/-!
# A fiber is skipped, and something in it has an update

Then the children of the fiber are copied, and the render goes on with the copies. `cloneAll_gives`: what the loop in `bailoutOnAlreadyFinishedWork`, line 7622, does is what the reconciler would do
for children of which each one stays where it is with all that it has (`again`), and none comes or goes. So all that `Children.lean` says of `Makes` holds here, too.
-/

namespace ReactDom.Client.Tree

variable {fs fs' : Array FiberNode}

section
variable {W : Type}

theorem wip_gives {s : Store W} (p : Paired s.fibers) {c : Nat} {v : FiberNode} (hv : s.fibers[c]? = some v) (props : Val) :
    ∃ g fs₁ own, Gives (createWorkInProgress c props) s g (s.put fs₁) ∧ s.fibers.size ≤ fs₁.size ∧ g < fs₁.size ∧ (∀ n, s.fibers.size ≤ n → n < fs₁.size → n = g) ∧ g ≠ c ∧
      fs₁[c]? = some { v with alternate := some g } ∧ (v.alternate = some g ∧ s.fibers[g]? = some own ∨ v.alternate = none ∧ s.fibers.size ≤ g ∧ own = { v with return_ := none }) ∧
      fs₁[g]? = some (wip c v own props) ∧ ∀ n, n ≠ g → n ≠ c → n < s.fibers.size → fs₁[n]? = s.fibers[n]? := by
  have hc := lt_of_some hv
  unfold Gives createWorkInProgress
  cases ha : v.alternate with
  | none =>
    simp only [run_bind, run_read hv, ha, run_createFiber, write_puts, put_fibers, put_put, run_pure]
    refine ⟨s.fibers.size, _, { v with return_ := none }, rfl, by simp, by simp, fun n h h' => by simp at h'; omega, by omega, ?_, .inr ⟨trivial, Nat.le_refl _, by simp only [ha]⟩, ?_,
      fun n h h' lt => ?_⟩
    · simp only [Array.getElem?_modify, Array.getElem?_push]; grind
    · have ne : ¬ c = s.fibers.size := by omega
      simp only [Array.getElem?_modify, Array.getElem?_push, ne, wip, ite_true, ite_false, Option.map_some]
    · simp only [Array.getElem?_modify, Array.getElem?_push]; grind
  | some a =>
    obtain ⟨ne, back⟩ := p c a ((alternateOf_some hv).trans ha)
    have lta := alternateOf_lt back
    obtain ⟨u, hu⟩ : ∃ u, s.fibers[a]? = some u := ⟨_, Array.getElem?_eq_getElem lta⟩
    rw [alternateOf_some hu] at back
    simp only [run_bind, run_read hv, ha, write_puts, put_fibers, put_put, run_pure]
    refine ⟨a, _, u, rfl, by simp, by simpa using lta, fun n h h' => by simp at h'; omega, ne, ?_, .inl ⟨rfl, hu⟩, ?_, fun n h h' lt => ?_⟩
    · simp only [Array.getElem?_modify, ite_eq_right ne, hv]; rw [← ha]
    · simp only [Array.getElem?_modify, wip]; grind
    · simp only [Array.getElem?_modify]; grind

/-- A child that is there again because something below it has an update: it has all that it had. -/
def again : Old → Fate | (c, v) => ⟨{ tag := v.tag, gets := v.pendingProps, key := v.key, type := v.elementType }, v.index, some (c, v), 0⟩

/-- Nothing stands behind this fiber. -/
def unlink (p : Option Nat) (fs : Array FiberNode) : Array FiberNode := match p with | some p => fs.modify p ({ · with sibling := none }) | none => fs

/-- `g` stands behind this fiber. -/
def link (p : Option Nat) (g : Nat) (fs : Array FiberNode) : Array FiberNode := match p with | some p => fs.modify p ({ · with sibling := some g }) | none => fs

theorem unlink_at (p : Option Nat) (fs : Array FiberNode) : (unlink p fs).size = fs.size ∧ (∀ q w, p = some q → fs[q]? = some w → (unlink p fs)[q]? = some { w with sibling := none }) ∧
    ∀ n, p ≠ some n → (unlink p fs)[n]? = fs[n]? := by
  cases p with
  | none => exact ⟨rfl, fun _ _ e => (nomatch e), fun _ _ => rfl⟩
  | some p =>
    exact ⟨by simp [unlink], fun q w e h => by cases e; rw [unlink, Array.getElem?_modify, ite_eq_left rfl, h]; rfl,
      fun n h => by rw [unlink, Array.getElem?_modify, ite_eq_right fun e => h (by rw [e])]⟩

theorem link_at (p : Option Nat) (g : Nat) (fs : Array FiberNode) : (link p g fs).size = fs.size ∧ (∀ q w, p = some q → fs[q]? = some w → (link p g fs)[q]? = some { w with sibling := some g }) ∧
    ∀ n, p ≠ some n → (link p g fs)[n]? = fs[n]? := by
  cases p with
  | none => exact ⟨rfl, fun _ _ e => (nomatch e), fun _ _ => rfl⟩
  | some p =>
    exact ⟨by simp [link], fun q w e h => by cases e; rw [link, Array.getElem?_modify, ite_eq_left rfl, h]; rfl, fun n h => by rw [link, Array.getElem?_modify, ite_eq_right fun e => h (by rw [e])]⟩

/-- The copy of one child, which comes behind `prev` or is the first one -/
theorem copy_gives {f : Nat} {olds : List Old} {s : Store W} {prev : Option Nat} (b : Before (unlink prev s.fibers) f prev olds) {c : Nat} {v : FiberNode} (mem : (c, v) ∈ olds) :
    ∃ g fs₁, (createWorkInProgress c v.pendingProps).run.run s = some (.ok g, s.put fs₁) ∧ g ≠ f ∧
      Step (unlink prev s.fibers) (unlink (some g) (link prev g (fs₁.modify g ({ · with return_ := some f })))) f s.entangledRenderLanes prev (again (c, v)) [] g := by
  obtain ⟨size₀, at₀, same₀⟩ := unlink_at prev s.fibers
  obtain ⟨a₁, a₂, -⟩ := b.apart
  obtain ⟨fw, hf⟩ := b.up
  have cp : prev ≠ some c := fun e => (a₂ _ mem).2 c e rfl
  have pf : prev ≠ some f := fun e => a₁ f e rfl
  have cf : c ≠ f := fun e => (a₂ _ mem).1 (by rw [e])
  have hv₀ := b.old _ mem
  have hv : s.fibers[c]? = some v := by rw [← same₀ c cp]; exact hv₀
  have paired : Paired s.fibers := (parts_same fun n => by
    by_cases e : prev = some n
    · cases h : s.fibers[n]? with
      | none => unfold alternateOf; rw [h, Array.getElem?_eq_none (by rw [size₀]; exact Array.getElem?_eq_none_iff.1 h)]
      | some w => rw [alternateOf_some h, alternateOf_some (at₀ n w e h)]
    · unfold alternateOf; rw [same₀ n e]).2 b.paired
  obtain ⟨g, fs₁, own, run, size, ltg, new, gc, hc, hown, hg, others⟩ := wip_gives paired hv v.pendingProps
  -- the copy is another fiber than the parent and the one before it
  have far : ∀ n, n < s.fibers.size → partOf (unlink prev s.fibers) n ≠ partOf (unlink prev s.fibers) c → n ≠ g := fun n lt ne e => by
    subst e
    rcases hown with ⟨a, -⟩ | ⟨-, le, -⟩
    · exact ne (b.paired.other ((alternateOf_some hv₀).trans a))
    · omega
  have gf : f ≠ g := far f (by rw [← size₀]; exact lt_of_some hf) ((a₂ _ mem).1).symm
  have ltp : ∀ p, prev = some p → p < s.fibers.size := fun p e => by rw [← size₀]; exact (b.before p e).elim fun _ h => lt_of_some h.1
  have gp : ∀ p, prev = some p → p ≠ g := fun p e => far p (ltp p e) ((a₂ _ mem).2 p e).symm
  have gp' : prev ≠ some g := fun e => gp g e rfl
  refine ⟨g, fs₁, run, gf.symm, ?_⟩
  obtain ⟨-, at₃, same₃⟩ := unlink_at (some g) (link prev g (fs₁.modify g ({ · with return_ := some f })))
  obtain ⟨-, at₂, same₂⟩ := link_at prev g (fs₁.modify g ({ · with return_ := some f }))
  have g₂ : (link prev g (fs₁.modify g ({ · with return_ := some f })))[g]? = some { wip c v own v.pendingProps with return_ := some f } := by
    rw [same₂ g gp', Array.getElem?_modify, ite_eq_left rfl, hg]; rfl
  have other₁ : ∀ n, n ≠ g → (fs₁.modify g ({ · with return_ := some f }))[n]? = fs₁[n]? := fun n h => by rw [Array.getElem?_modify, ite_eq_right (Ne.symm h)]
  have same₃ : ∀ n, n ≠ g → (unlink (some g) (link prev g (fs₁.modify g ({ · with return_ := some f }))))[n]? = (link prev g (fs₁.modify g ({ · with return_ := some f })))[n]? :=
    fun n h => same₃ n fun e => h (Option.some.inj e).symm
  have size₃ : (unlink (some g) (link prev g (fs₁.modify g ({ · with return_ := some f })))).size = fs₁.size := by rw [(unlink_at _ _).1, (link_at _ _ _).1, Array.size_modify]
  refine ⟨⟨hv₀, by rw [same₃ c gc.symm, same₂ c cp, other₁ c gc.symm, hc], ?_⟩, fun p pw e hp' => ?_, fun rw' h => ?_, fun n lt ng nf np nc => ?_, ?_, ?_, fun n h h' => ?_⟩
  · refine ⟨if v.alternate = none then v else own, ?_, ?_⟩
    · rcases hown with ⟨a, h⟩ | ⟨a, le, -⟩
      · rw [ite_eq_right (by rw [a]; exact fun h => nomatch h)]; exact .inl ⟨a, by rw [same₀ g gp', h]⟩
      · exact .inr ⟨a, by rw [size₀]; exact le, ite_eq_left a⟩
    · rw [at₃ g _ rfl g₂]
      have : (if v.alternate = none then v else own).tag = own.tag ∧ (if v.alternate = none then v else own).key = own.key ∧ (if v.alternate = none then v else own).elementType = own.elementType ∧
          (if v.alternate = none then v else own).stateNode = own.stateNode := by
        rcases hown with ⟨a, -⟩ | ⟨a, -, e⟩
        · rw [ite_eq_right (by rw [a]; exact fun h => nomatch h)]; exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [ite_eq_left a, e]; exact ⟨rfl, rfl, rfl, rfl⟩
      simp only [again, Fate.made, wip, this, Nat.or_zero, Option.getD_none]
  · obtain ⟨pw₀, h₀⟩ : ∃ w, s.fibers[p]? = some w := ⟨_, Array.getElem?_eq_getElem (ltp p e)⟩
    rw [at₀ p _ e h₀] at hp'; cases hp'
    rw [same₃ p (gp p e), at₂ p pw₀ e (by rw [other₁ p (gp p e), others p (gp p e) (fun h => cp (by rw [e, h])) (ltp p e), h₀])]
  · rw [same₃ f gf, same₂ f pf, other₁ f gf, others f gf cf.symm (by rw [← size₀]; exact lt_of_some hf), ← same₀ f pf, h]; rfl
  · rw [same₃ n ng, same₂ n np, other₁ n ng, others n ng (nc c v rfl) (by rw [← size₀]; exact lt), same₀ n np]
  · rw [size₀, size₃]; exact size
  · rw [size₃]; exact ltg
  · rw [size₀] at h; rw [size₃] at h'; exact new n h h'

theorem clone_gives (f : Nat) : ∀ (olds : List Old) (room : Nat) (child : Option Nat) (p : Nat) (s : Store W), Line child olds → Before (unlink (some p) s.fibers) f (some p) olds →
    olds.length ≤ room →
    ∃ fs' gs first, Gives (bailoutOnAlreadyFinishedWork.clone f room child (some p)) s () (s.put fs') ∧
      Makes (unlink (some p) s.fibers) fs' f s.entangledRenderLanes (some p) (olds.map again) [] first gs
  | [], room, child, p, s, line, b, _ => by
    cases line
    exact ⟨unlink (some p) s.fibers, [], none, by cases room <;> rfl, .nil b rfl (fun _ h => h) fun _ _ => rfl⟩
  | (c, v) :: olds, 0, _, _, _, _, _, h => by simp at h
  | (c, v) :: olds, room + 1, child, p, s, ⟨e, line⟩, b, h => by
    subst e
    have cp : some p ≠ some c := fun e => (b.apart.2.1 _ List.mem_cons_self).2 c e rfl
    have hv : s.fibers[c]? = some v := by rw [← (unlink_at (some p) s.fibers).2.2 c cp]; exact b.old _ List.mem_cons_self
    obtain ⟨g, fs₁, run, -, st⟩ := copy_gives b List.mem_cons_self
    have mem : ∀ o, (again (c, v)).old = some o → o ∈ (c, v) :: olds := fun o h => by cases h; exact List.mem_cons_self
    have ne : ∀ o ∈ olds, (again (c, v)).old ≠ some o := fun o ho e => by
      cases e
      have := b.apart.2.2
      rw [List.map_cons, List.nodup_cons] at this
      exact this.1 (List.mem_map_of_mem (f := fun o : Old => partOf (unlink (some p) s.fibers) o.1) ho)
    have next := b.next st mem (List.sublist_cons_self _ _) ne
    obtain ⟨fs', gs, first, run', mk⟩ := clone_gives f olds room v.sibling g (s.put (link (some p) g (fs₁.modify g ({ · with return_ := some f })))) line next (by simpa using h)
    refine ⟨fs', g :: gs, some g, ?_, .cons b st mem (List.sublist_cons_self _ _) ne (fun x hx o ho => ?_) mk⟩
    · unfold Gives at *
      rw [bailoutOnAlreadyFinishedWork.clone, run_bind, run_read hv]
      simp only
      rw [run_bind, run]
      simp only
      exact run'
    · obtain ⟨⟨c', v'⟩, here, rfl⟩ := List.mem_map.1 hx
      cases ho; exact here

end

theorem modify_at (f : Nat) (h : FiberNode → FiberNode) (fs : Array FiberNode) : (fs.modify f h).size = fs.size ∧ (∀ w, fs[f]? = some w → (fs.modify f h)[f]? = some (h w)) ∧ ∀ n, n ≠ f →
    (fs.modify f h)[n]? = fs[n]? :=
  ⟨by simp, fun w e => by rw [Array.getElem?_modify, ite_eq_left rfl, e]; rfl, fun n e => by rw [Array.getElem?_modify, ite_eq_right (Ne.symm e)]⟩

theorem modify_self {fs : Array FiberNode} {f : Nat} {w : FiberNode} (hw : fs[f]? = some w) (change : FiberNode → FiberNode) : (fs.modify f change)[f]? = some (change w) :=
  (modify_at f change fs).2.1 w hw
theorem modify_others {fs : Array FiberNode} {f n : Nat} {change : FiberNode → FiberNode} (ne : n ≠ f) : (fs.modify f change)[n]? = fs[n]? := (modify_at f change fs).2.2 n ne

theorem modify_parts {f : Nat} {h : FiberNode → FiberNode} (same : ∀ w, (h w).alternate = w.alternate) (fs : Array FiberNode) :
    (∀ n, partOf (fs.modify f h) n = partOf fs n) ∧ (Paired fs → Paired (fs.modify f h)) := parts_same fun n => by
  obtain ⟨-, a, b⟩ := modify_at f h fs
  by_cases e : n = f
  · subst e
    cases hn : fs[n]? with
    | none => unfold alternateOf; rw [hn, Array.getElem?_eq_none (by simpa using hn)]
    | some w => rw [alternateOf_some (a w hn), alternateOf_some hn, same]
  · unfold alternateOf; rw [b n e]

/-- What is in the fiber around the children but isn't its alternate doesn't matter to what is so before they come, … -/
theorem Before.around {f : Nat} {prev : Option Nat} {olds : List Old} {h : FiberNode → FiberNode} (same : ∀ w, (h w).alternate = w.alternate)
    (b : Before fs f prev olds) : Before (fs.modify f h) f prev olds := by
  obtain ⟨-, at_, others⟩ := modify_at f h fs
  obtain ⟨parts, paired⟩ := modify_parts (f := f) same fs
  obtain ⟨a₁, a₂, -⟩ := b.apart
  obtain ⟨fw, hf⟩ := b.up
  refine ⟨paired b.paired, ⟨_, at_ fw hf⟩, fun p e => by rw [others p fun h => a₁ p e (by rw [h])]; exact b.before p e,
    fun o ho => by rw [others o.1 fun h => (a₂ o ho).1 (by rw [h])]; exact b.old o ho, ?_⟩
  rw [show partOf (fs.modify f h) = partOf fs from funext parts]; exact b.nodup

/-- … and not to what is so afterwards. -/
theorem Makes.around {f : Nat} {lanes : Lanes} {prev first : Option Nat} {olds : List Old} {fates : List Fate} {gs : List Nat} {h : FiberNode → FiberNode} (same : ∀ w, (h w).alternate = w.alternate)
    (b : Before fs f prev olds) (uses : ∀ fate ∈ fates, ∀ o, fate.old = some o → o ∈ olds) (mk : Makes fs fs' f lanes prev fates [] first gs) :
    Makes (fs.modify f h) (fs'.modify f h) f lanes prev fates [] first gs := by
  obtain ⟨size, at_, others⟩ := modify_at f h fs
  obtain ⟨size', at', others'⟩ := modify_at f h fs'
  obtain ⟨parts, -⟩ := modify_parts (f := f) same fs
  obtain ⟨parts', paired'⟩ := modify_parts (f := f) same fs'
  obtain ⟨a₁, a₂, -⟩ := b.apart
  obtain ⟨fw, hf⟩ := b.up
  have ltf := lt_of_some hf
  have row : ∀ {gs : List Nat} {fates : List Fate} {first : Option Nat}, (∀ fate ∈ fates, ∀ o, fate.old = some o → o ∈ olds) → MadeRow fs fs' f lanes first gs fates →
      MadeRow (fs.modify f h) (fs'.modify f h) f lanes first gs fates := by
    intro gs
    induction gs with
    | nil =>
      intro fates first _ r
      cases fates with
      | nil => exact r
      | cons _ _ => exact r.elim
    | cons g gs ih =>
      intro fates first uses r
      cases fates with
      | nil => exact r.elim
      | cons fate fates =>
        obtain ⟨e, p, next, at₁, rest⟩ := r
        have use := uses fate List.mem_cons_self
        have gf : g ≠ f := fun e => by
          subst e
          rw [mk.parts g ltf] at p
          unfold Fate.part at p
          unfold Fate.At at at₁
          cases ho : fate.old with
          | none => simp only [ho] at at₁; omega
          | some o => simp only [ho] at p; exact (a₂ o (use o ho)).1 p.symm
        refine ⟨e, ?_, next, ?_, ih (fun f hf => uses f (List.mem_cons_of_mem _ hf)) rest⟩
        · rw [parts', p]; unfold Fate.part; split <;> simp only [parts]
        · unfold Fate.At at at₁ ⊢
          cases ho : fate.old with
          | none => simp only [ho] at at₁ ⊢; rw [size, others' g gf]; exact at₁
          | some o =>
            obtain ⟨c, v⟩ := o
            have cf : c ≠ f := fun e => (a₂ _ (use _ ho)).1 (by rw [e])
            simp only [ho] at at₁ ⊢
            rw [others c cf, others' c cf, others' g gf, others g gf, size]; exact at₁
  refine ⟨row uses mk.row, fun p pw e hp => ?_, fun rw' e => ?_, fun n lt nf np out => ?_, ?_, mk.nodup, paired' mk.paired,
    fun n lt => by rw [parts', parts]; exact mk.parts n (by rw [← size]; exact lt)⟩
  · have pf : p ≠ f := fun h => a₁ p e (by rw [h])
    rw [others p pf] at hp; rw [others' p pf]; exact mk.before p pw e hp
  · rw [at_ fw hf] at e; cases e
    exact at' _ (mk.up fw hf)
  · rw [others' n nf, others n nf]
    exact mk.others n (by rw [← size]; exact lt) nf np fun fate hf c v ho => by rw [← parts, ← parts]; exact out fate hf c v ho
  · rw [size, size']; exact mk.size

theorem again_uses (olds : List Old) : ∀ fate ∈ olds.map again, ∀ o, fate.old = some o → o ∈ olds := fun fate hf o ho => by
  obtain ⟨⟨c, v⟩, here, rfl⟩ := List.mem_map.1 hf
  cases ho; exact here

section
variable {W : Type}

/-- All children of a fiber are copied. -/
theorem cloneAll_gives {f : Nat} {s : Store W} {w : FiberNode} (hw : s.fibers[f]? = some w) {olds : List Old} (line : Line w.child olds) (b : Before s.fibers f none olds) :
    ∃ fs' gs first, Gives (bailoutOnAlreadyFinishedWork.clone f s.nextFiber w.child none) s () (s.put fs') ∧ fs'[f]? = some { w with child := first } ∧
      Makes s.fibers (fs'.modify f ({ · with child := w.child })) f s.entangledRenderLanes none (olds.map again) [] first gs := by
  have length := b.length
  cases olds with
  | nil =>
    have e : w.child = none := line
    refine ⟨s.fibers, [], none, by rw [e]; cases s.nextFiber <;> rfl, by rw [hw, ← e], .nil b (by simp) (fun v hv => ?_) fun n ne => (modify_at f _ _).2.2 n ne⟩
    rw [hw] at hv; cases hv
    exact (modify_at f _ _).2.1 w hw
  | cons o olds =>
    obtain ⟨c, v⟩ := o
    obtain ⟨e, line⟩ := line
    have hv := b.old _ List.mem_cons_self
    obtain ⟨g, fs₁, run, gf, st⟩ := copy_gives (prev := none) b List.mem_cons_self
    have mem : ∀ o, (again (c, v)).old = some o → o ∈ (c, v) :: olds := fun o h => by cases h; exact List.mem_cons_self
    have ne : ∀ o ∈ olds, (again (c, v)).old ≠ some o := fun o ho e => by
      cases e
      have := b.apart.2.2
      rw [List.map_cons, List.nodup_cons] at this
      exact this.1 (List.mem_map_of_mem (f := fun o : Old => partOf s.fibers o.1) ho)
    have next := b.next st mem (List.sublist_cons_self _ _) ne
    change Step s.fibers (unlink (some g) (fs₁.modify g ({ · with return_ := some f }))) f s.entangledRenderLanes none (again (c, v)) [] g at st
    change Before (unlink (some g) (fs₁.modify g ({ · with return_ := some f }))) f (some g) olds at next
    have hf₁ := st.up w hw
    -- the first one is the child of `f` from now on
    have swap : ∀ (x : Option Nat) (fs : Array FiberNode), unlink (some g) (fs.modify f ({ · with child := x })) = (unlink (some g) fs).modify f ({ · with child := x }) := fun x fs => by
      refine Array.ext_getElem? fun n => ?_
      obtain ⟨-, u₁, u₂⟩ := unlink_at (some g) (fs.modify f ({ · with child := x }))
      obtain ⟨-, u₃, u₄⟩ := unlink_at (some g) fs
      obtain ⟨-, m₁, m₂⟩ := modify_at f ({ · with child := x }) fs
      obtain ⟨-, m₃, m₄⟩ := modify_at f ({ · with child := x }) (unlink (some g) fs)
      by_cases eg : n = g
      · subst eg
        rw [m₄ n gf]
        cases h : fs[n]? with
        | none => rw [unlink, Array.getElem?_modify, ite_eq_left rfl, m₂ n gf, h, unlink, Array.getElem?_modify, ite_eq_left rfl, h]
        | some w => rw [u₁ n w rfl (by rw [m₂ n gf, h]), u₃ n w rfl h]
      · have gn : some g ≠ some n := fun e => eg (Option.some.inj e).symm
        rw [u₂ n gn]
        by_cases ef : n = f
        · subst ef
          cases h : fs[n]? with
          | none => rw [Array.getElem?_modify, ite_eq_left rfl, h, Array.getElem?_modify, ite_eq_left rfl, u₄ n gn, h]
          | some w => rw [m₁ w h, m₃ w (by rw [u₄ n gn, h])]
        · rw [m₂ n ef, m₄ n ef, u₄ n gn]
    obtain ⟨fs', gs, first, run', mk⟩ := clone_gives f olds (s.fibers.size - 1) v.sibling g (s.put ((fs₁.modify g ({ · with return_ := some f })).modify f ({ · with child := some g }))) line
      (by rw [put_fibers, swap]; exact next.around fun _ => rfl) (by simp only [List.length_cons] at length; omega)
    rw [put_fibers, swap] at mk
    have back := Makes.around (h := fun w' => { w' with child := w.child }) (fun _ => rfl) (next.around (h := fun w' => { w' with child := some g }) fun _ => rfl) (again_uses olds) mk
    have undo : ((unlink (some g) (fs₁.modify g ({ · with return_ := some f }))).modify f ({ · with child := some g })).modify f ({ · with child := w.child }) = unlink (some g)
      (fs₁.modify g ({ · with return_ := some f })) := by
      refine Array.ext_getElem? fun n => ?_
      by_cases ef : n = f
      · subst ef
        rw [(modify_at n _ _).2.1 _ ((modify_at n _ _).2.1 _ hf₁), hf₁]; rfl
      · rw [(modify_at f _ _).2.2 n ef, (modify_at f _ _).2.2 n ef]
    rw [undo] at back
    refine ⟨fs', g :: gs, some g, ?_, ?_, .cons b st mem (List.sublist_cons_self _ _) ne (again_uses olds) back⟩
    · unfold Gives at *
      have room : s.nextFiber = (s.fibers.size - 1) + 1 := by have := lt_of_some hw; show s.fibers.size = _; omega
      rw [room, e, bailoutOnAlreadyFinishedWork.clone, run_bind, run_read hv]
      simp only
      rw [run_bind, run]
      exact run'
    · have := mk.up _ ((modify_at f _ _).2.1 _ hf₁)
      rw [this]; rfl

end

/-! ## An example -/

/-- A component (3) that is skipped, and its alternate (0) with two elements in it. The first one has an alternate already, and a flag of the render before. -/
private def skips : Store Unit := { page := (), fibers := #[{ child := some 1, alternate := some 3 }, { tag := 5, return_ := some 0, sibling := some 2, alternate := some 4, flags := 2, lanes := 8 },
  { tag := 5, return_ := some 0, index := 1 }, { child := some 1, alternate := some 0 }, { tag := 5, alternate := some 1 }] }

-- It has the elements 4 and 5 then, and no flag.
#guard match (bailoutOnAlreadyFinishedWork.clone 3 9 (some 1) none).run.run skips with
  | some (.ok _, s) => s.fibers.toList.map (fun w => (w.child, w.sibling, w.return_, w.alternate, w.flags, w.lanes)) ==
      [(some 1, none, none, some 3, 0, 0), (none, some 2, some 0, some 4, 2, 8), (none, none, some 0, some 5, 0, 0), (some 4, none, none, some 0, 0, 0), (none, some 5, some 3, some 1, 0, 8),
       (none, none, some 3, some 2, 0, 0)]
  | _ => false

end ReactDom.Client.Tree
