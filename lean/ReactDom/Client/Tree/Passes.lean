import ReactDom.Client.Commit
import ReactDom.Client.Tree.Rows
import ReactDom.Client.Tree.Runs

/-!
# In which order a commit comes to the fibers

A commit goes through the fibers several times (`Client/Commit.lean`), and each time it follows their pointers with the function `through`. Here is what that comes to when the fibers stand for a row
(`Rows.lean`):

- **`through_each`**: a recursion over the row. That's for a proof by induction.
- **`through_turns`**: a list of turns, one after the other. Each fiber has a turn before those that are in it, and one behind them.
- **`layout_is`** and **`passiveMount_is`**: in the phases that run the effects of `useLayoutEffect` and `useEffect`, a fiber has one turn. **Children come before their parents** (`order_inside`), but
  for a fragment (7) in the layout phase, and no fiber has its turn twice (`order_perm`). A phase doesn't go into a fiber in which nothing has one of its flags (`Row.down`).
- **`deletion_is`** and **`gone_is`**: in what goes, **parents come before their children**. `turns_into` and `turns_out` say which turn comes when.

While a commit is at work, a page can't change any fiber but for its lanes, since all that it asks for waits for the next render, and React itself only writes down what comes of a ref. That's what
`Calmly J x` says of a program `x`. The theorems want it for what happens at a single fiber. `J` is what else holds in a commit, such as what is in `executionContext`. So whoever knows what happens at
one component has it for the whole tree.

`Calmly` is for what runs between two renders: an effect or a ref in a commit, a handler, and a click that a script makes. Nothing in which React renders is like that, such as `flushSync` outside of a
render, or a click by a person: behind its handlers all microtasks run, and with them the render that they have asked for.
-/

namespace ReactDom.Client.Tree

section
variable {W α β : Type}

variable {I : Store W → Prop}

/-! ## A pass is a recursion over the tree -/

/-- Goes through a row: `on` says what happens at a fiber, and gets what goes through the row in it. -/
def Row.each (on : Nat → React W Unit → React W Unit) : Row → React W Unit
  | .nil => return
  | .node f inside behind => do
    on f (inside.each on)
    behind.each on

/-- **A pass of a commit is a recursion over the tree**, as long as the tree stands. What the pass does at a fiber has to keep `I`, whatever it gets for the fibers in this one. -/
theorem through_each {on : Nat → React W Unit → React W Unit} : ∀ (r : Row), (∀ s, I s → Stands s.fibers r) → (∀ f ∈ r.all, ∀ x, Keeps I x → Keeps I (on f x)) →
    (∀ f ∈ r.all, ∀ x y, Keeps I x → Agree I x y → Agree I (on f x) (on f y)) →
    (∀ room, 2 * r.all.length ≤ room → Agree I (through.siblings on room r.first) (r.each on)) ∧ Keeps I (r.each on)
  | .nil, _, _, _ => ⟨fun room _ => by rw [Row.first, through.siblings]; exact .refl _, .pure _⟩
  | .node f inside behind, stands, keeps, same => by
    have inl : ∀ g ∈ inside.all, g ∈ (Row.node f inside behind).all := fun g h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have inr : ∀ g ∈ behind.all, g ∈ (Row.node f inside behind).all := fun g h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    obtain ⟨a₁, k₁⟩ := through_each inside (fun s i => (stands s i).2.1) (fun g h => keeps g (inl g h)) fun g h => same g (inl g h)
    obtain ⟨a₂, k₂⟩ := through_each behind (fun s i => (stands s i).2.2) (fun g h => keeps g (inr g h)) fun g h => same g (inr g h)
    have here := keeps f List.mem_cons_self _ k₁
    refine ⟨fun room enough => ?_, here.bind fun _ => k₂⟩
    have size : (Row.node f inside behind).all.length = inside.all.length + behind.all.length + 1 := by simp [Row.all]
    rw [size] at enough
    obtain ⟨room, rfl⟩ : ∃ k, room = k + 2 := ⟨room - 2, by omega⟩
    rw [Row.first, through.siblings]
    refine .bind (g := fun _ => do through.siblings on (room + 1) (← read f).sibling) (g' := fun _ => behind.each on) ?_ ?_ fun _ s i => ?_
    · intro s i
      obtain ⟨⟨w, hw, child, -⟩, -, -⟩ := stands s i
      rw [through, run_bind, run_read hw]
      simp only
      rw [child]
      exact (same f List.mem_cons_self _ _ k₁ (a₁ room (by omega)).symm s i).symm
    · intro s r s' i e
      obtain ⟨⟨w, hw, child, -⟩, -, -⟩ := stands s i
      rw [through, run_bind, run_read hw] at e
      simp only at e
      rw [child] at e
      exact here s r s' i ((same f List.mem_cons_self _ _ k₁ (a₁ room (by omega)).symm s i).trans e)
    · obtain ⟨⟨w, hw, -, sibling⟩, -, -⟩ := stands s i
      rw [run_bind, run_read hw]
      simp only
      rw [sibling]
      exact a₂ _ (by omega) s i

/-- The same for one fiber and all that is in it -/
theorem through_node {on : Nat → React W Unit → React W Unit} {f : Nat} {inside : Row} (stands : ∀ s, I s → Stands s.fibers inside ∧ ∃ w, s.fibers[f]? = some w ∧ w.child = inside.first)
    (keeps : ∀ g ∈ inside.all, ∀ x, Keeps I x → Keeps I (on g x)) (same : ∀ g ∈ f :: inside.all, ∀ x y, Keeps I x → Agree I x y → Agree I (on g x) (on g y))
    {room : Nat} (enough : 2 * inside.all.length < room) : Agree I (through on room f) (on f (inside.each on)) := fun s i => by
  obtain ⟨room, rfl⟩ : ∃ k, room = k + 1 := ⟨room - 1, by omega⟩
  obtain ⟨-, w, hw, child⟩ := stands s i
  obtain ⟨a, k⟩ := through_each inside (fun s i => (stands s i).1) keeps fun g h => same g (List.mem_cons_of_mem _ h)
  rw [through, run_bind, run_read hw]
  simp only
  rw [child]
  exact (same f List.mem_cons_self _ _ k (a room (by omega)).symm s i).symm

/-! ## The order of a pass -/

/-- The turns of a fiber in a pass: one before those that are in it, and one behind them -/
inductive Turn where
  | into (f : Nat)
  | out (f : Nat)
deriving DecidableEq, Repr

/-- What is done in a turn -/
def Turn.act (into out : Nat → React W Unit) : Turn → React W Unit
  | .into f => into f
  | .out f => out f

/-- All turns, as they come -/
def Row.turns : Row → List Turn
  | .nil => []
  | .node f inside behind => .into f :: (inside.turns ++ .out f :: behind.turns)

/-- The part of a row that a pass comes to. `deep` says into which fibers it goes. -/
def Row.down (deep : Nat → Bool) : Row → Row
  | .nil => .nil
  | .node f inside behind => .node f (if deep f then inside.down deep else .nil) (behind.down deep)

/-- Each fiber once: those with `first` before the fibers that are in them, and the others behind them -/
def Row.order (first : Nat → Bool) : Row → List Nat
  | .nil => []
  | .node f inside behind => if first f then f :: (inside.order first ++ behind.order first) else inside.order first ++ f :: behind.order first

/-- Each fiber behind all that are in it. So children come before their parents. -/
abbrev Row.outward (r : Row) : List Nat := r.order fun _ => false

/-- What happens at a fiber in such a pass: something before the fibers in it, these when the pass goes into it at all, and something behind them -/
def around (into out : React W Unit) (isDeep : Bool) (below : React W Unit) : React W Unit := do
  into
  if isDeep then below
  out

theorem Keeps.around {into out below : React W Unit} {isDeep : Bool} (h : Keeps I into) (h' : Keeps I out) (k : Keeps I below) : Keeps I (Tree.around into out isDeep below) :=
by
  refine .bind h fun _ => ?_
  cases isDeep
  · exact h'
  · exact .bind k fun _ => h'

theorem Agree.around {into out x y : React W Unit} {isDeep : Bool} (h : Keeps I into) (k : Keeps I x) (same : Agree I x y) : Agree I (Tree.around into out isDeep x) (Tree.around into out isDeep y) :=
by
  refine .bind (.refl _) h fun _ => ?_
  cases isDeep
  · exact .refl _
  · exact .bind same k fun _ => .refl _

theorem each_turns {on : Nat → React W Unit → React W Unit} {into out : Nat → React W Unit} {deep : Nat → Bool} : ∀ {r : Row}, (∀ f ∈ r.all, Keeps I (into f) ∧ Keeps I (out f)) →
    (∀ f ∈ r.all, ∀ x, Keeps I x → Agree I (on f x) (around (into f) (out f) (deep f) x)) →
    Agree I (r.each on) ((r.down deep).turns.forM (Turn.act into out)) ∧ Keeps I ((r.down deep).turns.forM (Turn.act into out))
  | .nil, _, _ => ⟨.refl _, .pure _⟩
  | .node f inside behind, keeps, is => by
    obtain ⟨a₁, k₁⟩ := each_turns (r := inside) (fun g h => keeps g (List.mem_cons_of_mem _ (List.mem_append_left _ h))) fun g h => is g (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    obtain ⟨a₂, k₂⟩ := each_turns (r := behind) (fun g h => keeps g (List.mem_cons_of_mem _ (List.mem_append_right _ h))) fun g h => is g (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    obtain ⟨k, k'⟩ := keeps f List.mem_cons_self
    have a := is f List.mem_cons_self _ (a₁.symm.keeps k₁)
    have at_ : ((Row.node f inside behind).down deep).turns.forM (Turn.act into out) =
        (around (into f) (out f) (deep f) ((inside.down deep).turns.forM (Turn.act into out)) >>= fun _ => (behind.down deep).turns.forM (Turn.act into out)) := by
      simp only [Row.down, Row.turns, forM_cons, forM_append, Turn.act, around, bind_assoc]
      refine bind_congr fun _ => ?_
      cases deep f
      · rfl
      · simp only [ite_true, bind_assoc]
    rw [at_]
    exact ⟨.bind (a.trans (.around k (a₁.symm.keeps k₁) a₁)) (a.symm.keeps (.around k k' (a₁.symm.keeps k₁))) fun _ => a₂, .bind (.around k k' k₁) fun _ => k₂⟩

theorem Agree.around_both {into into' out out' x : React W Unit} {isDeep : Bool} (h : Agree I into into') (k : Keeps I into) (h' : Agree I out out') (kx : Keeps I x) :
    Agree I (Tree.around into out isDeep x) (Tree.around into' out' isDeep x) := by
  refine .bind h k fun _ => ?_
  cases isDeep
  · exact h'
  · exact .bind (.refl _) kx fun _ => h'

/-- **The turns of a pass, one after the other.** `into` and `out` are what happens at a fiber before and behind those in it, and `deep` says whether the pass goes into it. -/
theorem through_turns {on : Nat → React W Unit → React W Unit} {into out : Nat → React W Unit} {deep : Nat → Bool} {r : Row} (stands : ∀ s, I s → Stands s.fibers r)
    (keeps : ∀ f ∈ r.all, Keeps I (into f) ∧ Keeps I (out f)) (is : ∀ f ∈ r.all, ∀ x, Keeps I x → Agree I (on f x) (around (into f) (out f) (deep f) x)) {room : Nat}
    (enough : 2 * r.all.length ≤ room) : Agree I (through.siblings on room r.first) ((r.down deep).turns.forM (Turn.act into out)) :=
  ((through_each (on := on) r stands (fun f hf x k => (is f hf x k).symm.keeps (.around (keeps f hf).1 (keeps f hf).2 k)) fun f hf x y k same =>
    (is f hf x k).trans ((Agree.around (keeps f hf).1 k same).trans (is f hf y (same.keeps k)).symm)).1 room enough).trans (each_turns keeps is).1

/-- The same for one fiber with all that is in it -/
theorem through_turn {on : Nat → React W Unit → React W Unit} {into out : Nat → React W Unit} {deep : Nat → Bool} {f : Nat} {inside : Row} (stands : ∀ s, I s → Stands s.fibers (.node f inside .nil))
    (keeps : ∀ g ∈ f :: inside.all, Keeps I (into g) ∧ Keeps I (out g)) (is : ∀ g ∈ f :: inside.all, ∀ x, Keeps I x → Agree I (on g x) (around (into g) (out g) (deep g) x)) {room : Nat}
    (enough : 2 * inside.all.length < room) : Agree I (through on room f) (((Row.node f inside .nil).down deep).turns.forM (Turn.act into out)) := by
  have all : (Row.node f inside .nil).all = f :: inside.all := by simp [Row.all]
  have h := (each_turns (on := on) (r := .node f inside .nil) (by rw [all]; exact keeps) (by rw [all]; exact is)).1
  refine .trans ?_ h
  rw [Row.each, Row.each, show (fun _ : Unit => (return : React W Unit)) = pure from rfl, bind_pure]
  exact through_node (fun s i => ⟨(stands s i).2.1, (stands s i).1.imp fun _ h => ⟨h.1, h.2.1⟩⟩)
    (fun g hg x k => (is g (List.mem_cons_of_mem _ hg) x k).symm.keeps (.around (keeps g (List.mem_cons_of_mem _ hg)).1 (keeps g (List.mem_cons_of_mem _ hg)).2 k))
    (fun g hg x y k same => (is g hg x k).trans ((Agree.around (keeps g hg).1 k same).trans (is g hg y (same.keeps k)).symm)) enough

/-- When each fiber has something to do in one of its turns only, that's the order. -/
theorem turns_order (own : Nat → React W Unit) (first : Nat → Bool) : ∀ r : Row,
    r.turns.forM (Turn.act (fun f => if first f then own f else return) fun f => if first f then return else own f) = (r.order first).forM own
  | .nil => rfl
  | .node f inside behind => by
    have h₁ := turns_order own first inside
    have h₂ := turns_order own first behind
    simp only [Row.turns, Row.order, forM_cons, forM_append, Turn.act, h₁, h₂]
    split <;> simp only [forM_cons, forM_append, pure_bind]

end

theorem order_node (first : Nat → Bool) (f : Nat) (inside behind : Row) : (Row.node f inside behind).order first =
    if first f then f :: (inside.order first ++ behind.order first) else inside.order first ++ f :: behind.order first := rfl

/-! ### What comes before what -/

/-- Each fiber of the row has one turn. -/
theorem order_perm (first : Nat → Bool) : ∀ r : Row, (r.order first).Perm r.all
  | .nil => .nil
  | .node f inside behind => by
    have h₁ := order_perm first inside
    have h₂ := order_perm first behind
    rw [order_node, Row.all]
    split
    · exact (h₁.append h₂).cons f
    · exact List.perm_middle.trans ((h₁.append h₂).cons f)

theorem order_congr {first first' : Nat → Bool} : ∀ {r : Row}, (∀ f ∈ r.all, first f = first' f) → r.order first = r.order first'
  | .nil, _ => rfl
  | .node f inside behind, h => by
    rw [order_node, order_node, h f List.mem_cons_self, order_congr fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_left _ hg)),
      order_congr fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_right _ hg))]

/-- The first turns come from the outside to the inside. -/
theorem turns_into : ∀ r : Row, r.turns.filterMap (fun t => match t with | .into f => some f | .out _ => none) = r.all
  | .nil => rfl
  | .node f inside behind => by simp [Row.turns, Row.all, turns_into inside, turns_into behind]

/-- And the last ones from the inside to the outside. -/
theorem turns_out : ∀ r : Row, r.turns.filterMap (fun t => match t with | .into _ => none | .out f => some f) = r.outward
  | .nil => rfl
  | .node f inside behind => by simp [Row.turns, order_node, turns_out inside, turns_out behind]

/-- A pass comes only to fibers of the row, and in the same order. -/
theorem down_all (deep : Nat → Bool) : ∀ r : Row, (r.down deep).all.Sublist r.all
  | .nil => .refl _
  | .node f inside behind => by
    unfold Row.down Row.all
    refine .cons_cons f (.append ?_ (down_all deep behind))
    split
    · exact down_all deep inside
    · exact List.nil_sublist _

/-- **Children come before their parents:** in such a pass the turns of all fibers in `f` come one after the other, and then that of `f`, or the other way round when `f` is one of the `first`. -/
theorem order_inside (first : Nat → Bool) {f : Nat} : ∀ {r : Row}, f ∈ r.all → ∃ before after, r.order first =
    before ++ (if first f then f :: (r.insideOf f).order first else (r.insideOf f).order first ++ [f]) ++ after
  | .node g inside behind, h => by
    rw [insideOf_node, order_node]
    by_cases e : g = f
    · subst e
      refine ⟨[], behind.order first, ?_⟩
      rw [ite_eq_left rfl]
      split <;> simp
    · rw [ite_eq_right e]
      by_cases hi : f ∈ inside.all
      · obtain ⟨before, after, e⟩ := order_inside first hi
        rw [ite_eq_left hi, e]
        by_cases isFirst : first g
        · exact ⟨g :: before, after ++ behind.order first, by simp [isFirst]⟩
        · exact ⟨before, after ++ g :: behind.order first, by simp [isFirst]⟩
      · have hb : f ∈ behind.all := by
          rcases List.mem_cons.1 h with e' | h
          · exact absurd e'.symm e
          · exact (List.mem_append.1 h).resolve_left hi
        obtain ⟨before, after, e⟩ := order_inside first hb
        rw [ite_eq_right hi, e]
        by_cases isFirst : first g
        · exact ⟨g :: (inside.order first ++ before), after, by simp [isFirst]⟩
        · exact ⟨inside.order first ++ g :: before, after, by simp [isFirst]⟩

/-- Each fiber has a place in the store. So a row isn't longer than that, and the room that React's functions get here is enough. -/
theorem Stands.length {fs : Array FiberNode} {r : Row} (st : Stands fs r) (nodup : r.all.Nodup) : r.all.length ≤ fs.size := by
  have := nodup.length_le_of_subset (l₂ := List.range fs.size) fun f hf => List.mem_range.2 ((st.here f hf).elim fun _ h => lt_of_some h)
  simpa using this

/-! ## The phases behind the changes of the DOM -/

/-- Every fiber is as it was, but for its lanes and what a ref leaves there, and there are no others. -/
structure AsWas (fs fs' : Array FiberNode) : Prop where
  size : fs'.size = fs.size
  same : ∀ (f : Nat) (w : FiberNode), fs[f]? = some w → ∃ w', fs'[f]? = some w' ∧ Settled w w'

theorem AsWas.refl (fs : Array FiberNode) : AsWas fs fs := ⟨rfl, fun _ w h => ⟨w, h, settled_leaves.refl w⟩⟩
theorem AsWas.trans {fs fs' fs'' : Array FiberNode} (h : AsWas fs fs') (h' : AsWas fs' fs'') : AsWas fs fs'' := ⟨h'.size.trans h.size, fun f w hw => by
  obtain ⟨w', hw', c⟩ := h.same f w hw
  obtain ⟨w'', hw'', c'⟩ := h'.same f w' hw'
  exact ⟨w'', hw'', settled_leaves.trans c c'⟩⟩

/-- The same as an equation, for a proof that goes through a function of React line by line -/
theorem asWas_iff {fs fs' : Array FiberNode} : AsWas fs fs' ↔ fs'.map FiberNode.still = fs.map FiberNode.still := by
  constructor
  · intro h
    apply Array.ext_getElem?
    intro f
    rw [Array.getElem?_map, Array.getElem?_map]
    cases hw : fs[f]? with
    | none => rw [show fs'[f]? = none by have := h.size; grind]
    | some w =>
      obtain ⟨w', hw', c, node⟩ := h.same f w hw
      rw [hw', Option.map_some, Option.map_some, c]
      by_cases t : w.tag = 7
      · simp only [FiberNode.still, t, ite_true]
      · simp only [FiberNode.still, t, ite_false, node t]
  · intro h
    have at_ : ∀ f, (fs'[f]?).map FiberNode.still = (fs[f]?).map FiberNode.still := fun f => by rw [← Array.getElem?_map, ← Array.getElem?_map, h]
    refine ⟨by simpa using congrArg Array.size h, fun f w hw => ?_⟩
    have := at_ f
    rw [hw] at this
    cases hw' : fs'[f]? with
    | none => rw [hw'] at this; cases this
    | some w' =>
      rw [hw'] at this
      refine ⟨w', rfl, ?_⟩
      cases w; cases w'
      simp only [Option.map_some, FiberNode.still, Option.some.injEq, FiberNode.mk.injEq] at this
      simp only [Settled, FiberNode.mk.injEq]
      refine ⟨by simp_all, fun t => ?_⟩
      have tag := this.1
      have node := this.2.2.2.2.1
      rw [ite_eq_right (by rw [tag]; exact t), ite_eq_right t] at node
      exact node

/-- So it's enough that only the lanes are others. -/
theorem asWas_of_lanes {fs fs' : Array FiberNode} (h : fs'.map (fun w => { w with lanes := 0, childLanes := 0 }) = fs.map fun w => { w with lanes := 0, childLanes := 0 }) : AsWas fs fs' := by
  have h := congrArg (·.map FiberNode.still) h
  simp only [Array.map_map] at h
  exact asWas_iff.2 h

theorem AsWas.stands {fs fs' : Array FiberNode} (h : AsWas fs fs') {r : Row} (st : Stands fs r) : Stands fs' r := st.keep fun f _ w hw => by
  obtain ⟨w', hw', c⟩ := h.same f w hw
  have := settled_leaves.links c
  simp only [FiberNode.links, Prod.mk.injEq] at this
  exact ⟨w', hw', this.1, this.2.1⟩

theorem AsWas.alternates {fs fs' : Array FiberNode} (h : AsWas fs fs') (f : Nat) : alternateOf fs' f = alternateOf fs f := by
  cases hw : fs[f]? with
  | none =>
    have : fs'[f]? = none := by have := h.size; grind
    simp [alternateOf, hw, this]
  | some w =>
    obtain ⟨w', hw', c⟩ := h.same f w hw
    have := settled_leaves.links c
    simp only [FiberNode.links, Prod.mk.injEq] at this
    rw [alternateOf_some hw, alternateOf_some hw', this.2.2.2]

section
variable {W α β : Type} {J : Store W → Prop}

/-- As long as `J` holds, `x` leaves it so, and all fibers as they are, but for their lanes and what a ref leaves there. That's all that a page can do between two renders, since what it asks for has
to wait. It isn't so for a program in which React renders. -/
def Calmly (J : Store W → Prop) (x : React W α) : Prop := ∀ s r s', J s → x.run.run s = some (r, s') → J s' ∧ AsWas s.fibers s'.fibers

theorem Calmly.keeps {x : React W α} (h : Calmly J x) (fs : Array FiberNode) : Keeps (fun s => J s ∧ AsWas fs s.fibers) x := fun s r s' i e =>
  have h := h s r s' i.1 e
  ⟨h.1, i.2.trans h.2⟩

theorem Calmly.of_keeps {x : React W α} (h : ∀ fs, Keeps (fun s => J s ∧ AsWas fs s.fibers) x) : Calmly J x := fun s r s' j e => h s.fibers s r s' ⟨j, .refl _⟩ e

theorem Calmly.pure (a : α) : Calmly J (pure a : React W α) := .of_keeps fun _ => .pure a
theorem Calmly.bind {x : React W α} {g : α → React W β} (h : Calmly J x) (h' : ∀ a, Calmly J (g a)) : Calmly J (x >>= g) := .of_keeps fun fs => .bind (h.keeps fs) fun a => (h' a).keeps fs
theorem Calmly.forM {x : α → React W Unit} {as : List α} (h : ∀ a ∈ as, Calmly J (x a)) : Calmly J (as.forM x) := .of_keeps fun fs => .forM fun a ha => (h a ha).keeps fs

/-- What is read later is the same, when `g` doesn't look at what can have changed. -/
theorem Agree.read {fs : Array FiberNode} {f : Nat} {w : FiberNode} (hw : fs[f]? = some w) {g : FiberNode → React W α}
    (same : ∀ l c r n, (w.tag ≠ 7 → n = w.stateNode) → g { w with lanes := l, childLanes := c, refCleanup := r, stateNode := n } = g w) :
    Agree (fun s : Store W => J s ∧ AsWas fs s.fibers) (do g (← Client.read f)) (g w) := fun s i => by
  obtain ⟨w', hw', c, node⟩ := i.2.same f w hw
  rw [run_bind, run_read hw']
  simp only
  rw [c, same _ _ _ _ node]

/-- Whether a pass goes into a fiber: whether something in it has one of these flags -/
def goesIn (fs : Array FiberNode) (mask f : Nat) : Bool := ((fs[f]?).map fun w => overlaps w.subtreeFlags mask).getD false
def hasTag (fs : Array FiberNode) (tag f : Nat) : Bool := ((fs[f]?).map (·.tag == tag)).getD false

/-- A pass in which each fiber has one turn. `isFirst` says which ones have it before those in them. -/
theorem through_order {on : Nat → React W Unit → React W Unit} {s : Store W} (j : J s) {f : Nat} {inside : Row} (stands : Stands s.fibers (.node f inside .nil)) {deep isFirst : Nat → Bool}
    (calm : ∀ g ∈ f :: inside.all, Calmly J (on g (return)))
    (is : ∀ g ∈ f :: inside.all, ∀ w, s.fibers[g]? = some w → ∀ x, Keeps (fun t => J t ∧ AsWas s.fibers t.fibers) x → Agree (fun t => J t ∧ AsWas s.fibers t.fibers) (on g x)
      (around (if isFirst g then on g (return) else return) (if isFirst g then return else on g (return)) (deep g) x))
    {room : Nat} (enough : 2 * inside.all.length < room) :
    (through on room f).run.run s = ((((Row.node f inside .nil).down deep).order isFirst).forM fun g => on g (return)).run.run s := by
  rw [← turns_order]
  refine through_turn (I := fun t => J t ∧ AsWas s.fibers t.fibers) (fun t i => i.2.stands stands) (fun g hg => ?_) (fun g hg x k => ?_) enough s ⟨j, .refl _⟩
  · constructor <;> split <;> first | exact (calm g hg).keeps _ | exact .pure _
  · obtain ⟨w, hw⟩ := stands.here g (by simpa [Row.all] using hg)
    exact is g hg w hw x k

/-- What a pass does at a fiber, when that is a program `body` that looks at the fiber first: it's enough that `body` is something around `below`, or something behind it. -/
theorem own_turn {on : Nat → React W Unit → React W Unit} {body : FiberNode → React W Unit → React W Unit} {fs : Array FiberNode} {g : Nat} {w : FiberNode} (hw : fs[g]? = some w)
    (reads : on g = fun x => do body (← Client.read g) x) (same : ∀ l c r n x, body { w with lanes := l, childLanes := c, refCleanup := r, stateNode := n } x = body w x)
    (calm : Calmly J (on g (return)))
    {isFirst isDeep : Bool} (is : ∀ x, body w x = around (if isFirst then body w (return) else return) (if isFirst then return else body w (return)) isDeep x)
    {x : React W Unit} (k : Keeps (fun t => J t ∧ AsWas fs t.fibers) x) :
    Agree (fun t => J t ∧ AsWas fs t.fibers) (on g x) (around (if isFirst then on g (return) else return) (if isFirst then return else on g (return)) isDeep x) := by
  have at_ : ∀ y : React W Unit, Agree (fun t => J t ∧ AsWas fs t.fibers) (on g y) (body w y) := fun y => by
    rw [reads]; exact .read hw (g := fun w => body w y) fun l c r n _ => same l c r n y
  refine (at_ x).trans ?_
  rw [is x]
  cases isFirst
  · exact .around_both (.refl _) (.pure _) (at_ _).symm k
  · exact .around_both (at_ _).symm ((at_ _).keeps (calm.keeps fs)) (.refl _) k

/-- **The layout phase** comes to each fiber behind all that are in it, and only to a fragment before them. `commitLayoutEffectOnFiber P g (return)` is what it does at the fiber `g` itself. What is
hidden isn't said here (22, #46). -/
theorem layout_is (P : Page W) {s : Store W} (j : J s) {f : Nat} {inside : Row} (stands : Stands s.fibers (.node f inside .nil))
    (shown : ∀ g ∈ f :: inside.all, ∀ w, s.fibers[g]? = some w → w.tag ≠ 22) (calm : ∀ g ∈ f :: inside.all, Calmly J (commitLayoutEffectOnFiber P g (return)))
    {room : Nat} (enough : 2 * inside.all.length < room) :
    (commitLayoutEffects P room f).run.run s = ((((Row.node f inside .nil).down (goesIn s.fibers 8772)).order (hasTag s.fibers 7)).forM fun g => commitLayoutEffectOnFiber P g (return)).run.run s := by
  refine through_order j stands calm (fun g hg w hw x k => own_turn hw rfl (fun _ _ _ _ _ => rfl) (calm g hg) (fun x => ?_) k) enough
  have no := shown g hg w hw
  simp only [goesIn, hasTag, hw, Option.map_some, Option.getD_some]
  cases overlaps w.subtreeFlags 8772 <;> split <;> simp_all [around] <;> split <;> simp

/-- **The effects of `useEffect`** run in such an order, too: those of a component behind those of all components in it. -/
theorem passiveMount_is (P : Page W) (lanes : Lanes) {s : Store W} (j : J s) {f : Nat} {inside : Row} (stands : Stands s.fibers (.node f inside .nil))
    (shown : ∀ g ∈ f :: inside.all, ∀ w, s.fibers[g]? = some w → w.tag ≠ 22) (calm : ∀ g ∈ f :: inside.all, Calmly J (commitPassiveMountOnFiber P lanes g (return)))
    {room : Nat} (enough : 2 * inside.all.length < room) :
    (commitPassiveMountEffects P lanes room f).run.run s =
      (((Row.node f inside .nil).down (goesIn s.fibers (passiveMask lanes))).outward.forM fun g => commitPassiveMountOnFiber P lanes g (return)).run.run s := by
  refine through_order j stands calm (fun g hg w hw x k => own_turn hw rfl (fun _ _ _ _ _ => rfl) (calm g hg) (fun x => ?_) k) enough
  have no := shown g hg w hw
  simp only [goesIn, hw, Option.map_some, Option.getD_some]
  cases overlaps w.subtreeFlags (passiveMask lanes) <;> split <;> simp_all [around]

/-! ## What has gone -/

/-- What is done in the mutation phase for a fiber that goes, before those that are in it -/
def deletionInto (P : Page W) (ancestor f : Nat) : React W Unit := do
  match (← Client.read f).tag with
  | 0 | 11 | 14 | 15 =>
    commitHookEffectListUnmount P 2 f (some ancestor)
    commitHookEffectListUnmount P 4 f (some ancestor)
  | 1 | 5 | 7 => safelyDetachRef P f (some ancestor)
  | _ => return

/-- And behind them: the node of an element or a text leaves `parent`, unless it's in another one that goes. -/
def deletionOut (parent : Option Nat) (f : Nat) : React W Unit := do
  let w ← Client.read f
  if w.tag = 5 ∨ w.tag = 6 then if let some parent := parent then ask [.remove parent (← (w.stateNode : Option Nat))]

def isNode (fs : Array FiberNode) (f : Nat) : Bool := ((fs[f]?).map fun w => w.tag == 5 || w.tag == 6).getD false

/-- The turns of the fibers in a row that goes, each with the node that it's taken out of -/
def Row.leaves (isNode : Nat → Bool) : (parent : Option Nat) → Row → List (Turn × Option Nat)
  | _, .nil => []
  | parent, .node f inside behind => (.into f, parent) :: (inside.leaves isNode (if isNode f then none else parent) ++ (.out f, parent) :: behind.leaves isNode parent)

theorem leaves_turns (isNode : Nat → Bool) : ∀ (parent : Option Nat) (r : Row), (r.leaves isNode parent).map (·.1) = r.turns
  | _, .nil => rfl
  | parent, .node f inside behind => by simp [Row.leaves, Row.turns, leaves_turns]

def leave (P : Page W) (ancestor : Nat) : Turn × Option Nat → React W Unit
  | (.into f, _) => deletionInto P ancestor f
  | (.out f, parent) => deletionOut parent f

/-- **What goes in the mutation phase:** a component is cleaned up before those that are in it. -/
theorem deletion_is (P : Page W) (ancestor : Nat) {fs : Array FiberNode} (asks : ∀ s ops, J s → J { s with ops := s.ops ++ ops }) : ∀ {r : Row}, Stands fs r →
    (∀ f ∈ r.all, ∀ w, fs[f]? = some w → w.tag ≠ 4 ∧ w.tag ≠ 22) → (∀ f ∈ r.all, Calmly J (deletionInto P ancestor f)) → ∀ (parent : Option Nat),
    (∀ room, 2 * r.all.length ≤ room → Agree (fun t => J t ∧ AsWas fs t.fibers) (commitDeletion.below P ancestor room parent r.first) ((r.leaves (isNode fs) parent).forM (leave P ancestor))) ∧
      Keeps (fun t => J t ∧ AsWas fs t.fibers) ((r.leaves (isNode fs) parent).forM (leave P ancestor))
  | .nil, _, _, _, parent => ⟨fun room _ => by rw [Row.first, commitDeletion.below]; exact .refl _, .pure _⟩
  | .node f inside behind, ⟨⟨w, hw, child, sibling⟩, st₁, st₂⟩, no, calm, parent => by
    have inl : ∀ g ∈ inside.all, g ∈ (Row.node f inside behind).all := fun g h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have inr : ∀ g ∈ behind.all, g ∈ (Row.node f inside behind).all := fun g h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    obtain ⟨a₁, k₁⟩ := deletion_is P ancestor asks st₁ (fun g h => no g (inl g h)) (fun g h => calm g (inl g h)) (if isNode fs f then none else parent)
    obtain ⟨a₂, k₂⟩ := deletion_is P ancestor asks st₂ (fun g h => no g (inr g h)) (fun g h => calm g (inr g h)) parent
    have k := (calm f List.mem_cons_self).keeps fs
    have into : Agree (fun t => J t ∧ AsWas fs t.fibers) (deletionInto P ancestor f) _ := .read hw fun _ _ _ _ _ => rfl
    have out : Agree (fun t => J t ∧ AsWas fs t.fibers) (deletionOut (W := W) parent f) _ := .read hw fun _ _ _ n node => by
      dsimp only
      split
      · next t => rw [node (by rcases t with t | t <;> rw [t] <;> decide)]
      · rfl
    have k' : Keeps (fun t => J t ∧ AsWas fs t.fibers) (deletionOut (W := W) parent f) := out.symm.keeps (by
      split
      · cases parent with
        | none => exact .pure _
        | some p =>
          dsimp only
          cases w.stateNode with
          | none => exact fun _ _ _ _ e => nomatch e
          | some n => exact fun t r t' i e => by cases e; exact ⟨asks _ _ i.1, i.2⟩
      · exact .pure _)
    have tags := no f List.mem_cons_self w hw
    have here : ∀ room, 2 * inside.all.length ≤ room → Agree (fun t => J t ∧ AsWas fs t.fibers) (commitDeletion P ancestor (room + 1) parent f) (do
        deletionInto P ancestor f
        (inside.leaves (isNode fs) (if isNode fs f then none else parent)).forM (leave P ancestor)
        deletionOut parent f) := fun room enough => by
      have a := a₁ room enough
      have kb := a.symm.keeps k₁
      refine .trans (.read hw (g := fun w => _) fun _ _ _ n node => ?_) (.trans ?_ (.bind into.symm (into.keeps k) fun _ => .bind a kb fun _ => out.symm))
      · dsimp only
        split <;> first | rfl | (rename_i t; rw [node (by rw [t]; decide)])
      rw [child]
      have e : isNode fs f = (w.tag == 5 || w.tag == 6) := by simp [isNode, hw]
      rw [e]
      refine .of_eq ?_
      split <;> simp_all <;> split <;> simp_all
    have size : (Row.node f inside behind).all.length = inside.all.length + behind.all.length + 1 := by simp [Row.all]
    have whole : ((Row.node f inside behind).leaves (isNode fs) parent).forM (leave P ancestor) = (do
        (do deletionInto P ancestor f
            (inside.leaves (isNode fs) (if isNode fs f then none else parent)).forM (leave P ancestor)
            deletionOut parent f)
        (behind.leaves (isNode fs) parent).forM (leave P ancestor)) := by simp only [Row.leaves, forM_cons, forM_append, leave, bind_assoc]
    rw [whole]
    have k₀ := Keeps.bind k fun _ => .bind k₁ fun _ => k'
    refine ⟨fun room enough => ?_, .bind k₀ fun _ => k₂⟩
    rw [size] at enough
    obtain ⟨room, rfl⟩ : ∃ k, room = k + 2 := ⟨room - 2, by omega⟩
    rw [Row.first, commitDeletion.below]
    have h := here room (by omega)
    refine .bind h (h.symm.keeps k₀) fun _ => .trans (.read hw (g := fun w => commitDeletion.below P ancestor (room + 1) parent w.sibling) fun _ _ _ _ _ => rfl) ?_
    rw [sibling]
    exact a₂ _ (by omega)

/-! ### In the passive phase -/

/-- `detachFiber` leaves its fiber like this, and the alternate of that, too. -/
def _root_.ReactDom.Client.FiberNode.detached (w : FiberNode) : FiberNode :=
  { w with
    alternate := none, child := none, deletions := none, sibling := none, stateNode := none, return_ := none, dependencies := [], pendingProps := .null, memoizedProps := .null, hooks := [], state :=
      .null
    hidden := none, updateQueue := none, baseUpdates := [] }

/-- From `fs` to `fs'` only these fibers and their alternates have got something else than other lanes. -/
structure Touches (l : List Nat) (fs fs' : Array FiberNode) : Prop where
  size : fs'.size = fs.size
  paired : Paired fs'
  others : ∀ (g : Nat) (w : FiberNode), fs[g]? = some w → g ∉ l → (∀ a, w.alternate = some a → a ∉ l) → ∃ w', fs'[g]? = some w' ∧ Settled w w'

theorem AsWas.touches {fs fs' : Array FiberNode} (h : AsWas fs fs') (p : Paired fs) : Touches [] fs fs' := ⟨h.size, (parts_same h.alternates).2 p, fun g w hw _ _ => h.same g w hw⟩

theorem Settled.alternate {v w : FiberNode} (h : Settled v w) : w.alternate = v.alternate := by rw [h.1]

theorem Touches.trans {l l' : List Nat} {fs fs' fs'' : Array FiberNode} (h : Touches l fs fs') (h' : Touches l' fs' fs'') : Touches (l ++ l') fs fs'' :=
  ⟨h'.size.trans h.size, h'.paired, fun g w hw out out' => by
    simp only [List.mem_append, not_or] at out out'
    obtain ⟨w', hw', c⟩ := h.others g w hw out.1 fun a ha => (out' a ha).1
    obtain ⟨w'', hw'', c'⟩ := h'.others g w' hw' out.2 fun a ha => (out' a (by rw [← c.alternate]; exact ha)).2
    exact ⟨w'', hw'', settled_leaves.trans c c'⟩⟩

/-- Another part isn't touched. -/
theorem Touches.stands {l : List Nat} {fs fs' : Array FiberNode} (h : Touches l fs fs') {r : Row} (st : Stands fs r) (out : ∀ f ∈ r.all, partOf fs f ∉ l.map (partOf fs)) (p : Paired fs) :
    Stands fs' r ∧ r.parts fs' = r.parts fs := by
  have keep : ∀ f ∈ r.all, ∀ w, fs[f]? = some w → ∃ w', fs'[f]? = some w' ∧ Settled w w' := fun f hf w hw =>
    h.others f w hw (fun m => out f hf (List.mem_map_of_mem m)) fun a ha m => out f hf (by rw [← p.other ((alternateOf_some hw).trans ha)]; exact List.mem_map_of_mem m)
  refine ⟨st.keep fun f hf w hw => ?_, List.map_congr_left fun f hf => ?_⟩
  · obtain ⟨w', hw', c⟩ := keep f hf w hw
    exact ⟨w', hw', by rw [c.1], by rw [c.1]⟩
  · obtain ⟨w, hw⟩ := st.here f hf
    obtain ⟨w', hw', c⟩ := keep f hf w hw
    unfold partOf
    rw [alternateOf_some hw, alternateOf_some hw', c.alternate]

theorem run_detach (l : List Nat) (s : Store W) : (do for g in l do write g FiberNode.detached :
    React W Unit).run.run s = some (.ok (), s.put (l.foldl (fun fs g => fs.modify g FiberNode.detached) s.fibers)) := by
  have loop : ∀ (l : List Nat) (s : Store W), (forIn l PUnit.unit (fun g _ => do write g FiberNode.detached; pure (.yield PUnit.unit)) : React W PUnit).run.run s =
      some (.ok PUnit.unit, s.put (l.foldl (fun fs g => fs.modify g FiberNode.detached) s.fibers)) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons g l ih => intro s; rw [List.forIn_cons, run_bind, run_bind, write_puts]; exact ih _
  rw [run_bind, loop]
  rfl

/-- What becomes of the two fibers of a part that has gone -/
def detach (fs : Array FiberNode) (f : Nat) : Array FiberNode := (f :: (alternateOf fs f).toList).foldl (fun fs g => fs.modify g FiberNode.detached) fs

theorem detach_at {fs : Array FiberNode} (p : Paired fs) (f g : Nat) : (detach fs f)[g]? = if g = f ∨ alternateOf fs f = some g then (fs[g]?).map FiberNode.detached else fs[g]? := by
  unfold detach
  cases ha : alternateOf fs f with
  | none => simp only [Option.toList, List.foldl, Array.getElem?_modify]; grind
  | some a =>
    have := (p f a ha).1
    simp only [Option.toList, List.foldl, Array.getElem?_modify]; grind

theorem detach_size (fs : Array FiberNode) (f : Nat) : (detach fs f).size = fs.size := by
  unfold detach
  cases alternateOf fs f <;> simp

theorem detach_touches {fs : Array FiberNode} (p : Paired fs) (f : Nat) : Touches [f] fs (detach fs f) := by
  refine ⟨detach_size fs f, fun g a h => ?_, fun g w hw out out' => ⟨w, ?_, settled_leaves.refl w⟩⟩
  · have at_ := fun g => detach_at p f g
    unfold alternateOf at h
    rw [at_] at h
    split at h
    · cases hg : fs[g]? <;> rw [hg] at h <;> cases h
    · next no =>
      have ha : alternateOf fs g = some a := h
      obtain ⟨ne, back⟩ := p g a ha
      refine ⟨ne, ?_⟩
      unfold alternateOf
      rw [at_, ite_eq_right]
      · exact back
      · rintro (rfl | h')
        · exact no (.inr back)
        · rw [(p f a h').2] at back; cases back; exact no (.inl rfl)
  · rw [detach_at p, ite_eq_right, hw]
    rintro (rfl | h)
    · exact out List.mem_cons_self
    · exact out' f ((alternateOf_some hw).symm.trans (p f g h).2) List.mem_cons_self

theorem detachFiber_gives {f : Nat} {s : Store W} {w : FiberNode} (hw : s.fibers[f]? = some w) :
    ∃ names nodes, Gives (detachFiber f) s () { s with propsOfNode := names, fiberOfNode := nodes, fibers := detach s.fibers f } := by
  have e : detach s.fibers f = (f :: w.alternate.toList).foldl (fun fs g => fs.modify g FiberNode.detached) s.fibers := by unfold detach; rw [alternateOf_some hw]
  rw [e]
  unfold detachFiber Gives
  rw [run_bind, run_read hw]
  simp only
  split
  · rw [run_bind, run_modify]
    exact ⟨_, _, run_detach _ _⟩
  · exact ⟨_, _, run_detach _ _⟩

/-- What is done in the passive phase for a fiber that has gone, before those that are in it: what the effects of a component have left behind is cleaned up. Behind them the fiber is detached. -/
def goneInto (P : Page W) (ancestor f : Nat) : React W Unit := do
  let w ← Client.read f
  if w.tag = 0 ∨ w.tag = 11 ∨ w.tag = 15 then commitHookEffectListUnmount P 8 f (some ancestor)

theorem Touches.mono {l l' : List Nat} {fs fs' : Array FiberNode} (h : Touches l fs fs') (sub : ∀ f ∈ l, f ∈ l') : Touches l' fs fs' :=
  ⟨h.size, h.paired, fun g w hw out out' => h.others g w hw (fun m => out (sub g m)) fun a ha m => out' a ha (sub a m)⟩

/-- `x` does the same as `y` from `s` on. `y` leaves `J` as it is, and touches only these fibers. -/
def Walks (J : Store W → Prop) (l : List Nat) (s : Store W) (x y : React W Unit) : Prop :=
  x.run.run s = y.run.run s ∧ ∀ r s', y.run.run s = some (r, s') → J s' ∧ Touches l s.fibers s'.fibers

theorem Walks.then {l l' : List Nat} {s : Store W} {x y x' y' : React W Unit} (h : Walks J l s x y) (h' : ∀ s', J s' → Touches l s.fibers s'.fibers → Walks J l' s' x' y') :
    Walks J (l ++ l') s (do x; x') (do y; y') := by
  unfold Walks
  rw [run_bind, run_bind, h.1]
  have post := h.2
  cases e : y.run.run s with
  | none => exact ⟨rfl, fun _ _ h => nomatch h⟩
  | some p =>
    obtain ⟨a | a, s₁⟩ := p
    · refine ⟨rfl, fun r s' h => ?_⟩
      cases h
      obtain ⟨j, t⟩ := post _ _ e
      exact ⟨j, t.mono fun _ h => List.mem_append_left _ h⟩
    · obtain ⟨j, t⟩ := post _ _ e
      obtain ⟨same, post'⟩ := h' s₁ j t
      refine ⟨same, fun r s' h => ?_⟩
      obtain ⟨j', t'⟩ := post' r s' h
      exact ⟨j', t.trans t'⟩

theorem Walks.left {l : List Nat} {s : Store W} {x x' y : React W Unit} (e : x.run.run s = x'.run.run s) (h : Walks J l s x' y) : Walks J l s x y := ⟨e.trans h.1, h.2⟩

theorem Walks.detach (free : ∀ f, Keeps J (detachFiber (W := W) f)) {f : Nat} {s : Store W} (j : J s) (p : Paired s.fibers) (here : f < s.fibers.size) : Walks J [f] s (detachFiber f)
    (detachFiber f) := by
  refine ⟨rfl, fun r s' h => ⟨free f _ _ _ j h, ?_⟩⟩
  obtain ⟨names, nodes, e⟩ := detachFiber_gives (Array.getElem?_eq_getElem here)
  rw [e] at h
  cases h
  exact detach_touches p f

/-- One fiber with all that is in it, when the row in it is done like that -/
theorem gone_node (P : Page W) (ancestor : Nat) (free : ∀ f, Keeps J (detachFiber (W := W) f)) {f : Nat} {inside : Row} {s : Store W} {w : FiberNode} (hw : s.fibers[f]? = some w)
    (child : w.child = inside.first) (j : J s) (p : Paired s.fibers) (st : Stands s.fibers inside) (nodup : (inside.parts s.fibers).Nodup) (calm : Calmly J (goneInto P ancestor f)) {room : Nat}
    (row : ∀ {t : Store W}, J t → Paired t.fibers → Stands t.fibers inside → (inside.parts t.fibers).Nodup →
      Walks J inside.all t (commitPassiveUnmountOfDeleted.siblings P ancestor room inside.first) (inside.turns.forM (Turn.act (goneInto P ancestor) detachFiber))) :
    Walks J (f :: inside.all) s (commitPassiveUnmountOfDeleted P ancestor (room + 1) f) ((Row.node f inside .nil).turns.forM (Turn.act (goneInto P ancestor) detachFiber)) := by
  have y : (Row.node f inside .nil).turns.forM (Turn.act (goneInto P ancestor) detachFiber) = (do
      goneInto P ancestor f
      (do inside.turns.forM (Turn.act (goneInto P ancestor) detachFiber); detachFiber f)) := by
    simp only [Row.turns, forM_cons, forM_append, Turn.act]
    exact bind_congr fun _ => bind_congr fun _ => bind_pure _
  have x : (commitPassiveUnmountOfDeleted P ancestor (room + 1) f).run.run s = (do
      (if w.tag = 0 ∨ w.tag = 11 ∨ w.tag = 15 then commitHookEffectListUnmount P 8 f (some ancestor) else return)
      (do commitPassiveUnmountOfDeleted.siblings P ancestor room inside.first; detachFiber f) : React W Unit).run.run s := by
    rw [commitPassiveUnmountOfDeleted, run_bind, run_read hw]
    simp only [child]
    split <;> rfl
  rw [y]
  refine .left x ?_
  have first : Walks J [] s (if w.tag = 0 ∨ w.tag = 11 ∨ w.tag = 15 then commitHookEffectListUnmount P 8 f (some ancestor) else return) (goneInto P ancestor f) := by
    refine ⟨?_, fun r s' h => ?_⟩
    · rw [goneInto, run_bind, run_read hw]
    · obtain ⟨j', as⟩ := calm s r s' j h
      exact ⟨j', as.touches p⟩
  have all := first.then (l' := inside.all ++ [f]) fun s₁ j₁ t₁ => by
    obtain ⟨st₁, parts₁⟩ := t₁.stands st (fun _ _ => by simp) p
    refine (row j₁ t₁.paired st₁ (by rw [parts₁]; exact nodup)).then fun s₂ j₂ t₂ => .detach free j₂ t₂.paired ?_
    rw [t₂.size, t₁.size]
    exact lt_of_some hw
  refine ⟨all.1, fun r s' h => ?_⟩
  obtain ⟨j', t⟩ := all.2 r s' h
  exact ⟨j', t.mono fun g m => by simpa [or_comm] using m⟩

/-- **What has gone in the passive phase:** here, too, a component is cleaned up before those that are in it. Each fiber is detached when all in it is done. -/
theorem gone_is (P : Page W) (ancestor : Nat) (free : ∀ f, Keeps J (detachFiber (W := W) f)) : ∀ {r : Row} {s : Store W}, J s → Paired s.fibers → Stands s.fibers r → (r.parts s.fibers).Nodup →
    (∀ f ∈ r.all, Calmly J (goneInto P ancestor f)) → ∀ room, 2 * r.all.length ≤ room →
    Walks J r.all s (commitPassiveUnmountOfDeleted.siblings P ancestor room r.first) (r.turns.forM (Turn.act (goneInto P ancestor) detachFiber))
  | .nil, s, j, p, _, _, _, room, _ => by
    rw [Row.first, commitPassiveUnmountOfDeleted.siblings]
    exact ⟨rfl, fun _ _ h => by cases h; exact ⟨j, (AsWas.refl _).touches p⟩⟩
  | .node f inside behind, s, j, p, ⟨⟨w, hw, child, sibling⟩, st₁, st₂⟩, nodup, calm, room, enough => by
    have size : (Row.node f inside behind).all.length = inside.all.length + behind.all.length + 1 := by simp [Row.all]
    rw [size] at enough
    obtain ⟨room, rfl⟩ : ∃ k, room = k + 2 := ⟨room - 2, by omega⟩
    rw [parts_node, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at nodup
    obtain ⟨⟨f_in, f_be⟩, n₁, n₂, apart⟩ := nodup
    have node := gone_node P ancestor free hw child j p st₁ n₁ (calm f List.mem_cons_self) (room := room) fun {t} jt pt stt nt =>
      gone_is P ancestor free jt pt stt nt (fun g h => calm g (List.mem_cons_of_mem _ (List.mem_append_left _ h))) room (by omega)
    have all := node.then (l' := behind.all) (x' := commitPassiveUnmountOfDeleted.siblings P ancestor (room + 1) behind.first) (y' := behind.turns.forM (Turn.act (goneInto P ancestor) detachFiber))
      fun s₁ j₁ t₁ => by
        obtain ⟨st, parts⟩ := t₁.stands st₂ (fun g hg m => by
          rw [List.map_cons] at m
          rcases List.mem_cons.1 m with e | m
          · exact f_be (e ▸ List.mem_map_of_mem hg)
          · exact apart _ m _ (List.mem_map_of_mem hg) rfl) p
        exact gone_is P ancestor free j₁ t₁.paired st (by rw [parts]; exact n₂) (fun g h => calm g (List.mem_cons_of_mem _ (List.mem_append_right _ h))) (room + 1) (by omega)
    have y : (Row.node f inside behind).turns.forM (Turn.act (goneInto P ancestor) detachFiber) =
        (do (Row.node f inside .nil).turns.forM (Turn.act (goneInto P ancestor) detachFiber); behind.turns.forM (Turn.act (goneInto P ancestor) detachFiber)) := by
      rw [← forM_append]; simp [Row.turns]
    rw [y]
    refine .left ?_ all
    rw [Row.first, commitPassiveUnmountOfDeleted.siblings, run_bind, run_read hw]
    simp only [sibling]

end

/-! ## An example -/

/-- A root with a component (1), in which another component (2) with a text (3) and an element (4) are -/
private def nested : Row := .node 0 (.node 1 (.node 2 (.node 3 .nil .nil) (.node 4 .nil .nil)) .nil) .nil

-- Where something is done behind what is in a fiber, children come first. In what goes, parents do.
#guard nested.outward = [3, 2, 4, 1, 0] ∧ nested.all = [0, 1, 2, 3, 4]
-- A pass that finds no flags in the component 2 leaves out the text in it.
#guard (nested.down (· != 2)).outward = [2, 4, 1, 0]
-- So it is with a pass over fibers.
#guard match (through (fun f below => do below; ask [.remove f 0]) 9 0 : React Unit Unit).run.run { page := (), fibers := #[
    { child := some 1 }, { child := some 2, return_ := some 0 }, { child := some 3, sibling := some 4, return_ := some 1 }, { return_ := some 2 }, { return_ := some 1 }] } with
  | some (.ok (), s) => s.ops.map (fun op => match op with | .remove f _ => f | _ => 9) = [3, 2, 4, 1, 0]
  | _ => false

end ReactDom.Client.Tree
