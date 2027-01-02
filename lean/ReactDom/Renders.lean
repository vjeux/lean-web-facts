import Facts.Apart
import ReactDom.Plans

/-!
# A page has the nodes of its last tree

`theorem renders_right`: render any trees into a container, one after the other. Then the page has the nodes of the last one, as after a first render, whatever was there before and however the trees have
changed. And the DOM never throws an error. This is about the description of React in `Update.lean`, and about the DOM of `Dom.lean`.

It speaks of trees in which no two children of a list have the same key, and no two properties of an element are for the same attribute (`Tree.Proper`). `lean/Example/ReactUpdates.lean` shows what React
does without that.
-/

namespace ReactDom.Page

/-! ## Which trees are spoken of -/

/-- The keys that the children of a list have. -/
def keysOf (ts : List Tree) : List Units := ts.filterMap fun t => (formOf t).bind (·.2)

mutual
/-- No key is there twice in a list, and no attribute has two properties. -/
def _root_.ReactDom.Tree.Proper : Tree → Prop
  | .nothing | .bool _ | .text _ | .number _ => True
  | .fragment _ content => content.Proper
  | .list items => (keysOf items).Nodup ∧ AreProper items
  | .element _ _ attributes content => Apart attributes ∧ content.Proper
def AreProper : List Tree → Prop
  | [] => True
  | t :: ts => t.Proper ∧ AreProper ts
end

instance (ps : List (Units × Value)) : Decidable (Apart ps) := inferInstanceAs (Decidable (List.Nodup _))

mutual
/-- It can be computed whether a tree is spoken of. -/
def properDecidable : (t : Tree) → Decidable t.Proper
  | .nothing | .bool _ | .text _ | .number _ => by unfold Tree.Proper; exact .isTrue trivial
  | .fragment _ content => by unfold Tree.Proper; exact properDecidable content
  | .list items => by
    unfold Tree.Proper
    have := allProperDecidable items
    exact inferInstance
  | .element _ _ attributes content => by
    unfold Tree.Proper
    have := properDecidable content
    exact inferInstance
def allProperDecidable : (ts : List Tree) → Decidable (AreProper ts)
  | [] => by unfold AreProper; exact .isTrue trivial
  | t :: ts => by
    unfold AreProper
    have := properDecidable t
    have := allProperDecidable ts
    exact inferInstance
end

instance (t : Tree) : Decidable t.Proper := properDecidable t

/-! ## What React has -/

mutual
/-- The properties of each element in a fiber are for other attributes each, and the fibers of a list have other keys each, in the order of their positions. -/
def Fiber.Sound : Fiber → Prop
  | .text .. => True
  | .element _ _ _ props _ _ children => Apart props.attributes ∧ (∀ v, props.only = some v → children = [] ∧ v.text?.isSome = true) ∧ Ordered children ∧ AllSound children
  | .fragment _ _ _ children => Ordered children ∧ AllSound children
def AllSound : List Fiber → Prop
  | [] => True
  | f :: fs => f.Sound ∧ AllSound fs
end

mutual
/-- The nodes that stay with the fibers after a render. What is gone isn't among them. -/
def Fiber.live : Fiber → List Nat
  | .text _ n .. => [n]
  | .element _ n _ _ _ _ children => n :: liveOf children
  | .fragment _ _ _ children => liveOf children
def liveOf : List Fiber → List Nat
  | [] => []
  | f :: fs => f.live ++ liveOf fs
end

mutual
theorem Fiber.live_nodes : ∀ f : Fiber, f.live.Sublist f.nodes
  | .text .. => by unfold Fiber.live Fiber.nodes; exact .refl _
  | .element _ _ _ _ _ gone children => by unfold Fiber.live Fiber.nodes; exact ((liveOf_nodes children).trans (List.sublist_append_right _ _)).cons_cons _
  | .fragment _ _ gone children => by unfold Fiber.live Fiber.nodes; exact (liveOf_nodes children).trans (List.sublist_append_right _ _)
theorem liveOf_nodes : ∀ fs : List Fiber, (liveOf fs).Sublist (nodesAll fs)
  | [] => by unfold liveOf nodesAll; exact .refl _
  | f :: fs => by unfold liveOf nodesAll; exact f.live_nodes.append (liveOf_nodes fs)
end

mutual
theorem Fiber.hosts_live : ∀ f : Fiber, f.hosts.Sublist f.live
  | .text .. => by unfold Fiber.hosts Fiber.live; exact .refl _
  | .element .. => by unfold Fiber.hosts Fiber.live; exact (List.nil_sublist _).cons_cons _
  | .fragment _ _ _ children => by unfold Fiber.hosts Fiber.live; exact hostsOf_live children
theorem hostsOf_live : ∀ fs : List Fiber, (hostsOf fs).Sublist (liveOf fs)
  | [] => by unfold hostsOf liveOf; exact .refl _
  | f :: fs => by unfold hostsOf liveOf; exact f.hosts_live.append (hostsOf_live fs)
end

mutual
/-- What is done depends only on the nodes that stay. -/
theorem Fiber.Done.live {d d' : Dom} {a : Option Nat} : ∀ {f : Fiber}, f.Done d a → (∀ x ∈ f.live, d' x = d x) → f.Done d' a
  | .text _ n .., h, same => by unfold Fiber.Done at h ⊢; rw [same n (by unfold Fiber.live; exact List.mem_cons_self)]; exact h
  | .element _ n _ _ _ _ children, h, same => by
    unfold Fiber.live at same; unfold Fiber.Done at h ⊢
    obtain ⟨⟨as, ha, hn⟩, hc⟩ := h
    exact ⟨⟨as, ha, (same n List.mem_cons_self).trans hn⟩, AllDone.live hc fun x hx => same x (List.mem_cons_of_mem _ hx)⟩
  | .fragment .., h, same => by unfold Fiber.live at same; unfold Fiber.Done at h ⊢; exact AllDone.live h same
theorem AllDone.live {d d' : Dom} {a : Option Nat} : ∀ {fs : List Fiber}, AllDone d a fs → (∀ x ∈ liveOf fs, d' x = d x) → AllDone d' a fs
  | [], _, _ => by unfold AllDone; trivial
  | f :: fs, h, same => by
    unfold liveOf at same; unfold AllDone at h ⊢
    exact ⟨h.1.live fun x hx => same x (List.mem_append_left _ hx), AllDone.live h.2 fun x hx => same x (List.mem_append_right _ hx)⟩
end

/-! ## What the fibers say is what the tree says -/

mutual
/-- The nodes that a fiber says. -/
def Fiber.shows : Fiber → List Node
  | .text _ _ data _ => [.text data]
  | .element _ _ tag props _ _ children => [.element (tag.map small) (attributesOf tag props.attributes) (props.own ++ showsAll children)]
  | .fragment _ _ _ children => showsAll children
def showsAll : List Fiber → List Node
  | [] => []
  | f :: fs => f.shows ++ showsAll fs
end

theorem HasAll.append {d : Dom} {ns ms : List Nat} {as bs : List Node} (h : HasAll d ns as) (h' : HasAll d ms bs) : HasAll d (ns ++ ms) (as ++ bs) := by
  induction ns generalizing as with
  | nil => cases h; exact h'
  | cons n ns ih => cases h with | cons one all => exact .cons one (ih all)

mutual
/-- Where a fiber is done the page has the nodes that it says. -/
theorem Fiber.Done.has {d : Dom} {a : Option Nat} : ∀ {f : Fiber}, f.Done d a → HasAll d f.hosts f.shows
  | .text .., h => by unfold Fiber.Done at h; unfold Fiber.hosts Fiber.shows; exact .cons (.text h) .nil
  | .element .., h => by
    unfold Fiber.Done at h; unfold Fiber.hosts Fiber.shows
    obtain ⟨⟨as, ha, hn⟩, hc⟩ := h
    exact .cons (.element hn (perm_of_at ha) (AllDone.has hc)) .nil
  | .fragment .., h => by unfold Fiber.Done at h; unfold Fiber.hosts Fiber.shows; exact AllDone.has h
theorem AllDone.has {d : Dom} {a : Option Nat} : ∀ {fs : List Fiber}, AllDone d a fs → HasAll d (hostsOf fs) (showsAll fs)
  | [], _ => by unfold hostsOf showsAll; exact .nil
  | f :: fs, h => by unfold AllDone at h; unfold hostsOf showsAll; exact h.1.has.append (AllDone.has h.2)
end

theorem showsAll_append (fs gs : List Fiber) : showsAll (fs ++ gs) = showsAll fs ++ showsAll gs := by
  induction fs with
  | nil => unfold showsAll; rfl
  | cons f fs ih =>
    show f.shows ++ showsAll (fs ++ gs) = (f.shows ++ showsAll fs) ++ showsAll gs
    rw [ih, List.append_assoc]

/-! ## The fibers of a tree show its nodes -/

theorem nodes_only {content : Tree} {v : Value} (h : onlyOf content = some v) : nodes content = (match v.text? with | some s => textNode s | none => []) ∧ v.text?.isSome = true := by
  cases content <;> cases h <;> exact ⟨by unfold nodes; rfl, rfl⟩

theorem nodes_plain : ∀ {t : Tree}, formOf t = none → nodes t = []
  | .nothing, _ | .bool _, _ => by unfold nodes; rfl
  | .text s, h => by
    unfold nodes textNode
    cases hs : s.isEmpty with
    | true => rfl
    | false => simp [formOf, hs] at h
  | .number _, h | .element .., h | .fragment .., h | .list _, h => by simp [formOf] at h

theorem numberText_some (x : EcmaEngine.Binary64) : (numberText x).isEmpty = false := by
  obtain ⟨u, us, h, -⟩ := Facts.numberUnits_begin (M := EcmaEngine.model .v8) x
  show (Facts.numberUnits (M := EcmaEngine.model .v8) x).isEmpty = false
  rw [h]; rfl

theorem aligned_cons {index : Nat} {p : Option Plan} {ps : List (Option Plan)} {t : Tree} {ts : List Tree} (h : Aligned index (p :: ps) (t :: ts)) :
    p.isSome = (formOf t).isSome ∧ (∀ q, p = some q → q.index = index) ∧ Aligned (index + 1) ps ts := h

theorem single_some (tracks : Bool) (old : List Fiber) (t : Tree) : (single tracks old t).1.isSome = (formOf t).isSome := by
  unfold single
  split
  · next h => rw [h]; rfl
  · next h => rw [h]; cases old <;> simp <;> split <;> rfl
  · next h => rw [h]; split <;> first | rfl | (split <;> rfl)

mutual
theorem fiber_shows : ∀ (t : Tree) (p : Option Plan) (m : Made), p.isSome = (formOf t).isSome → showsAll (fiber p t m).1.toList = nodes t
  | .nothing, p, m, h | .bool _, p, m, h => by
    cases p with
    | none => unfold fiber nodes; simp [showsAll]
    | some p => simp [formOf] at h
  | .text s, p, m, h => by
    cases p with
    | none => rw [nodes_plain (by simpa using h.symm)]; unfold fiber; simp [showsAll]
    | some p =>
      have hs : s.isEmpty = false := by cases e : s.isEmpty <;> simp [formOf, e] at h ⊢
      unfold fiber nodes textNode
      simp only [hs, Bool.false_eq_true, ite_false]
      split <;> simp [showsAll, Fiber.shows]
  | .number x, p, m, h => by
    cases p with
    | none => simp [formOf] at h
    | some p =>
      unfold fiber nodes textNode
      simp only [numberText_some, Bool.false_eq_true, ite_false]
      split <;> simp [showsAll, Fiber.shows]
  | .list ts, p, m, h => by
    cases p with
    | none => simp [formOf] at h
    | some p =>
      have := items_shows ts p.old.isSome (p.old.elim [] Fiber.children) m
      unfold fiber nodes
      simp only [Option.toList_some, showsAll, Fiber.shows, List.append_nil]; exact this
  | .fragment key content, p, m, h => by
    cases p with
    | none => simp [formOf] at h
    | some p =>
      have := children_shows content p.old.isSome (p.old.elim [] Fiber.children) m
      unfold fiber nodes
      simp only [Option.toList_some, showsAll, Fiber.shows, List.append_nil]; exact this
  | .element tag key attributes content, p, m, h => by
    cases p with
    | none => simp [formOf] at h
    | some p =>
      have inner := children_shows content p.old.isSome (p.old.elim [] Fiber.children) m
      have all (fs : List Fiber) (hf : fs = if (onlyOf content).isSome then [] else (children p.old.isSome (p.old.elim [] Fiber.children) content m).1) :
          Props.own { attributes, only := onlyOf content } ++ showsAll fs = nodes content := by
        cases e : onlyOf content with
        | none => rw [e] at hf; subst hf; simp [Props.own, inner]
        | some v =>
          obtain ⟨a, b⟩ := nodes_only e
          rw [e] at hf; subst hf
          rw [a]; unfold Props.own
          cases hv : v.text? <;> simp [showsAll, hv]
      unfold fiber nodes
      cases e : onlyOf content with
      | none => simp only [e, Option.isSome_none, Bool.false_eq_true, ite_false] at all ⊢; split <;> simp [showsAll, Fiber.shows, all _ rfl]
      | some v =>
        simp only [e, Option.isSome_some, ite_true] at all ⊢
        have all := all [] rfl
        split <;> simpa [showsAll, Fiber.shows] using all
termination_by t => (sizeOf t, 0)
theorem fibers_shows : ∀ (ts : List Tree) (ps : List (Option Plan)) (index : Nat) (m : Made), Aligned index ps ts → showsAll (fibers ps ts m).1 = nodesOf ts
  | [], ps, _, m, _ => by cases ps <;> (unfold fibers nodesOf; rfl)
  | t :: ts, [], _, _, h => h.elim
  | t :: ts, p :: ps, index, m, h => by
    obtain ⟨h₁, -, h₂⟩ := aligned_cons h
    unfold fibers nodesOf
    rw [showsAll_append, fiber_shows t p m h₁, fibers_shows ts ps (index + 1) _ h₂]
termination_by ts => (sizeOf ts, 0)
theorem items_shows : ∀ (ts : List Tree) (tracks : Bool) (old : List Fiber) (m : Made), showsAll (items tracks old ts m).1 = nodesOf ts
  | ts, tracks, old, m => by unfold items; exact fibers_shows ts _ 0 m (inOrder_aligned tracks ts old 0 0)
termination_by ts => (sizeOf ts, 1)
theorem level_shows : ∀ (t : Tree) (tracks : Bool) (old : List Fiber) (m : Made), showsAll (level tracks old t m).1 = nodes t
  | .list ts, tracks, old, m => by unfold level nodes; exact items_shows ts tracks old m
  | .nothing, tracks, old, m => by unfold level; exact fiber_shows _ _ m (single_some ..)
  | .bool _, tracks, old, m => by unfold level; exact fiber_shows _ _ m (single_some ..)
  | .text _, tracks, old, m => by unfold level; exact fiber_shows _ _ m (single_some ..)
  | .number _, tracks, old, m => by unfold level; exact fiber_shows _ _ m (single_some ..)
  | .fragment key c, tracks, old, m => by unfold level; exact fiber_shows (.fragment key c) _ m (single_some ..)
  | .element a b c e, tracks, old, m => by unfold level; exact fiber_shows (.element a b c e) _ m (single_some ..)
termination_by t => (sizeOf t, 2)
theorem children_shows : ∀ (t : Tree) (tracks : Bool) (old : List Fiber) (m : Made), showsAll (children tracks old t m).1 = nodes t
  | .fragment none c, tracks, old, m => by unfold children nodes; exact level_shows c tracks old m
  | .fragment (some k) c, tracks, old, m => by unfold children; exact level_shows (.fragment (some k) c) tracks old m
  | .list ts, tracks, old, m => by unfold children; exact level_shows (.list ts) tracks old m
  | .nothing, tracks, old, m => by unfold children; exact level_shows _ tracks old m
  | .bool _, tracks, old, m => by unfold children; exact level_shows _ tracks old m
  | .text _, tracks, old, m => by unfold children; exact level_shows _ tracks old m
  | .number _, tracks, old, m => by unfold children; exact level_shows _ tracks old m
  | .element a b c e, tracks, old, m => by unfold children; exact level_shows (.element a b c e) tracks old m
termination_by t => (sizeOf t, 3)
end

mutual
/-- When the nodes of a fiber come into another node, it's done there. -/
theorem Fiber.Done.move_live {d d' : Dom} {a : Option Nat} {p : Nat} : ∀ {f : Fiber}, f.Done d a → f.live.Nodup → (∀ x ∈ f.hosts, ∀ from_ w, d x = some ⟨from_, w⟩ → d' x = some ⟨some p, w⟩) →
    (∀ x ∈ f.live, x ∉ f.hosts → d' x = d x) → f.Done d' (some p)
  | .text .., h, _, to, _ => by unfold Fiber.Done at h ⊢; unfold Fiber.hosts at to; exact to _ List.mem_cons_self _ _ h
  | .element _ n _ _ _ _ children, h, nodup, to, same => by
    unfold Fiber.Done at h ⊢; unfold Fiber.hosts at to same; unfold Fiber.live at nodup same
    obtain ⟨⟨as, ha, hn⟩, hc⟩ := h
    exact ⟨⟨as, ha, to n List.mem_cons_self _ _ hn⟩, hc.live fun x hx => same x (List.mem_cons_of_mem _ hx) fun e => (List.nodup_cons.1 nodup).1 (List.mem_singleton.1 e ▸ hx)⟩
  | .fragment .., h, nodup, to, same => by
    unfold Fiber.Done at h ⊢; unfold Fiber.hosts at to same; unfold Fiber.live at nodup same
    exact AllDone.move_live h nodup to same
theorem AllDone.move_live {d d' : Dom} {a : Option Nat} {p : Nat} : ∀ {fs : List Fiber}, AllDone d a fs → (liveOf fs).Nodup → (∀ x ∈ hostsOf fs, ∀ from_ w, d x = some ⟨from_, w⟩ → d' x = some ⟨some p, w⟩) →
    (∀ x ∈ liveOf fs, x ∉ hostsOf fs → d' x = d x) → AllDone d' (some p) fs
  | [], _, _, _, _ => by unfold AllDone; trivial
  | f :: fs, h, nodup, to, same => by
    unfold AllDone at h ⊢; unfold hostsOf at to same; unfold liveOf at nodup same
    obtain ⟨n₁, n₂, apart⟩ := List.nodup_append.1 nodup
    refine ⟨h.1.move_live n₁ (fun x hx => to x (List.mem_append_left _ hx)) fun x hx out => same x (List.mem_append_left _ hx) fun m => ?_,
      AllDone.move_live h.2 n₂ (fun x hx => to x (List.mem_append_right _ hx)) fun x hx out => same x (List.mem_append_right _ hx) fun m => ?_⟩
    · exact (List.mem_append.1 m).elim out fun m => apart x hx x ((hostsOf_live fs).subset m) rfl
    · exact (List.mem_append.1 m).elim (fun m => apart x (f.hosts_live.subset m) x hx rfl) out
end

/-! ## The first pass -/

/-- No node has this number yet, nor a higher one. -/
def Unused (d : Dom) (n : Nat) : Prop := ∀ m, n ≤ m → d m = none

/-- The first pass has come from one page to another one: it only makes nodes, and the next number is higher. -/
structure Makes (d : Dom) (m : Made) (d' : Dom) (m' : Made) : Prop where
  run : ∃ ops, m'.ops = m.ops ++ ops ∧ Runs ops d d'
  good : d'.Good
  unused : Unused d' m'.next
  up : m.next ≤ m'.next
  same : ∀ n, n < m.next → d' n = d n

theorem Makes.refl {d : Dom} {m : Made} (g : d.Good) (u : Unused d m.next) : Makes d m d m := ⟨⟨[], by simp, rfl⟩, g, u, Nat.le_refl _, fun _ _ => rfl⟩

theorem Makes.trans {d d' d'' : Dom} {m m' m'' : Made} (h : Makes d m d' m') (h' : Makes d' m' d'' m'') : Makes d m d'' m'' := by
  obtain ⟨ops, e, r⟩ := h.run
  obtain ⟨ops', e', r'⟩ := h'.run
  exact ⟨⟨ops ++ ops', by rw [e', e, List.append_assoc], r.append r'⟩, h'.good, h'.unused, Nat.le_trans h.up h'.up, fun n hn => (h'.same n (Nat.lt_of_lt_of_le hn h.up)).trans (h.same n hn)⟩

/-- The numbers from one to another one, without the last. -/
def Within (a b : Nat) (ns : List Nat) : Prop := ∀ n ∈ ns, a ≤ n ∧ n < b

theorem Within.apart {a b c : Nat} {ns ms : List Nat} (h : Within a b ns) (h' : Within b c ms) : ∀ x ∈ ns, ∀ y ∈ ms, x ≠ y := fun x hx y hy e => by
  have := (h x hx).2; have := (h' y hy).1; omega

theorem Within.append {a b c : Nat} {ns ms : List Nat} (h : Within a b ns) (h' : Within b c ms) (ab : a ≤ b) (bc : b ≤ c) : Within a c (ns ++ ms) := fun x hx => by
  rcases List.mem_append.1 hx with hx | hx
  · have := h x hx; omega
  · have := h' x hx; omega

/-- A new text. -/
theorem make_text {d : Dom} (g : d.Good) {m : Made} (u : Unused d m.next) (s : Units) :
    ∃ d', Makes d m d' { ops := m.ops ++ [.createText m.next s], next := m.next + 1 } ∧ d' m.next = some ⟨none, .text s⟩ := by
  have hn := u m.next (Nat.le_refl _)
  refine ⟨d.set m.next ⟨none, .text s⟩, ⟨⟨[.createText m.next s], rfl, .one trivial (by simp [Op.on, hn])⟩, g.new hn fun _ _ _ _ e => (nomatch e), fun n h => ?_, Nat.le_succ _, fun n h => ?_⟩, Dom.set_same _ _ _⟩
  · rw [Dom.set_other _ _ (by intro e; simp only at h; omega)]; exact u n (by simp only at h; omega)
  · exact Dom.set_other _ _ (by omega)

/-- A new element, whose children were made just before it. -/
theorem make_element {d₀ d : Dom} {m₀ m : Made} (before : Makes d₀ m₀ d m) {tag : Units} {props : Props} {fs : List Fiber} (hc : AllDone d none fs) (nodup : (liveOf fs).Nodup)
    (within : Within m₀.next m.next (liveOf fs)) (only : ∀ v, props.only = some v → fs = [] ∧ v.text?.isSome = true) :
    ∃ d', Makes d₀ m₀ d' { ops := m.ops ++ newElement m.next tag props fs, next := m.next + 1 } ∧
      ((∃ as, HasProps tag as props ∧ d' m.next = some ⟨none, .element (tag.map small) as props.own (hostsOf fs)⟩) ∧ AllDone d' (some m.next) fs) := by
  obtain ⟨⟨ops₀, e₀, r₀⟩, g, u, up, same₀⟩ := before
  generalize hN : m.next = N at *
  have hn := u N (Nat.le_refl _)
  have hostsN : ∀ n ∈ hostsOf fs, n < N := fun n h => (within n ((hostsOf_live fs).subset h)).2
  -- the element itself
  have g₁ := g.new (w := .element (tag.map small) [] [] []) hn fun _ _ _ _ e => by cases e; rfl
  have h₁ : Parent (d.set N ⟨none, .element (tag.map small) [] [] []⟩) N none (tag.map small) [] [] [] := Dom.set_same _ _ _
  have o₁ : ∀ x, x ≠ N → (d.set N ⟨none, .element (tag.map small) [] [] []⟩) x = d x := fun x h => Dom.set_other _ _ h
  have r₁ : Runs [.createElement N tag] d (d.set N ⟨none, .element (tag.map small) [] [] []⟩) := .one trivial (by simp [Op.on, hn])
  generalize d.set N ⟨none, .element (tag.map small) [] [] []⟩ = d₁ at g₁ h₁ o₁ r₁
  -- its children
  have free : Free d₁ (hostsOf fs) N := fun a ha m => by
    cases ha with
    | self => exact Nat.lt_irrefl _ (hostsN _ m)
    | up e _ => rw [show d₁ N = _ from h₁] at e; cases e
  have list : runMoves ((hostsOf fs).map (.put · none)) [] = some (hostsOf fs) := by
    obtain ⟨cs', e, p⟩ := puts_right (before := none) (cs := []) .nil (nodup.sublist (hostsOf_live fs)) fun _ h => nomatch h
    have := p.there (fun _ => true) [] [] (fun _ _ => rfl) (by simp) rfl
    rw [List.filter_eq_self.2 fun _ _ => rfl] at this
    rw [e, this]; simp
  obtain ⟨d₂, r₂, g₂, h₂, all, o₂⟩ := puts_run g₁ h₁ list (nodup.sublist (hostsOf_live fs)) free fun n h => by
    obtain ⟨w, hw⟩ := hc.host n h
    exact ⟨none, w, (o₁ n (Nat.ne_of_lt (hostsN n h))).trans hw, .inl rfl⟩
  -- its properties, and its text
  obtain ⟨d₃, r₃, g₃, h₃, o₃⟩ := changes_run (initialChanges tag props.attributes) g₂ h₂
  have h₄ : ∃ d₄, Runs (contentOps N props) d₃ d₄ ∧ d₄.Good ∧
      d₄ N = some ⟨none, .element (tag.map small) (attributesOf tag props.attributes) props.own (hostsOf fs)⟩ ∧ ∀ x, x ≠ N → d₄ x = d₃ x := by
    unfold Props.own contentOps
    cases e : props.only.bind Value.text? with
    | none => exact ⟨d₃, rfl, g₃, h₃, fun _ _ => rfl⟩
    | some s =>
      have : fs = [] := by
        cases hv : props.only with
        | none => rw [hv] at e; cases e
        | some v => exact (only v hv).1
      subst this
      unfold hostsOf at h₃ ⊢
      obtain ⟨d₄, r, g, h, o⟩ := content_run g₃ h₃ s
      exact ⟨d₄, r, g, h, o⟩
  obtain ⟨d₄, r₄, g₄, h₄, o₄⟩ := h₄
  have out (x : Nat) (hx : x ≠ N) (hh : x ∉ hostsOf fs) : d₄ x = d x := by rw [o₄ x hx, o₃ x hx, o₂ x hx hh, o₁ x hx]
  have putOps : (hostsOf fs).map (putOp N none) = (hostsOf fs).map (.append N) := rfl
  have kids : ∀ n ∈ hostsOf fs, ∀ from_ w, d n = some ⟨from_, w⟩ → d₄ n = some ⟨some N, w⟩ := fun n h from_ w e => by
    have ne := Nat.ne_of_lt (hostsN n h)
    rw [o₄ n ne, o₃ n ne]; exact all n h from_ w ((o₁ n ne).trans e)
  refine ⟨d₄, ⟨⟨ops₀ ++ newElement N tag props fs, by simp only [e₀, List.append_assoc], ?_⟩, g₄, fun n h => ?_, by simp only; omega, fun n h => ?_⟩, ⟨_, fun _ => rfl, h₄⟩, ?_⟩
  · have := ((r₁.append r₂).append r₃).append r₄
    unfold newElement
    rw [putOps] at this
    exact r₀.append (by simpa using this)
  · simp only at h
    rw [out n (by omega) fun hh => by have := hostsN n hh; omega]
    exact u n (by omega)
  · rw [out n (by omega) fun hh => by have := (within n ((hostsOf_live fs).subset hh)).1; omega]
    exact same₀ n h
  · exact hc.move_live nodup kids fun x hx hh => out x (by have := (within x hx).2; omega) hh

/-- What the first pass has made without any fiber of before: fibers that are new and not put at a place themselves, each of them done, with nodes of their own. -/
structure Made.New (d : Dom) (m : Made) (d' : Dom) (m' : Made) (fs : List Fiber) : Prop where
  makes : Makes d m d' m'
  done : AllDone d' none fs
  nodup : (liveOf fs).Nodup
  within : Within m.next m'.next (liveOf fs)
  sound : AllSound fs
  /-- Nothing is gone. -/
  nodes : nodesAll fs = liveOf fs

theorem liveOf_append (fs gs : List Fiber) : liveOf (fs ++ gs) = liveOf fs ++ liveOf gs := by
  induction fs with
  | nil => unfold liveOf; rfl
  | cons f fs ih =>
    show f.live ++ liveOf (fs ++ gs) = (f.live ++ liveOf fs) ++ liveOf gs
    rw [ih, List.append_assoc]

theorem nodesAll_append (fs gs : List Fiber) : nodesAll (fs ++ gs) = nodesAll fs ++ nodesAll gs := by
  induction fs with
  | nil => unfold nodesAll; rfl
  | cons f fs ih =>
    show f.nodes ++ nodesAll (fs ++ gs) = (f.nodes ++ nodesAll fs) ++ nodesAll gs
    rw [ih, List.append_assoc]

theorem allDone_append {d : Dom} {a : Option Nat} {fs gs : List Fiber} (h : AllDone d a fs) (h' : AllDone d a gs) : AllDone d a (fs ++ gs) := by
  induction fs with
  | nil => exact h'
  | cons f fs ih => unfold AllDone at h; show f.Done d a ∧ _; exact ⟨h.1, ih h.2⟩

theorem allSound_append {fs gs : List Fiber} (h : AllSound fs) (h' : AllSound gs) : AllSound (fs ++ gs) := by
  induction fs with
  | nil => exact h'
  | cons f fs ih => unfold AllSound at h; show f.Sound ∧ _; exact ⟨h.1, ih h.2⟩

theorem Made.New.append {d d' d'' : Dom} {m m' m'' : Made} {fs gs : List Fiber} (h : Made.New d m d' m' fs) (h' : Made.New d' m' d'' m'' gs) : Made.New d m d'' m'' (fs ++ gs) := by
  refine ⟨h.makes.trans h'.makes, allDone_append (h.done.live fun x hx => h'.makes.same x (h.within x hx).2) h'.done, ?_, ?_, allSound_append h.sound h'.sound, by rw [nodesAll_append, liveOf_append, h.nodes, h'.nodes]⟩
  · rw [liveOf_append]; exact List.nodup_append.2 ⟨h.nodup, h'.nodup, h.within.apart h'.within⟩
  · rw [liveOf_append]; exact h.within.append h'.within h.makes.up h'.makes.up

/-- Where a fiber is, and what it's for. -/
theorem fiber_place {t : Tree} {q : Plan} {m : Made} {f : Fiber} (h : (fiber (some q) t m).1 = some f) (shown : (formOf t).isSome = true) :
    f.at_.index = q.index ∧ f.at_.isPlaced = q.isPlaced ∧ formOf t = some (f.form, f.at_.key) := by
  unfold fiber at h
  cases t with
  | nothing => simp [formOf] at shown
  | bool => simp [formOf] at shown
  | text s =>
    have hs : s.isEmpty = false := by cases e : s.isEmpty <;> simp [formOf, e] at shown ⊢
    simp only at h
    split at h <;> cases h <;> simp [Fiber.at_, Fiber.form, formOf, hs]
  | number x => simp only at h; split at h <;> cases h <;> simp [Fiber.at_, Fiber.form, formOf]
  | list ts => cases h; simp [Fiber.at_, Fiber.form, formOf]
  | fragment key content => cases h; simp [Fiber.at_, Fiber.form, formOf]
  | element tag key attributes content => simp only at h; split at h <;> cases h <;> simp [Fiber.at_, Fiber.form, formOf]

/-- The fibers for a list have other keys each, in the order of their positions. -/
theorem fibers_ordered : ∀ (ts : List Tree) (ps : List (Option Plan)) (index : Nat) (m : Made), Aligned index ps ts → (keysOf ts).Nodup →
    Ordered (fibers ps ts m).1 ∧ ∀ f ∈ (fibers ps ts m).1, index ≤ f.at_.index ∧ ∀ k, f.at_.key = some k → k ∈ keysOf ts
  | [], ps, _, m, _, _ => by cases ps <;> (unfold fibers; exact ⟨⟨.nil, .nil⟩, fun _ h => nomatch h⟩)
  | t :: ts, [], _, _, h, _ => h.elim
  | t :: ts, p :: ps, index, m, h, nodup => by
    obtain ⟨h₁, h₂, h₃⟩ := aligned_cons h
    have keys : ∀ k, k ∈ keysOf ts → k ∈ keysOf (t :: ts) := fun k hk => by
      unfold keysOf at hk ⊢; rw [List.filterMap_cons]; split <;> first | exact hk | exact List.mem_cons_of_mem _ hk
    have nodup' : (keysOf ts).Nodup := by
      unfold keysOf at nodup ⊢; rw [List.filterMap_cons] at nodup; split at nodup <;> first | exact nodup | exact (List.nodup_cons.1 nodup).2
    have place : ∀ f ∈ (fiber p t m).1.toList, f.at_.index = index ∧ ∃ form, formOf t = some (form, f.at_.key) := by
      intro f hf
      cases p with
      | none => unfold fiber at hf; cases hf
      | some q =>
        have e := Option.mem_toList.1 hf
        have := fiber_place e (by rw [← h₁]; rfl)
        exact ⟨this.1.trans (h₂ q rfl), _, this.2.2⟩
    obtain ⟨rest, all⟩ := fibers_ordered ts ps (index + 1) (fiber p t m).2 h₃ nodup'
    unfold fibers
    have one : ∀ f ∈ (fiber p t m).1.toList, ∀ g ∈ (fibers ps ts (fiber p t m).2).1, nameOf f ≠ nameOf g ∧ f.at_.index < g.at_.index := by
      intro f hf g hg
      obtain ⟨fi, form, hform⟩ := place f hf
      obtain ⟨gi, gk⟩ := all g hg
      refine ⟨fun e => ?_, by omega⟩
      unfold nameOf at e
      cases hk : f.at_.key with
      | none => cases hk' : g.at_.key with
        | none => simp only [hk, hk', Sum.inl.injEq] at e; omega
        | some k => simp only [hk, hk'] at e; cases e
      | some k => cases hk' : g.at_.key with
        | none => simp only [hk, hk'] at e; cases e
        | some k' =>
          simp only [hk, hk', Sum.inr.injEq] at e
          subst e
          have := gk k hk'
          rw [hk] at hform
          unfold keysOf at nodup this
          rw [List.filterMap_cons, hform] at nodup
          exact (List.nodup_cons.1 nodup).1 this
    refine ⟨⟨?_, ?_⟩, fun f hf => ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨?_, rest.names, fun a ha b hb => ?_⟩
      · cases (fiber p t m).1 <;> simp
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
        exact (one f hf g hg).1
    · rw [List.pairwise_append]
      refine ⟨?_, rest.sorted, fun f hf g hg => (one f hf g hg).2⟩
      cases (fiber p t m).1 <;> simp
    · rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨fi, form, hform⟩ := place f hf
        refine ⟨Nat.le_of_eq fi.symm, fun k hk => ?_⟩
        rw [hk] at hform
        unfold keysOf; rw [List.filterMap_cons, hform]; exact List.mem_cons_self
      · exact ⟨by have := (all f hf).1; omega, fun k hk => keys k ((all f hf).2 k hk)⟩

/-- Fibers that come from the first pass without any of before. -/
structure MadeNew (d : Dom) (m : Made) (d' : Dom) (m' : Made) (fs : List Fiber) : Prop extends Made.New d m d' m' fs where
  fresh : AreFresh fs

theorem areFresh_append {fs gs : List Fiber} (h : AreFresh fs) (h' : AreFresh gs) : AreFresh (fs ++ gs) := by
  induction fs with
  | nil => exact h'
  | cons f fs ih => unfold AreFresh at h; show f.IsFresh ∧ _; exact ⟨h.1, ih h.2⟩

theorem MadeNew.append {d d' d'' : Dom} {m m' m'' : Made} {fs gs : List Fiber} (h : MadeNew d m d' m' fs) (h' : MadeNew d' m' d'' m'' gs) : MadeNew d m d'' m'' (fs ++ gs) :=
  ⟨h.toNew.append h'.toNew, areFresh_append h.fresh h'.fresh⟩

theorem MadeNew.nil {d : Dom} {m : Made} (g : d.Good) (u : Unused d m.next) : MadeNew d m d m [] :=
  ⟨⟨.refl g u, by unfold AllDone; trivial, by unfold liveOf; exact .nil, by unfold liveOf; exact fun _ h => (nomatch h), by unfold AllSound; trivial, by unfold nodesAll liveOf; rfl⟩, by unfold AreFresh; trivial⟩

/-- A new text as a fiber. -/
theorem new_text {d : Dom} (g : d.Good) {m : Made} (u : Unused d m.next) (s : Units) (at_ : Place) :
    ∃ d', Made.New d m d' { ops := m.ops ++ [.createText m.next s], next := m.next + 1 } [.text at_ m.next s none] := by
  obtain ⟨d', h, hn⟩ := make_text g u s
  refine ⟨d', h, ?_, ?_, ?_, ?_, by simp [nodesAll, Fiber.nodes, liveOf, Fiber.live]⟩
  · unfold AllDone Fiber.Done; exact ⟨hn, by unfold AllDone; trivial⟩
  · simp [liveOf, Fiber.live]
  · simp [liveOf, Fiber.live, Within]
  · simp [AllSound, Fiber.Sound]

/-- A new element as a fiber. -/
theorem new_element {d d' : Dom} {m m' : Made} {fs : List Fiber} (h : Made.New d m d' m' fs) {tag : Units} {props : Props} (apart : Apart props.attributes) (order : Ordered fs)
    (only : ∀ v, props.only = some v → fs = [] ∧ v.text?.isSome = true) (at_ : Place) :
    ∃ d'', Made.New d m d'' { ops := m'.ops ++ newElement m'.next tag props fs, next := m'.next + 1 } [.element at_ m'.next tag props none [] fs] := by
  obtain ⟨d'', mk, done⟩ := make_element (tag := tag) (props := props) h.makes h.done h.nodup h.within only
  refine ⟨d'', mk, ?_, ?_, ?_, ?_, by simp [nodesAll, Fiber.nodes, liveOf, Fiber.live, hostsOf, h.nodes]⟩
  · unfold AllDone Fiber.Done; exact ⟨done, by unfold AllDone; trivial⟩
  · have : m'.next ∉ liveOf fs := fun hm => Nat.lt_irrefl _ (h.within _ hm).2
    simp [liveOf, Fiber.live, this, h.nodup]
  · intro n hn
    simp only [liveOf, Fiber.live, List.append_nil, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact ⟨h.makes.up, Nat.lt_succ_self _⟩
    · have := h.within n hn; exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
  · simp only [AllSound, Fiber.Sound, and_true]; exact ⟨apart, only, order, h.sound⟩

theorem new_fragment {d d' : Dom} {m m' : Made} {fs : List Fiber} (h : Made.New d m d' m' fs) (order : Ordered fs) (at_ : Place) : Made.New d m d' m' [.fragment at_ true [] fs] :=
  ⟨h.makes, by simp [AllDone, Fiber.Done, h.done], by simp [liveOf, Fiber.live, h.nodup], by simpa [liveOf, Fiber.live] using h.within, by simp [AllSound, Fiber.Sound, order, h.sound],
    by simp [nodesAll, Fiber.nodes, liveOf, Fiber.live, hostsOf, h.nodes]⟩

/-- Something new that is put at its place: nothing of it stays or leaves. -/
structure Topmost (d : Dom) (fs : List Fiber) : Prop where
  tracked : AreTracked fs
  ready : ∀ p, AllReady d p fs
  stay : stayOf fs = []
  leave : leaveOf fs = []

theorem onlyOf_proper {content : Tree} {v : Value} (h : onlyOf content = some v) : v.text?.isSome = true := (nodes_only h).2

/-- A list of at most one fiber. -/
theorem ordered_one (f : Option Fiber) : Ordered f.toList := by cases f <;> exact ⟨by simp, by simp⟩

theorem top_text {d d' : Dom} {m m' : Made} {at_ : Place} {n : Nat} {data : Units} (h : Made.New d m d' m' [.text at_ n data none]) (placed : at_.isPlaced = true) : Topmost d' [.text at_ n data none] := by
  have := h.done
  constructor <;> simp_all [AreTracked, Fiber.IsTracked, AllReady, Fiber.Ready, AllDone, Fiber.Done, stayOf, Fiber.stay, leaveOf, Fiber.leave]

theorem top_element {d d' : Dom} {m m' : Made} {at_ : Place} {n : Nat} {tag : Units} {props : Props} {fs : List Fiber} (h : Made.New d m d' m' [.element at_ n tag props none [] fs])
    (placed : at_.isPlaced = true) : Topmost d' [.element at_ n tag props none [] fs] := by
  have := h.done
  constructor <;> simp_all [AreTracked, Fiber.IsTracked, AllReady, Fiber.Ready, AllDone, stayOf, Fiber.stay, leaveOf, Fiber.leave]

theorem top_fragment {d d' : Dom} {m m' : Made} {fs : List Fiber} {at_ : Place} (h : Made.New d m d' m' fs) (placed : at_.isPlaced = true) (fresh : AreFresh fs) : Topmost d' [.fragment at_ true [] fs] := by
  have := h.done
  constructor <;> simp_all [AreTracked, Fiber.IsTracked, AllReady, Fiber.Ready, stayOf, Fiber.stay, leaveOf, Fiber.leave]

mutual
/-- What a new child becomes. `isPlaced` is so for the topmost new thing, and not for what is in it. -/
theorem fiber_new : ∀ (t : Tree) (p : Option Plan) {d : Dom} {m : Made}, t.Proper → d.Good → Unused d m.next → p.isSome = (formOf t).isSome → (∀ q, p = some q → q.old = none) →
    ∃ d', Made.New d m d' (fiber p t m).2 (fiber p t m).1.toList ∧ ((∀ q, p = some q → q.isPlaced = false) → AreFresh (fiber p t m).1.toList) ∧
      ((∀ q, p = some q → q.isPlaced = true) → Topmost d' (fiber p t m).1.toList)
  | t, none, d, m, _, g, u, _, _ => by
    unfold fiber
    exact ⟨d, (MadeNew.nil g u).toNew, fun _ => by simp [AreFresh], fun _ => by constructor <;> simp [AreTracked, AllReady, stayOf, leaveOf]⟩
  | .nothing, some q, _, _, _, _, _, h, _ | .bool _, some q, _, _, _, _, _, h, _ => by simp [formOf] at h
  | .text s, some q, d, m, _, g, u, _, new => by
    have e := new q rfl
    obtain ⟨d', h⟩ := new_text g u s { index := q.index, key := none, isPlaced := q.isPlaced }
    unfold fiber
    simp only [e, Option.toList_some]
    exact ⟨d', h, fun hp => by simp [AreFresh, Fiber.IsFresh, hp q rfl], fun hp => top_text h (hp q rfl)⟩
  | .number x, some q, d, m, _, g, u, _, new => by
    have e := new q rfl
    obtain ⟨d', h⟩ := new_text g u (numberText x) { index := q.index, key := none, isPlaced := q.isPlaced }
    unfold fiber
    simp only [e, Option.toList_some]
    exact ⟨d', h, fun hp => by simp [AreFresh, Fiber.IsFresh, hp q rfl], fun hp => top_text h (hp q rfl)⟩
  | .list ts, some q, d, m, hp, g, u, _, new => by
    have e := new q rfl
    unfold Tree.Proper at hp
    obtain ⟨d', h, fr, gone, order⟩ := items_new ts hp.1 hp.2 g u
    unfold fiber
    simp only [e, Option.isSome_none, Option.elim_none, Option.isNone_none, Option.toList_some, gone]
    exact ⟨d', new_fragment h order _, fun hp => by simp [AreFresh, Fiber.IsFresh, hp q rfl, fr], fun hp => top_fragment h (hp q rfl) fr⟩
  | .fragment key content, some q, d, m, hp, g, u, _, new => by
    have e := new q rfl
    unfold Tree.Proper at hp
    obtain ⟨d', h, fr, gone, order⟩ := children_new content hp g u
    unfold fiber
    simp only [e, Option.isSome_none, Option.elim_none, Option.isNone_none, Option.toList_some, gone]
    exact ⟨d', new_fragment h order _, fun hp => by simp [AreFresh, Fiber.IsFresh, hp q rfl, fr], fun hp => top_fragment h (hp q rfl) fr⟩
  | .element tag key attributes content, some q, d, m, hp, g, u, _, new => by
    have e := new q rfl
    unfold Tree.Proper at hp
    unfold fiber
    simp only [e, Option.isSome_none, Option.elim_none, Option.toList_some]
    cases only : onlyOf content with
    | some v =>
      simp only [Option.isSome_some, ite_true]
      obtain ⟨d', h⟩ := new_element (MadeNew.nil g u).toNew (tag := tag) (props := { attributes, only := some v }) hp.1 ⟨.nil, .nil⟩ (fun w hw => ⟨rfl, by cases hw; exact onlyOf_proper only⟩)
        { index := q.index, key, isPlaced := q.isPlaced }
      exact ⟨d', h, fun hp => by simp [AreFresh, Fiber.IsFresh, hp q rfl], fun hp => top_element h (hp q rfl)⟩
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      obtain ⟨d₁, h₁, fr, gone, order⟩ := children_new content hp.2 g u
      obtain ⟨d', h⟩ := new_element h₁ (tag := tag) (props := { attributes, only := none }) hp.1 order (fun w hw => nomatch hw) { index := q.index, key, isPlaced := q.isPlaced }
      exact ⟨d', h, fun hp => by simp [AreFresh, Fiber.IsFresh, hp q rfl], fun hp => top_element h (hp q rfl)⟩
termination_by t => (sizeOf t, 1)
theorem fibers_new : ∀ (ts : List Tree) (ps : List (Option Plan)) (index : Nat) {d : Dom} {m : Made}, AreProper ts → d.Good → Unused d m.next → Aligned index ps ts → New ps →
    ∃ d', MadeNew d m d' (fibers ps ts m).2 (fibers ps ts m).1
  | [], ps, _, d, m, _, g, u, _, _ => by cases ps <;> (unfold fibers; exact ⟨d, .nil g u⟩)
  | t :: ts, [], _, _, _, _, _, _, h, _ => h.elim
  | t :: ts, p :: ps, index, d, m, hp, g, u, h, new => by
    unfold AreProper at hp
    obtain ⟨h₁, -, h₃⟩ := aligned_cons h
    obtain ⟨d₁, one, fr, -⟩ := fiber_new t p hp.1 g u h₁ fun q e => (new q (e ▸ List.mem_cons_self)).1
    obtain ⟨d₂, rest⟩ := fibers_new ts ps (index + 1) hp.2 one.makes.good one.makes.unused h₃ fun q hq => new q (List.mem_cons_of_mem _ hq)
    unfold fibers
    exact ⟨d₂, MadeNew.append ⟨one, fr fun q e => (new q (e ▸ List.mem_cons_self)).2⟩ rest⟩
termination_by ts => (sizeOf ts, 0)
theorem items_new : ∀ (ts : List Tree) {d : Dom} {m : Made}, (keysOf ts).Nodup → AreProper ts → d.Good → Unused d m.next →
    ∃ d', Made.New d m d' (items false [] ts m).2.2 (items false [] ts m).1 ∧ AreFresh (items false [] ts m).1 ∧ (items false [] ts m).2.1 = [] ∧ Ordered (items false [] ts m).1
  | ts, d, m, keys, hp, g, u => by
    have al := inOrder_aligned false ts [] 0 0
    obtain ⟨new, gone⟩ := inOrder_new ts
    obtain ⟨d', h⟩ := fibers_new ts _ 0 hp g u al new
    unfold items
    exact ⟨d', h.toNew, h.fresh, gone, (fibers_ordered ts _ 0 m al keys).1⟩
termination_by ts => (sizeOf ts, 1)
theorem level_new : ∀ (t : Tree) {d : Dom} {m : Made}, t.Proper → d.Good → Unused d m.next →
    ∃ d', Made.New d m d' (level false [] t m).2.2 (level false [] t m).1 ∧ AreFresh (level false [] t m).1 ∧ (level false [] t m).2.1 = [] ∧ Ordered (level false [] t m).1
  | .list ts, d, m, hp, g, u => by unfold Tree.Proper at hp; unfold level; exact items_new ts hp.1 hp.2 g u
  | .nothing, d, m, hp, g, u => by unfold level; exact one_new _ hp g u (fiber_new _ _ hp g u (single_some ..) fun q e => ((single_new _).1 q (by rw [e]; exact List.mem_cons_self)).1)
  | .bool _, d, m, hp, g, u => by unfold level; exact one_new _ hp g u (fiber_new _ _ hp g u (single_some ..) fun q e => ((single_new _).1 q (by rw [e]; exact List.mem_cons_self)).1)
  | .text _, d, m, hp, g, u => by unfold level; exact one_new _ hp g u (fiber_new _ _ hp g u (single_some ..) fun q e => ((single_new _).1 q (by rw [e]; exact List.mem_cons_self)).1)
  | .number _, d, m, hp, g, u => by unfold level; exact one_new _ hp g u (fiber_new _ _ hp g u (single_some ..) fun q e => ((single_new _).1 q (by rw [e]; exact List.mem_cons_self)).1)
  | .fragment k c, d, m, hp, g, u => by unfold level; exact one_new _ hp g u (fiber_new (.fragment k c) _ hp g u (single_some ..) fun q e => ((single_new _).1 q (by rw [e]; exact List.mem_cons_self)).1)
  | .element a b c e, d, m, hp, g, u => by unfold level; exact one_new _ hp g u (fiber_new (.element a b c e) _ hp g u (single_some ..) fun q e => ((single_new _).1 q (by rw [e]; exact List.mem_cons_self)).1)
termination_by t => (sizeOf t, 2)
theorem children_new : ∀ (t : Tree) {d : Dom} {m : Made}, t.Proper → d.Good → Unused d m.next →
    ∃ d', Made.New d m d' (children false [] t m).2.2 (children false [] t m).1 ∧ AreFresh (children false [] t m).1 ∧ (children false [] t m).2.1 = [] ∧ Ordered (children false [] t m).1
  | .fragment none c, d, m, hp, g, u => by unfold Tree.Proper at hp; unfold children; exact level_new c hp g u
  | .fragment (some k) c, d, m, hp, g, u => by unfold children; exact level_new (.fragment (some k) c) hp g u
  | .list ts, d, m, hp, g, u => by unfold children; exact level_new (.list ts) hp g u
  | .nothing, d, m, hp, g, u => by unfold children; exact level_new _ hp g u
  | .bool _, d, m, hp, g, u => by unfold children; exact level_new _ hp g u
  | .text _, d, m, hp, g, u => by unfold children; exact level_new _ hp g u
  | .number _, d, m, hp, g, u => by unfold children; exact level_new _ hp g u
  | .element a b c e, d, m, hp, g, u => by unfold children; exact level_new (.element a b c e) hp g u
termination_by t => (sizeOf t, 3)
/-- One child of something new. -/
theorem one_new (t : Tree) {d : Dom} {m : Made} (_ : t.Proper) (_ : d.Good) (_ : Unused d m.next)
    (h : ∃ d', Made.New d m d' (fiber (single false [] t).1 t m).2 (fiber (single false [] t).1 t m).1.toList ∧
      ((∀ q, (single false [] t).1 = some q → q.isPlaced = false) → AreFresh (fiber (single false [] t).1 t m).1.toList) ∧
      ((∀ q, (single false [] t).1 = some q → q.isPlaced = true) → Topmost d' (fiber (single false [] t).1 t m).1.toList)) :
    ∃ d', Made.New d m d' (fiber (single false [] t).1 t m).2 (fiber (single false [] t).1 t m).1.toList ∧ AreFresh (fiber (single false [] t).1 t m).1.toList ∧ (single false [] t).2 = [] ∧
      Ordered (fiber (single false [] t).1 t m).1.toList := by
  obtain ⟨d', h, fr, -⟩ := h
  exact ⟨d', h, fr fun q e => ((single_new t).1 q (by rw [e]; exact List.mem_cons_self)).2, (single_new t).2, ordered_one _⟩
end

/-! ## Fibers that stay -/

/-- The nodes of fibers that stay are in the numbers of before, and those that are new behind them. `old` are the nodes that the fibers of before have. -/
def FromOld (old : List Nat) (a b : Nat) (ns : List Nat) : Prop := ∀ n ∈ ns, n ∈ old ∨ (a ≤ n ∧ n < b)

/-- What the first pass has made of some fibers of before, in the node `p`. Of the nodes that are at the level of `p`, those that aren't moved are `stayOf fs`, and all others of before are in `gone` or in
`leaveOf fs`. -/
structure Updated (d : Dom) (p : Nat) (m : Made) (old : List Fiber) (d' : Dom) (m' : Made) (fs gone : List Fiber) : Prop where
  makes : Makes d m d' m'
  ready : AllReady d' p fs
  tracked : AreTracked fs
  nodup : (hostsOf gone ++ nodesAll fs).Nodup
  from_ : FromOld (liveOf old) m.next m'.next (hostsOf gone ++ nodesAll fs)
  sound : AllSound fs
  split : (hostsOf old).Perm (hostsOf gone ++ stayOf fs ++ leaveOf fs)
  order : (stayOf fs).Sublist (hostsOf old)

theorem hostsOf_append (fs gs : List Fiber) : hostsOf (fs ++ gs) = hostsOf fs ++ hostsOf gs := by
  induction fs with
  | nil => unfold hostsOf; rfl
  | cons f fs ih =>
    show f.hosts ++ hostsOf (fs ++ gs) = (f.hosts ++ hostsOf fs) ++ hostsOf gs
    rw [ih, List.append_assoc]

theorem hostsOf_perm {fs gs : List Fiber} (h : fs.Perm gs) : (hostsOf fs).Perm (hostsOf gs) := by
  have is (fs : List Fiber) : hostsOf fs = fs.flatMap Fiber.hosts := by
    induction fs with
    | nil => unfold hostsOf; rfl
    | cons f fs ih => show f.hosts ++ hostsOf fs = _; rw [ih]; rfl
  rw [is, is]; exact h.flatMap_right _

theorem liveOf_perm {fs gs : List Fiber} (h : fs.Perm gs) : (liveOf fs).Perm (liveOf gs) := by
  have is (fs : List Fiber) : liveOf fs = fs.flatMap Fiber.live := by
    induction fs with
    | nil => unfold liveOf; rfl
    | cons f fs ih => show f.live ++ liveOf fs = _; rw [ih]; rfl
  rw [is, is]; exact h.flatMap_right _

theorem mem_live {fs : List Fiber} {f : Fiber} (h : f ∈ fs) : ∀ x ∈ f.live, x ∈ liveOf fs := by
  induction fs with
  | nil => cases h
  | cons g fs ih =>
    intro x hx
    unfold liveOf
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (ih h x hx)

theorem mem_done {d : Dom} {a : Option Nat} {fs : List Fiber} {f : Fiber} (h : f ∈ fs) (hd : AllDone d a fs) : f.Done d a := by
  induction fs with
  | nil => cases h
  | cons g fs ih =>
    unfold AllDone at hd
    rcases List.mem_cons.1 h with rfl | h
    · exact hd.1
    · exact ih h hd.2

theorem mem_sound {fs : List Fiber} {f : Fiber} (h : f ∈ fs) (hd : AllSound fs) : f.Sound := by
  induction fs with
  | nil => cases h
  | cons g fs ih =>
    unfold AllSound at hd
    rcases List.mem_cons.1 h with rfl | h
    · exact hd.1
    · exact ih h hd.2

theorem nodup_live {fs : List Fiber} {f : Fiber} (h : f ∈ fs) (nodup : (liveOf fs).Nodup) : f.live.Nodup := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem h
  rw [liveOf_append] at nodup
  have := (List.nodup_append.1 nodup).2.1
  unfold liveOf at this
  exact (List.nodup_append.1 this).1

theorem filter_of_sublist {as bs : List Nat} (h : as.Sublist bs) : bs.Nodup → bs.filter (as.contains ·) = as := by
  induction h with
  | slnil => intro _; rfl
  | @cons l₁ l₂ a h ih =>
    intro n
    obtain ⟨na, n⟩ := List.nodup_cons.1 n
    have : a ∉ l₁ := fun m => na (h.subset m)
    rw [List.filter_cons_of_neg (by simpa using this)]; exact ih n
  | @cons_cons l₁ l₂ a h ih =>
    intro n
    obtain ⟨na, n⟩ := List.nodup_cons.1 n
    rw [List.filter_cons_of_pos (by simp)]
    refine congrArg (a :: ·) ((List.filter_congr fun x hx => ?_).trans (ih n))
    have : x ≠ a := fun e => na (e ▸ hx)
    simp [this]

/-- What the first pass has made of some children: `used` are the fibers of before that stay, and `kept` those of them that aren't moved. -/
structure Step (d : Dom) (p : Nat) (m : Made) (used kept : List Fiber) (d' : Dom) (m' : Made) (fs : List Fiber) : Prop where
  makes : Makes d m d' m'
  ready : AllReady d' p fs
  tracked : AreTracked fs
  nodup : (nodesAll fs).Nodup
  from_ : FromOld (liveOf used) m.next m'.next (nodesAll fs)
  sound : AllSound fs
  split : (hostsOf used).Perm (stayOf fs ++ leaveOf fs)
  order : (stayOf fs).Sublist (hostsOf kept)

/-- What is so of fibers of before, in the node `p`. -/
structure Olds (d : Dom) (p : Nat) (m : Made) (old : List Fiber) : Prop where
  done : AllDone d (some p) old
  sound : AllSound old
  nodup : (liveOf old).Nodup
  below : ∀ n ∈ liveOf old, n < m.next

theorem stayOf_append (fs gs : List Fiber) : stayOf (fs ++ gs) = stayOf fs ++ stayOf gs := by
  induction fs with
  | nil => unfold stayOf; rfl
  | cons f fs ih => show f.stay ++ stayOf (fs ++ gs) = (f.stay ++ stayOf fs) ++ stayOf gs; rw [ih, List.append_assoc]
theorem leaveOf_append (fs gs : List Fiber) : leaveOf (fs ++ gs) = leaveOf fs ++ leaveOf gs := by
  induction fs with
  | nil => unfold leaveOf; rfl
  | cons f fs ih => show f.leave ++ leaveOf (fs ++ gs) = (f.leave ++ leaveOf fs) ++ leaveOf gs; rw [ih, List.append_assoc]
theorem allReady_append {d : Dom} {p : Nat} {fs gs : List Fiber} (h : AllReady d p fs) (h' : AllReady d p gs) : AllReady d p (fs ++ gs) := by
  induction fs with
  | nil => exact h'
  | cons f fs ih => unfold AllReady at h; show f.Ready d p ∧ _; exact ⟨h.1, ih h.2⟩
theorem areTracked_append {fs gs : List Fiber} (h : AreTracked fs) (h' : AreTracked gs) : AreTracked (fs ++ gs) := by
  induction fs with
  | nil => exact h'
  | cons f fs ih => unfold AreTracked at h; show f.IsTracked ∧ _; exact ⟨h.1, ih h.2⟩

theorem Step.nil {d : Dom} {p : Nat} {m : Made} (g : d.Good) (u : Unused d m.next) : Step d p m [] [] d m [] :=
  ⟨.refl g u, by unfold AllReady; trivial, by unfold AreTracked; trivial, by unfold nodesAll; exact .nil, by unfold nodesAll; exact fun _ h => (nomatch h), by unfold AllSound; trivial,
    by unfold hostsOf stayOf leaveOf; exact .refl _, by unfold stayOf hostsOf; exact .refl _⟩

theorem Step.append {d d' d'' : Dom} {p : Nat} {m m' m'' : Made} {u₁ k₁ u₂ k₂ fs gs : List Fiber} (h : Step d p m u₁ k₁ d' m' fs) (h' : Step d' p m' u₂ k₂ d'' m'' gs) (nodup : (liveOf (u₁ ++ u₂)).Nodup)
    (below : ∀ n ∈ liveOf (u₁ ++ u₂), n < m.next) : Step d p m (u₁ ++ u₂) (k₁ ++ k₂) d'' m'' (fs ++ gs) := by
  rw [liveOf_append] at nodup below
  have up := h.makes.up; have up' := h'.makes.up
  have lt : ∀ x ∈ nodesAll fs, x < m'.next := fun x hx => (h.from_ x hx).elim (fun m => Nat.lt_of_lt_of_le (below x (List.mem_append_left _ m)) up) (·.2)
  refine ⟨h.makes.trans h'.makes, allReady_append (h.ready.keep fun x hx => h'.makes.same x (lt x hx)) h'.ready, areTracked_append h.tracked h'.tracked, ?_, ?_, allSound_append h.sound h'.sound, ?_, ?_⟩
  · rw [nodesAll_append]
    refine List.nodup_append.2 ⟨h.nodup, h'.nodup, fun a ha b hb e => ?_⟩
    subst e
    rcases h'.from_ a hb with hb | hb
    · rcases h.from_ a ha with ha | ha
      · exact (List.nodup_append.1 nodup).2.2 a ha a hb rfl
      · have := below a (List.mem_append_right _ hb); omega
    · have := lt a ha; omega
  · rw [nodesAll_append, liveOf_append]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (h.from_ x hx).elim (fun m => .inl (List.mem_append_left _ m)) fun m => .inr (by omega)
    · exact (h'.from_ x hx).elim (fun m => .inl (List.mem_append_right _ m)) fun m => .inr (by omega)
  · rw [hostsOf_append, stayOf_append, leaveOf_append]
    refine (h.split.append h'.split).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact (List.perm_append_comm_assoc ..).append_left _
  · rw [hostsOf_append, stayOf_append]; exact h.order.append h'.order

/-- The step for one fiber that stays. -/
theorem Step.one {d d' : Dom} {p : Nat} {m m' : Made} {q : Plan} {f g : Fiber} (e : q.old = some f) (makes : Makes d m d' m') (ready : g.Ready d' p) (tracked : g.IsTracked) (nodup : g.nodes.Nodup)
    (from_ : FromOld f.live m.next m'.next g.nodes) (sound : g.Sound) (split : f.hosts.Perm (g.stay ++ g.leave)) (order : g.stay.Sublist f.hosts) (placed : q.isPlaced = true → g.stay = []) :
    Step d p m q.old.toList q.kept.toList d' m' [g] := by
  have n : nodesAll [g] = g.nodes := by simp [nodesAll]
  have st : stayOf [g] = g.stay := by simp [stayOf]
  have le : leaveOf [g] = g.leave := by simp [leaveOf]
  have li : liveOf [f] = f.live := by simp [liveOf]
  have ho : hostsOf [f] = f.hosts := by simp [hostsOf]
  rw [e]
  refine ⟨makes, by simp [AllReady, ready], by simp [AreTracked, tracked], by rw [n]; exact nodup, by rw [n, Option.toList_some, li]; exact from_, by simp [AllSound, sound],
    by rw [st, le, Option.toList_some, ho]; exact split, ?_⟩
  rw [st]
  unfold Plan.kept
  cases hp : q.isPlaced with
  | true => rw [placed hp]; exact List.nil_sublist _
  | false => simp only [Bool.false_eq_true, ite_false, e, Option.toList_some, ho]; exact order

/-- Two lists of fibers in the order of their positions: when all of one are in the other one, it's a part of it. -/
theorem sorted_sublist : ∀ {bs as : List Fiber}, as.Pairwise (fun f g => f.at_.index < g.at_.index) → bs.Pairwise (fun f g => f.at_.index < g.at_.index) → (∀ a ∈ as, a ∈ bs) → as.Sublist bs
  | _, [], _, _, _ => List.nil_sublist _
  | [], a :: as, _, _, h => nomatch h a List.mem_cons_self
  | b :: bs, a :: as, ha, hb, h => by
    obtain ⟨a₁, a₂⟩ := List.pairwise_cons.1 ha
    obtain ⟨b₁, b₂⟩ := List.pairwise_cons.1 hb
    rcases List.mem_cons.1 (h a List.mem_cons_self) with rfl | m
    · refine (sorted_sublist a₂ b₂ fun x hx => ?_).cons_cons _
      rcases List.mem_cons.1 (h x (List.mem_cons_of_mem _ hx)) with rfl | m
      · exact absurd (a₁ _ hx) (Nat.lt_irrefl _)
      · exact m
    · refine (sorted_sublist ha b₂ fun x hx => ?_).cons _
      have lt : b.at_.index < x.at_.index := by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact b₁ _ m
        · exact Nat.lt_trans (b₁ _ m) (a₁ _ hx)
      rcases List.mem_cons.1 (h x hx) with rfl | m
      · exact absurd lt (Nat.lt_irrefl _)
      · exact m

/-- From the plans and the steps to what is so of the whole level. -/
theorem Step.level {d d' : Dom} {p : Nat} {m m' : Made} {old fs gone : List Fiber} {ts : List Tree} {ps : List (Option Plan)} (plan : Planned old 0 ts ps gone) (order : Ordered old) (o : Olds d p m old)
    (h : Step d p m (usedOf ps) (keptOf ps) d' m' fs) : Updated d p m old d' m' fs gone := by
  have live := (liveOf_perm plan.split)
  rw [liveOf_append] at live
  have nodup := live.nodup o.nodup
  have below : ∀ x ∈ liveOf gone ++ liveOf (usedOf ps), x < m.next := fun x hx => o.below x (live.mem_iff.2 hx)
  have up := (hostsOf_live gone)
  refine ⟨h.makes, h.ready, h.tracked, ?_, fun x hx => ?_, h.sound, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨(List.nodup_append.1 nodup).1.sublist up, h.nodup, fun a ha b hb e => ?_⟩
    subst e
    rcases h.from_ a hb with hb | hb
    · exact (List.nodup_append.1 nodup).2.2 a (up.subset ha) a hb rfl
    · have := below a (List.mem_append_left _ (up.subset ha)); omega
  · rcases List.mem_append.1 hx with hx | hx
    · exact .inl (live.mem_iff.2 (List.mem_append_left _ (up.subset hx)))
    · exact (h.from_ x hx).imp (fun m => live.mem_iff.2 (List.mem_append_right _ m)) id
  · refine (hostsOf_perm plan.split).trans ?_
    rw [hostsOf_append, List.append_assoc]; exact h.split.append_left _
  · refine h.order.trans ?_
    have sub : (keptOf ps).Sublist old := by
      refine sorted_sublist ?_ order.sorted fun a ha => plan.split.mem_iff.2 (List.mem_append_right _ ((kept_used ps).subset ha))
      have ne : (old.map (·.at_.index)).Nodup := List.pairwise_map.2 (order.sorted.imp Nat.ne_of_lt)
      have ne := ((plan.split.map (·.at_.index)).nodup ne)
      rw [List.map_append] at ne
      have ne := (List.nodup_append.1 ne).2.1.sublist ((kept_used ps).map _)
      exact (plan.sorted.and (List.pairwise_map.1 ne)).imp fun h => Nat.lt_of_le_of_ne h.1 h.2
    exact sublist_hosts sub
where
  sublist_hosts {fs gs : List Fiber} (h : fs.Sublist gs) : (hostsOf fs).Sublist (hostsOf gs) := by
    induction h with
    | slnil => exact .refl _
    | @cons as bs f _ ih => show (hostsOf as).Sublist (f.hosts ++ hostsOf bs); exact ih.trans (List.sublist_append_right _ _)
    | @cons_cons as bs f _ ih => show (f.hosts ++ hostsOf as).Sublist (f.hosts ++ hostsOf bs); exact (List.Sublist.refl _).append ih

/-- The children of a fiber that stays are fibers of before, too. -/
theorem Olds.inner {d : Dom} {p n : Nat} {m : Made} {at_ : Place} {tag : Units} {props : Props} {o : Option Props} {gone children : List Fiber}
    (h : (Fiber.element at_ n tag props o gone children).Done d (some p)) (sound : (Fiber.element at_ n tag props o gone children).Sound) (nodup : (Fiber.element at_ n tag props o gone children).live.Nodup)
    (below : ∀ x ∈ (Fiber.element at_ n tag props o gone children).live, x < m.next) : Olds d n m children ∧ Ordered children := by
  unfold Fiber.Done at h; unfold Fiber.Sound at sound; unfold Fiber.live at nodup below
  exact ⟨⟨h.2, sound.2.2.2, (List.nodup_cons.1 nodup).2, fun x hx => below x (List.mem_cons_of_mem _ hx)⟩, sound.2.2.1⟩

theorem Olds.inside {d : Dom} {p : Nat} {m : Made} {at_ : Place} {isNew : Bool} {gone children : List Fiber} (h : (Fiber.fragment at_ isNew gone children).Done d (some p))
    (sound : (Fiber.fragment at_ isNew gone children).Sound) (nodup : (Fiber.fragment at_ isNew gone children).live.Nodup) (below : ∀ x ∈ (Fiber.fragment at_ isNew gone children).live, x < m.next) :
    Olds d p m children ∧ Ordered children := by
  unfold Fiber.Done at h; unfold Fiber.Sound at sound; unfold Fiber.live at nodup below
  exact ⟨⟨h, sound.2, nodup, below⟩, sound.1⟩

theorem FromOld.mono {old old' : List Nat} {a b : Nat} {ns : List Nat} (h : FromOld old a b ns) (sub : ∀ x ∈ old, x ∈ old') : FromOld old' a b ns := fun n hn => (h n hn).imp_left (sub n)

/-- A fragment whose children are updated. -/
theorem updated_fragment {d d' : Dom} {p : Nat} {m m' : Made} {q : Plan} {at_ at' : Place} {isNew : Bool} {was wasGone fs gone : List Fiber} (e : q.old = some (.fragment at_ isNew wasGone was))
    (h : Updated d p m was d' m' fs gone) (order : Ordered fs) (placed : at'.isPlaced = q.isPlaced) : Step d p m q.old.toList q.kept.toList d' m' [.fragment at' false gone fs] := by
  refine .one e h.makes (by unfold Fiber.Ready; exact h.ready) (by unfold Fiber.IsTracked; exact h.tracked) (by unfold Fiber.nodes; exact h.nodup) (by unfold Fiber.nodes Fiber.live; exact h.from_)
    (by unfold Fiber.Sound; exact ⟨order, h.sound⟩) ?_ ?_ fun hp => by unfold Fiber.stay; rw [placed, hp]; rfl
  · unfold Fiber.hosts Fiber.stay Fiber.leave
    refine h.split.trans ?_
    cases at'.isPlaced with
    | true =>
      simp only [ite_true, Bool.false_eq_true, ite_false, List.nil_append]
      rw [List.append_assoc, List.append_assoc]; exact List.perm_append_comm.append_left _
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.append_nil]
      rw [List.append_assoc]; exact List.perm_append_comm_assoc ..
  · unfold Fiber.hosts Fiber.stay
    split
    · exact List.nil_sublist _
    · exact h.order

/-- An element whose children are updated. -/
theorem updated_element {d d' : Dom} {p n : Nat} {m m' : Made} {q : Plan} {at_ at' : Place} {tag : Units} {last next : Props} {o : Option Props} {was wasGone fs gone : List Fiber}
    (e : q.old = some (.element at_ n tag last o wasGone was)) (done : (Fiber.element at_ n tag last o wasGone was).Done d (some p)) (sound : (Fiber.element at_ n tag last o wasGone was).Sound)
    (nodup : (Fiber.element at_ n tag last o wasGone was).live.Nodup) (below : n < m.next) (h : Updated d n m was d' m' fs gone) (order : Ordered fs) (apart : Apart next.attributes)
    (only : ∀ v, next.only = some v → fs = [] ∧ v.text?.isSome = true) (placed : at'.isPlaced = q.isPlaced) :
    Step d p m q.old.toList q.kept.toList d' m' [.element at' n tag next (some last) gone fs] := by
  unfold Fiber.Done at done; unfold Fiber.Sound at sound; unfold Fiber.live at nodup
  obtain ⟨as, ha, hn⟩ := done.1
  have nw := (List.nodup_cons.1 nodup).1
  have inner := (List.nodup_cons.1 nodup).2
  refine .one e h.makes ?_ (by unfold Fiber.IsTracked; exact fun e => nomatch e) ?_ ?_ ?_ ?_ ?_ fun hp => by unfold Fiber.stay; rw [placed, hp]; rfl
  · unfold Fiber.Ready
    refine ⟨sound.1, apart, fun hl => ?_, only, ⟨as, _, ha, (h.makes.same n below).trans hn, filter_of_sublist h.order (inner.sublist (hostsOf_live was)), h.split⟩, h.tracked, h.ready⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
    obtain rfl := (sound.2.1 v hv).1
    have := h.split
    unfold hostsOf at this
    have := this.nil_eq.symm
    simp only [List.append_eq_nil_iff] at this
    unfold hostsOf
    exact ⟨this.1.1, this.1.2, this.2⟩
  · unfold Fiber.nodes
    refine List.nodup_cons.2 ⟨fun hm => ?_, h.nodup⟩
    rcases h.from_ n hm with hm | hm
    · exact nw hm
    · omega
  · unfold Fiber.nodes Fiber.live
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl List.mem_cons_self
    · exact (h.from_ x hx).imp_left (List.mem_cons_of_mem _)
  · unfold Fiber.Sound; exact ⟨apart, only, order, h.sound⟩
  · unfold Fiber.hosts Fiber.stay Fiber.leave; cases at'.isPlaced <;> simp
  · unfold Fiber.hosts Fiber.stay; split <;> first | exact List.nil_sublist _ | exact .refl _

/-- A text that stays. -/
theorem updated_text {d : Dom} (g : d.Good) {p n : Nat} {m : Made} (u : Unused d m.next) {q : Plan} {at_ at' : Place} {data s : Units} {o : Option Units} (e : q.old = some (.text at_ n data o))
    (done : (Fiber.text at_ n data o).Done d (some p)) (placed : at'.isPlaced = q.isPlaced) : Step d p m q.old.toList q.kept.toList d m [.text at' n s (some data)] := by
  unfold Fiber.Done at done
  refine .one e (.refl g u) (by unfold Fiber.Ready; exact done) (by unfold Fiber.IsTracked; exact fun e => nomatch e) (by simp [Fiber.nodes]) (by simp [Fiber.nodes, Fiber.live, FromOld])
    (by unfold Fiber.Sound; trivial) ?_ ?_ fun hp => by unfold Fiber.stay; rw [placed, hp]; rfl
  · unfold Fiber.hosts Fiber.stay Fiber.leave; cases at'.isPlaced <;> simp
  · unfold Fiber.hosts Fiber.stay; split <;> first | exact List.nil_sublist _ | exact .refl _

/-- Something new as a step: no fiber of before is used. -/
theorem Made.New.step {d d' : Dom} {p : Nat} {m m' : Made} {q : Option Plan} {fs : List Fiber} (h : Made.New d m d' m' fs) (top : Topmost d' fs) (new : q.bind Plan.old = none) :
    Step d p m (q.bind Plan.old).toList (q.bind Plan.kept).toList d' m' fs := by
  have kept : q.bind Plan.kept = none := by
    cases q with
    | none => rfl
    | some q => simp only [Option.bind_some] at new ⊢; unfold Plan.kept; rw [new]; split <;> rfl
  rw [new, kept]
  refine ⟨h.makes, top.ready p, top.tracked, by rw [h.nodes]; exact h.nodup, by rw [h.nodes]; exact fun n hn => .inr (h.within n hn), h.sound, ?_, ?_⟩
  · rw [top.stay, top.leave]; unfold hostsOf; exact .refl _
  · rw [top.stay]; exact List.nil_sublist _

/-- What is so of the fiber of before that a child has. -/
structure HasOld (d : Dom) (p : Nat) (m : Made) (t : Tree) (q : Plan) (f : Fiber) : Prop where
  form : ∃ key, formOf t = some (f.form, key)
  done : f.Done d (some p)
  sound : f.Sound
  nodup : f.live.Nodup
  below : ∀ x ∈ f.live, x < m.next

theorem Olds.has {d : Dom} {p : Nat} {m : Made} {old : List Fiber} (o : Olds d p m old) {t : Tree} {q : Plan} {f : Fiber} (form : ∃ key, formOf t = some (f.form, key)) (mem : f ∈ old) : HasOld d p m t q f :=
  ⟨form, mem_done mem o.done, mem_sound mem o.sound, nodup_live mem o.nodup, fun x hx => o.below x (mem_live mem x hx)⟩

theorem rightDone {d : Dom} {a : Option Nat} {fs gs : List Fiber} (h : AllDone d a (fs ++ gs)) : AllDone d a gs := by
  induction fs with
  | nil => exact h
  | cons f fs ih => exact ih (show f.Done d a ∧ _ from h).2
theorem rightSound {fs gs : List Fiber} (h : AllSound (fs ++ gs)) : AllSound gs := by
  induction fs with
  | nil => exact h
  | cons f fs ih => exact ih (show f.Sound ∧ _ from h).2

theorem allDone_of {d : Dom} {a : Option Nat} {fs : List Fiber} (h : ∀ f ∈ fs, f.Done d a) : AllDone d a fs := by
  induction fs with
  | nil => unfold AllDone; trivial
  | cons f fs ih => unfold AllDone; exact ⟨h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩
theorem allSound_of {fs : List Fiber} (h : ∀ f ∈ fs, f.Sound) : AllSound fs := by
  induction fs with
  | nil => unfold AllSound; trivial
  | cons f fs ih => unfold AllSound; exact ⟨h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-- The fibers that stay are some of those of before. -/
theorem usedOlds {d : Dom} {p : Nat} {m : Made} {old gone used : List Fiber} (o : Olds d p m old) (split : old.Perm (gone ++ used)) : Olds d p m used := by
  have live := liveOf_perm split
  rw [liveOf_append] at live
  have mem : ∀ f ∈ used, f ∈ old := fun f hf => split.mem_iff.2 (List.mem_append_right _ hf)
  exact ⟨allDone_of fun f hf => mem_done (mem f hf) o.done, allSound_of fun f hf => mem_sound (mem f hf) o.sound, (List.nodup_append.1 (live.nodup o.nodup)).2.1,
    fun x hx => o.below x (live.mem_iff.2 (List.mem_append_right _ hx))⟩

theorem one_has {d : Dom} {p : Nat} {m : Made} {old : List Fiber} (t : Tree) (o : Olds d p m old) (order : Ordered old) :
    ∀ r, (single true old t).1 = some r → (r.old = none → r.isPlaced = true) ∧ ∀ f, r.old = some f → HasOld d p m t r f := by
  intro r e
  have plan := single_planned t order
  obtain ⟨a, b⟩ := plan.fit.1 r e
  refine ⟨a, fun f hf => o.has (b f hf) (plan.split.mem_iff.2 (List.mem_append_right _ ?_))⟩
  rw [usedOf_cons, e]; simp [hf]

theorem one_step {d : Dom} {p : Nat} {m : Made} {old : List Fiber} (t : Tree) (o : Olds d p m old) (order : Ordered old)
    (h : ∃ d', Step d p m ((single true old t).1.bind Plan.old).toList ((single true old t).1.bind Plan.kept).toList d' (fiber (single true old t).1 t m).2 (fiber (single true old t).1 t m).1.toList) :
    ∃ d', Updated d p m old d' (fiber (single true old t).1 t m).2 (fiber (single true old t).1 t m).1.toList (single true old t).2 ∧ Ordered (fiber (single true old t).1 t m).1.toList := by
  obtain ⟨d', h⟩ := h
  refine ⟨d', Step.level (single_planned t order) order o ?_, ordered_one _⟩
  rw [usedOf_cons, keptOf_cons]
  have u : usedOf [] = [] := rfl
  have k : keptOf [] = [] := rfl
  rw [u, k, List.append_nil, List.append_nil]; exact h

mutual
/-- spec 031 FR9: what the first pass makes of one child, with a fiber of before or without. -/
theorem fiber_step : ∀ (t : Tree) (q : Option Plan) {d : Dom} {p : Nat} {m : Made}, t.Proper → d.Good → Unused d m.next → q.isSome = (formOf t).isSome →
    (∀ r, q = some r → (r.old = none → r.isPlaced = true) ∧ ∀ f, r.old = some f → HasOld d p m t r f) →
    ∃ d', Step d p m (q.bind Plan.old).toList (q.bind Plan.kept).toList d' (fiber q t m).2 (fiber q t m).1.toList
  | t, q, d, p, m, hp, g, u, shown, has => by
    cases hq : q.bind Plan.old with
    | none =>
      obtain ⟨d', h, -, top⟩ := fiber_new t q hp g u shown fun r e => by rw [e] at hq; exact hq
      exact ⟨d', by rw [← hq]; exact h.step (top fun r e => (has r e).1 (by rw [e] at hq; exact hq)) hq⟩
    | some f =>
      cases q with
      | none => cases hq
      | some r =>
        have hq : r.old = some f := hq
        have h := (has r rfl).2 f hq
        show ∃ d', Step d p m (some f).toList r.kept.toList d' _ _
        rw [← hq]
        obtain ⟨key, hf⟩ := h.form
        cases t with
        | nothing => simp [formOf] at hf
        | bool => simp [formOf] at hf
        | text s =>
          have e : f.form = .text := by simp only [formOf] at hf; split at hf <;> simp at hf; exact hf.1.symm
          cases f <;> simp [Fiber.form] at e
          unfold fiber; simp only [hq, Option.toList_some]
          exact ⟨d, by rw [← Option.toList_some, ← hq]; exact updated_text g u hq h.done rfl⟩
        | number x =>
          have e : f.form = .text := by simp [formOf] at hf; exact hf.1.symm
          cases f <;> simp [Fiber.form] at e
          unfold fiber; simp only [hq, Option.toList_some]
          exact ⟨d, by rw [← Option.toList_some, ← hq]; exact updated_text g u hq h.done rfl⟩
        | list ts =>
          have e : f.form = .fragment := by simp [formOf] at hf; exact hf.1.symm
          cases f <;> simp [Fiber.form] at e
          next at_ isNew wasGone was =>
          unfold Tree.Proper at hp
          obtain ⟨o, order⟩ := Olds.inside h.done h.sound h.nodup h.below
          obtain ⟨d', up, order'⟩ := items_step ts hp.1 hp.2 g u o order
          unfold fiber; simp only [hq, Option.toList_some, Option.isSome_some, Option.isNone_some, Option.elim_some, Fiber.children]
          exact ⟨d', by rw [← Option.toList_some, ← hq]; exact updated_fragment hq up order' rfl⟩
        | fragment k content =>
          have e : f.form = .fragment := by simp [formOf] at hf; exact hf.1.symm
          cases f <;> simp [Fiber.form] at e
          next at_ isNew wasGone was =>
          unfold Tree.Proper at hp
          obtain ⟨o, order⟩ := Olds.inside h.done h.sound h.nodup h.below
          obtain ⟨d', up, order'⟩ := children_step content hp g u o order
          unfold fiber; simp only [hq, Option.toList_some, Option.isSome_some, Option.isNone_some, Option.elim_some, Fiber.children]
          exact ⟨d', by rw [← Option.toList_some, ← hq]; exact updated_fragment hq up order' rfl⟩
        | element tag k attributes content =>
          have e : f.form = .element tag := by simp [formOf] at hf; exact hf.1.symm
          obtain ⟨at_, n, tag', last, o', wasGone, was, rfl⟩ : ∃ at_ n tag' last o' wasGone was, f = .element at_ n tag' last o' wasGone was := by
            cases f <;> simp [Fiber.form] at e
            exact ⟨_, _, _, _, _, _, _, rfl⟩
          simp only [Fiber.form, Form.element.injEq] at e
          subst e
          unfold Tree.Proper at hp
          obtain ⟨o, order⟩ := Olds.inner h.done h.sound h.nodup h.below
          have below : n < m.next := h.below n (by unfold Fiber.live; exact List.mem_cons_self)
          unfold fiber; simp only [hq, Option.toList_some, Option.isSome_some, Option.elim_some, Fiber.children]
          cases only : onlyOf content with
          | some v =>
            simp only [Option.isSome_some, ite_true]
            refine ⟨d, ?_⟩
            rw [← Option.toList_some, ← hq]
            refine updated_element hq h.done h.sound h.nodup below ?_ ⟨.nil, .nil⟩ hp.1 (fun w hw => ⟨rfl, by cases hw; exact onlyOf_proper only⟩) rfl
            refine ⟨.refl g u, by unfold AllReady; trivial, by unfold AreTracked; trivial, ?_, ?_, by unfold AllSound; trivial, ?_, by unfold stayOf; exact List.nil_sublist _⟩
            · unfold nodesAll; rw [List.append_nil]; exact o.nodup.sublist (hostsOf_live was)
            · unfold nodesAll; rw [List.append_nil]; exact fun x hx => .inl ((hostsOf_live was).subset hx)
            · unfold stayOf leaveOf; simp
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
            obtain ⟨d', up, order'⟩ := children_step content hp.2 g u o order
            exact ⟨d', by rw [← Option.toList_some, ← hq]; exact updated_element hq h.done h.sound h.nodup below up order' hp.1 (fun w hw => nomatch hw) rfl⟩
termination_by t => (sizeOf t, 1)
theorem fibers_step : ∀ (ts : List Tree) (ps : List (Option Plan)) (index : Nat) {d : Dom} {p : Nat} {m : Made}, AreProper ts → d.Good → Unused d m.next → Aligned index ps ts → Fit ps ts →
    Olds d p m (usedOf ps) → ∃ d', Step d p m (usedOf ps) (keptOf ps) d' (fibers ps ts m).2 (fibers ps ts m).1
  | [], ps, _, d, p, m, _, g, u, al, _, _ => by
    cases ps with
    | nil => unfold fibers; exact ⟨d, .nil g u⟩
    | cons => exact al.elim
  | t :: ts, [], _, _, _, _, _, _, _, h, _, _ => h.elim
  | t :: ts, q :: ps, index, d, p, m, hp, g, u, al, fit, o => by
    unfold AreProper at hp
    obtain ⟨h₁, -, h₃⟩ := aligned_cons al
    obtain ⟨one, rest⟩ := fit
    rw [usedOf_cons] at o ⊢
    rw [keptOf_cons]
    obtain ⟨d₁, s₁⟩ := fiber_step t q hp.1 g u h₁ fun r e => ⟨(one r e).1, fun f hf => o.has ((one r e).2 f hf) (List.mem_append_left _ (by rw [e]; simp [hf]))⟩
    have nodup := o.nodup
    have below := o.below
    have live : ∀ x ∈ liveOf (usedOf ps), x ∈ liveOf ((q.bind Plan.old).toList ++ usedOf ps) := fun x hx => by rw [liveOf_append]; exact List.mem_append_right _ hx
    have o₂ : Olds d₁ p (fiber q t m).2 (usedOf ps) := by
      have hd := o.done
      refine ⟨AllDone.live (rightDone hd) fun x hx => s₁.makes.same x (below x (live x hx)), rightSound o.sound, ?_, fun x hx => Nat.lt_of_lt_of_le (below x (live x hx)) s₁.makes.up⟩
      rw [liveOf_append] at nodup; exact (List.nodup_append.1 nodup).2.1
    obtain ⟨d₂, s₂⟩ := fibers_step ts ps (index + 1) hp.2 s₁.makes.good s₁.makes.unused h₃ rest o₂
    unfold fibers
    exact ⟨d₂, s₁.append s₂ nodup below⟩
termination_by ts => (sizeOf ts, 0)
theorem items_step : ∀ (ts : List Tree) {d : Dom} {p : Nat} {m : Made} {old : List Fiber}, (keysOf ts).Nodup → AreProper ts → d.Good → Unused d m.next → Olds d p m old → Ordered old →
    ∃ d', Updated d p m old d' (items true old ts m).2.2 (items true old ts m).1 (items true old ts m).2.1 ∧ Ordered (items true old ts m).1
  | ts, d, p, m, old, keys, hp, g, u, o, order => by
    have al := inOrder_aligned true ts old 0 0
    have plan := inOrder_planned ts old 0 0 order
    have live := liveOf_perm plan.split
    rw [liveOf_append] at live
    have o' : Olds d p m (usedOf (inOrder true 0 0 old ts).1) := usedOlds o plan.split
    obtain ⟨d', h⟩ := fibers_step ts _ 0 hp g u al plan.fit o'
    unfold items
    exact ⟨d', h.level plan order o, (fibers_ordered ts _ 0 m al keys).1⟩
termination_by ts => (sizeOf ts, 1)
theorem level_step : ∀ (t : Tree) {d : Dom} {p : Nat} {m : Made} {old : List Fiber}, t.Proper → d.Good → Unused d m.next → Olds d p m old → Ordered old →
    ∃ d', Updated d p m old d' (level true old t m).2.2 (level true old t m).1 (level true old t m).2.1 ∧ Ordered (level true old t m).1
  | .list ts, d, p, m, old, hp, g, u, o, order => by unfold Tree.Proper at hp; unfold level; exact items_step ts hp.1 hp.2 g u o order
  | .nothing, d, p, m, old, hp, g, u, o, order => by unfold level; exact one_step _ o order (fiber_step _ _ hp g u (single_some ..) (one_has _ o order))
  | .bool _, d, p, m, old, hp, g, u, o, order => by unfold level; exact one_step _ o order (fiber_step _ _ hp g u (single_some ..) (one_has _ o order))
  | .text _, d, p, m, old, hp, g, u, o, order => by unfold level; exact one_step _ o order (fiber_step _ _ hp g u (single_some ..) (one_has _ o order))
  | .number _, d, p, m, old, hp, g, u, o, order => by unfold level; exact one_step _ o order (fiber_step _ _ hp g u (single_some ..) (one_has _ o order))
  | .fragment k c, d, p, m, old, hp, g, u, o, order => by unfold level; exact one_step _ o order (fiber_step (.fragment k c) _ hp g u (single_some ..) (one_has _ o order))
  | .element a b c e, d, p, m, old, hp, g, u, o, order => by unfold level; exact one_step _ o order (fiber_step (.element a b c e) _ hp g u (single_some ..) (one_has _ o order))
termination_by t => (sizeOf t, 2)
theorem children_step : ∀ (t : Tree) {d : Dom} {p : Nat} {m : Made} {old : List Fiber}, t.Proper → d.Good → Unused d m.next → Olds d p m old → Ordered old →
    ∃ d', Updated d p m old d' (children true old t m).2.2 (children true old t m).1 (children true old t m).2.1 ∧ Ordered (children true old t m).1
  | .fragment none c, d, p, m, old, hp, g, u, o, order => by unfold Tree.Proper at hp; unfold children; exact level_step c hp g u o order
  | .fragment (some k) c, d, p, m, old, hp, g, u, o, order => by unfold children; exact level_step (.fragment (some k) c) hp g u o order
  | .list ts, d, p, m, old, hp, g, u, o, order => by unfold children; exact level_step (.list ts) hp g u o order
  | .nothing, d, p, m, old, hp, g, u, o, order => by unfold children; exact level_step _ hp g u o order
  | .bool _, d, p, m, old, hp, g, u, o, order => by unfold children; exact level_step _ hp g u o order
  | .text _, d, p, m, old, hp, g, u, o, order => by unfold children; exact level_step _ hp g u o order
  | .number _, d, p, m, old, hp, g, u, o, order => by unfold children; exact level_step _ hp g u o order
  | .element a b c e, d, p, m, old, hp, g, u, o, order => by unfold children; exact level_step (.element a b c e) hp g u o order
termination_by t => (sizeOf t, 3)
end

/-! ## All renders -/

/-- What is so between two renders: the page and what React has of it belong together. `0` is the container. -/
structure Root.On (root : Root) (d : Dom) : Prop where
  good : d.Good
  unused : Unused d root.next
  first : 0 < root.next
  olds : Olds d 0 { ops := [], next := root.next } root.fibers
  order : Ordered root.fibers
  /-- As long as React has no fibers, something else can be in the container. -/
  container : ∃ tag as own, d 0 = some ⟨none, .element tag as own (hostsOf root.fibers)⟩ ∧ (root.fibers ≠ [] → own = []) ∧ 0 ∉ liveOf root.fibers

theorem container_on (before : List Node) : Root.On {} (container before) := by
  have out : ∀ n, n ≠ 0 → container before n = none := fun n h => ite_eq_right h
  have at0 : container before 0 = some ⟨none, .element "div" [] before []⟩ := rfl
  refine ⟨⟨fun {p above tag as own cs} h => ?_, fun {n p w} h => ?_⟩, fun m hm => out m (by simp only at hm; omega), by simp, ?_, ⟨.nil, .nil⟩, ?_⟩
  · by_cases e : p = 0
    · subst e; rw [at0] at h; cases h; exact ⟨.nil, fun _ h => nomatch h⟩
    · rw [out p e] at h; cases h
  · by_cases e : n = 0
    · subst e; rw [at0] at h; cases h
    · rw [out n e] at h; cases h
  · exact ⟨by unfold AllDone; trivial, by unfold AllSound; trivial, by unfold liveOf; exact .nil, by unfold liveOf; exact fun _ h => nomatch h⟩
  · exact ⟨_, _, _, at0.trans (by unfold hostsOf; rfl), fun h => absurd rfl h, by unfold liveOf; exact fun h => nomatch h⟩

/-- The nodes that stay and that the fibers have are still where they were, for what comes after the second pass. -/
theorem AllDone.hosts_in {d : Dom} (g : d.Good) {p : Nat} {above : Option Nat} {tag : Units} {as : List Attribute} {own : List Node} {cs : List Nat} {fs : List Fiber} (h : AllDone d (some p) fs)
    (hp : d p = some ⟨above, .element tag as own cs⟩) : ∀ x ∈ hostsOf fs, x ∈ cs := fun x hx => by
  obtain ⟨w, hw⟩ := h.host x hx
  obtain ⟨_, _, _, _, _, e, m⟩ := g.up hw
  rw [hp] at e; cases e; exact m

/-- spec 031 FR9: one render. The operations run, and the page has the nodes of the tree. -/
theorem render_right {root : Root} {d : Dom} (h : root.On d) {t : Tree} (proper : t.Proper) :
    ∃ d', Runs (root.render t).2 d d' ∧ (root.render t).1.On d' ∧ ∃ tag as ns, d' 0 = some ⟨none, .element tag as [] ns⟩ ∧ HasAll d' ns (nodes t) := by
  obtain ⟨tag, as, own, h0, empty, zero⟩ := h.container
  -- the first pass
  obtain ⟨d₁, up, order⟩ := children_step t (m := { ops := [], next := root.next }) proper h.good h.unused h.olds h.order
  have shows := children_shows t true root.fibers { ops := [], next := root.next }
  unfold Root.render
  generalize children true root.fibers t { ops := [], next := root.next } = r at up order shows
  obtain ⟨fs, gone, m⟩ := r
  simp only at up order shows ⊢
  obtain ⟨⟨ops, e, run₁⟩, g₁, u₁, le, same⟩ := up.makes
  simp only [List.nil_append] at e
  have h₁ : d₁ 0 = some ⟨none, .element tag as own (hostsOf root.fibers)⟩ := (same 0 h.first).trans h0
  have zero' : 0 ∉ hostsOf gone ++ nodesAll fs := fun hm => by
    rcases up.from_ 0 hm with hm | hm
    · exact zero hm
    · have := h.first; simp only at hm; omega
  have fresh : ∀ x ∈ hostsOf gone ++ nodesAll fs, x ≠ 0 := fun x hx e => zero' (e ▸ hx)
  -- what was there before React
  have clear : ∃ d₂, Runs (if root.fibers.isEmpty then [.content 0 []] else []) d₁ d₂ ∧ d₂.Good ∧ d₂ 0 = some ⟨none, .element tag as [] (hostsOf root.fibers)⟩ ∧ ∀ x, x ≠ 0 → d₂ x = d₁ x := by
    cases hf : root.fibers with
    | nil =>
      rw [hf] at h₁
      unfold hostsOf at h₁ ⊢
      obtain ⟨d₂, r, g, h, o⟩ := content_run g₁ h₁ []
      exact ⟨d₂, r, g, h, o⟩
    | cons f rest =>
      have : own = [] := empty (by rw [hf]; exact List.cons_ne_nil _ _)
      subst this
      rw [hf] at h₁
      exact ⟨d₁, rfl, g₁, h₁, fun _ _ => rfl⟩
  obtain ⟨d₂, run₂, g₂, h₂, o₂⟩ := clear
  -- the second pass
  have levels : (hostsOf gone ++ levelOf fs).Nodup := up.nodup.sublist ((List.Sublist.refl _).append (levelOf_sublist fs))
  have nodup := (g₂.down h₂).1
  obtain ⟨c₁, e₁, e₂⟩ := order_of nodup levels (filter_of_sublist up.order nodup) up.split up.tracked
  obtain ⟨d₃, run₃, g₃, h₃, o₃⟩ := drops_run g₂ h₂ e₁ fun hm => zero' (List.mem_append_left _ hm)
  obtain ⟨_, nc, apart⟩ := List.nodup_append.1 up.nodup
  have same₃ : ∀ x ∈ nodesAll fs, d₃ x = d₁ x := fun x hx =>
    (o₃ x (fresh x (List.mem_append_right _ hx)) fun hm => apart x hm x hx rfl).trans (o₂ x (fresh x (List.mem_append_right _ hx)))
  have free : Free d₃ (nodesAll fs) 0 := fun a ha hm => by
    cases ha with
    | self => exact zero' (List.mem_append_right _ hm)
    | up e _ => rw [show d₃ 0 = _ from h₃] at e; cases e
  obtain ⟨d₄, run₄, g₄, h₄, done, o₄⟩ := commitAll_right fs g₃ h₃ (up.ready.keep same₃) up.tracked nc free e₂
  have out : ∀ x, x ≠ 0 → x ∉ hostsOf gone ++ nodesAll fs → d₄ x = d₁ x := fun x hx hm => by
    simp only [List.mem_append, not_or] at hm
    rw [o₄ x hx hm.2, o₃ x hx hm.1, o₂ x hx]
  have live : ∀ x ∈ liveOf fs, x ∈ hostsOf gone ++ nodesAll fs := fun x hx => List.mem_append_right _ ((liveOf_nodes fs).subset hx)
  have below : ∀ x ∈ hostsOf gone ++ nodesAll fs, x < m.next := fun x hx => by
    rcases up.from_ x hx with hm | hm
    · have := h.olds.below x hm; simp only at this le; omega
    · exact hm.2
  refine ⟨d₄, ?_, ⟨g₄, fun x hx => ?_, Nat.lt_of_lt_of_le h.first le, ⟨done, up.sound, nc.sublist (liveOf_nodes fs), fun x hx => below x (live x hx)⟩, order, ⟨tag, as, [], h₄, fun _ => rfl, fun hm => zero' (live 0 hm)⟩⟩, tag, as, _, h₄, ?_⟩
  · rw [e]; exact ((run₁.append run₂).append run₃).append run₄
  · simp only at hx
    rw [out x (fun e => by have := h.first; simp only at le; omega) fun hm => by have := below x hm; omega]
    exact u₁ x hx
  · rw [← shows]; exact done.has

/-- Renders one tree after the other into the same root, from one page to another one. -/
def RendersTo : List Tree → Root → Dom → Root → Dom → Prop
  | [], root, d, root', d' => root = root' ∧ d = d'
  | t :: ts, root, d, root', d' => ∃ e, Runs (root.render t).2 d e ∧ RendersTo ts (root.render t).1 e root' d'

/-- spec 031 FR9: **render any trees one after the other, and the page has the nodes of the last one**, as after a first render. The DOM throws no error, whatever was in the container before and however
the trees have changed. Only the attributes of an element can be in another order (`Has`). -/
theorem renders_right (before : List Node) (ts : List Tree) (t : Tree) (proper : ∀ u ∈ ts ++ [t], u.Proper) :
    ∃ root d, RendersTo (ts ++ [t]) {} (container before) root d ∧ ∃ tag as ns, d 0 = some ⟨none, .element tag as [] ns⟩ ∧ HasAll d ns (nodes t) := by
  have all : ∀ (ts : List Tree) (root : Root) (d : Dom), root.On d → (∀ u ∈ ts ++ [t], u.Proper) →
      ∃ root' d', RendersTo (ts ++ [t]) root d root' d' ∧ ∃ tag as ns, d' 0 = some ⟨none, .element tag as [] ns⟩ ∧ HasAll d' ns (nodes t) := by
    intro ts
    induction ts with
    | nil =>
      intro root d h proper
      obtain ⟨d', r, -, has⟩ := render_right h (proper t (by simp))
      exact ⟨_, d', ⟨d', r, rfl, rfl⟩, has⟩
    | cons u ts ih =>
      intro root d h proper
      obtain ⟨e, r, on_, -⟩ := render_right h (proper u (by simp))
      obtain ⟨root', d', rest, has⟩ := ih _ e on_ fun v hv => proper v (List.mem_cons_of_mem _ hv)
      exact ⟨root', d', ⟨e, r, rest⟩, has⟩
  exact all ts {} (container before) (container_on before) proper

end ReactDom.Page
