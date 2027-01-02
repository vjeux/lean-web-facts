import ReactDom.Ops

/-!
# What the page has after the second pass

`Fiber.Ready` says what a page has for a fiber before the second pass, and `Fiber.Done` what it has afterwards: each node with the attributes of its last properties, and with the nodes of its children in
their order. `theorem commitAll_right` leads from the one to the other.
-/

namespace ReactDom.Page

/-- The texts that React has made itself for an element whose content is one text. -/
def Props.own (props : Props) : List Node := match props.only.bind Value.text? with | some s => textNode s | none => []

mutual
/-- All nodes of a fiber, also those inside its elements. -/
def Fiber.nodes : Fiber → List Nat
  | .text _ n .. => [n]
  | .element _ n _ _ _ gone children => n :: (hostsOf gone ++ nodesAll children)
  | .fragment _ _ gone children => hostsOf gone ++ nodesAll children
def nodesAll : List Fiber → List Nat
  | [] => []
  | f :: fs => f.nodes ++ nodesAll fs
end

/-- The attributes of an element are those of its properties, but for the order. -/
def HasProps (tag : Units) (as : List Attribute) (props : Props) : Prop := ∀ t, at_ as t = at_ (attributesOf tag props.attributes) t

mutual
/-- The page has for a fiber what its tree says, where nothing is left to do. `above` is the node around it. -/
def Fiber.Done (d : Dom) (above : Option Nat) : Fiber → Prop
  | .text _ n data _ => d n = some ⟨above, .text data⟩
  | .element _ n tag props _ _ children => (∃ as, HasProps tag as props ∧ d n = some ⟨above, .element (tag.map small) as props.own (hostsOf children)⟩) ∧ AllDone d (some n) children
  | .fragment _ _ _ children => AllDone d above children
def AllDone (d : Dom) (above : Option Nat) : List Fiber → Prop
  | [] => True
  | f :: fs => f.Done d above ∧ AllDone d above fs
end

mutual
theorem Fiber.level_nodes : ∀ f : Fiber, ∀ x ∈ f.level, x ∈ f.nodes
  | .text .., _, h => by unfold Fiber.level at h; unfold Fiber.nodes; exact h
  | .element .., _, h => by unfold Fiber.level at h; unfold Fiber.nodes; rw [List.mem_singleton.1 h]; exact List.mem_cons_self
  | .fragment _ _ gone children, x, h => by
    unfold Fiber.level at h; unfold Fiber.nodes
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (levelOf_nodes children x h)
theorem levelOf_nodes : ∀ fs : List Fiber, ∀ x ∈ levelOf fs, x ∈ nodesAll fs
  | [], _, h => by unfold levelOf at h; cases h
  | f :: fs, x, h => by
    unfold levelOf at h; unfold nodesAll
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ (f.level_nodes x h)
    · exact List.mem_append_right _ (levelOf_nodes fs x h)
end

mutual
/-- What is done depends only on the nodes of the fiber. -/
theorem Fiber.Done.keep {d d' : Dom} {above : Option Nat} : ∀ {f : Fiber}, f.Done d above → (∀ x ∈ f.nodes, d' x = d x) → f.Done d' above
  | .text _ n data _, h, same => by unfold Fiber.Done at h ⊢; rw [same n (by unfold Fiber.nodes; exact List.mem_cons_self)]; exact h
  | .element _ n tag props _ gone children, h, same => by
    unfold Fiber.nodes at same
    unfold Fiber.Done at h ⊢
    obtain ⟨⟨as, ha, hn⟩, hc⟩ := h
    exact ⟨⟨as, ha, (same n List.mem_cons_self).trans hn⟩, hc.keep fun x hx => same x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))⟩
  | .fragment _ _ gone children, h, same => by
    unfold Fiber.nodes at same
    unfold Fiber.Done at h ⊢
    exact AllDone.keep h fun x hx => same x (List.mem_append_right _ hx)
theorem AllDone.keep {d d' : Dom} {above : Option Nat} : ∀ {fs : List Fiber}, AllDone d above fs → (∀ x ∈ nodesAll fs, d' x = d x) → AllDone d' above fs
  | [], _, _ => by unfold AllDone; trivial
  | f :: fs, h, same => by
    unfold nodesAll at same
    unfold AllDone at h ⊢
    exact ⟨h.1.keep fun x hx => same x (List.mem_append_left _ hx), h.2.keep fun x hx => same x (List.mem_append_right _ hx)⟩
end

mutual
/-- What the page has for a fiber before the second pass. `p` is the node around it. -/
def Fiber.Ready (d : Dom) (p : Nat) : Fiber → Prop
  | .text _ n data old => match old with
    | some s => d n = some ⟨some p, .text s⟩
    | none => d n = some ⟨none, .text data⟩
  | f@(.element _ n tag props old gone children) => match old with
    | none => f.Done d none
    | some last => Apart last.attributes ∧ Apart props.attributes ∧ (last.only.isSome = true → hostsOf gone = [] ∧ stayOf children = [] ∧ leaveOf children = []) ∧
      (∀ v, props.only = some v → children = [] ∧ v.text?.isSome = true) ∧
      (∃ as cs, HasProps tag as last ∧ d n = some ⟨some p, .element (tag.map small) as last.own cs⟩ ∧ (cs.filter ((stayOf children).contains ·) = stayOf children) ∧
        cs.Perm (hostsOf gone ++ stayOf children ++ leaveOf children)) ∧ AreTracked children ∧ AllReady d n children
  | .fragment _ isNew gone children => if isNew then AllDone d none children else AllReady d p children
def AllReady (d : Dom) (p : Nat) : List Fiber → Prop
  | [] => True
  | f :: fs => f.Ready d p ∧ AllReady d p fs
end

mutual
theorem Fiber.level_sublist : ∀ f : Fiber, f.level.Sublist f.nodes
  | .text .. => by unfold Fiber.level Fiber.nodes; exact .refl _
  | .element .. => by unfold Fiber.level Fiber.nodes; exact (List.nil_sublist _).cons_cons _
  | .fragment _ _ gone children => by unfold Fiber.level Fiber.nodes; exact (List.Sublist.refl _).append (levelOf_sublist children)
theorem levelOf_sublist : ∀ fs : List Fiber, (levelOf fs).Sublist (nodesAll fs)
  | [] => by unfold levelOf nodesAll; exact .refl _
  | f :: fs => by unfold levelOf nodesAll; exact f.level_sublist.append (levelOf_sublist fs)
end

mutual
theorem Fiber.Ready.keep {d d' : Dom} {p : Nat} : ∀ {f : Fiber}, f.Ready d p → (∀ x ∈ f.nodes, d' x = d x) → f.Ready d' p
  | .text _ n data old, h, same => by
    unfold Fiber.Ready at h ⊢
    rw [same n (by unfold Fiber.nodes; exact List.mem_cons_self)]; exact h
  | .element _ n tag props old gone children, h, same => by
    unfold Fiber.Ready at h ⊢
    cases old with
    | none => exact Fiber.Done.keep h same
    | some last =>
      unfold Fiber.nodes at same
      obtain ⟨h₁, h₂, h₃, h₄, ⟨as, cs, h₅, hn, h₆⟩, h₇, h₈⟩ := h
      exact ⟨h₁, h₂, h₃, h₄, ⟨as, cs, h₅, (same n List.mem_cons_self).trans hn, h₆⟩, h₇, AllReady.keep h₈ fun x hx => same x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))⟩
  | .fragment _ isNew gone children, h, same => by
    unfold Fiber.nodes at same
    unfold Fiber.Ready at h ⊢
    cases isNew with
    | true => exact AllDone.keep h fun x hx => same x (List.mem_append_right _ hx)
    | false => exact AllReady.keep h fun x hx => same x (List.mem_append_right _ hx)
theorem AllReady.keep {d d' : Dom} {p : Nat} : ∀ {fs : List Fiber}, AllReady d p fs → (∀ x ∈ nodesAll fs, d' x = d x) → AllReady d' p fs
  | [], _, _ => by unfold AllReady; trivial
  | f :: fs, h, same => by
    unfold nodesAll at same
    unfold AllReady at h ⊢
    exact ⟨h.1.keep fun x hx => same x (List.mem_append_left _ hx), h.2.keep fun x hx => same x (List.mem_append_right _ hx)⟩
end

theorem hostsOf_nodes (fs : List Fiber) (x : Nat) (h : x ∈ hostsOf fs) : x ∈ nodesAll fs := levelOf_nodes fs x (hostsOf_level fs x h)

mutual
theorem Fiber.hosts_nodup : ∀ f : Fiber, f.hosts.Sublist f.nodes
  | .text .. => by unfold Fiber.hosts Fiber.nodes; exact .refl _
  | .element .. => by unfold Fiber.hosts Fiber.nodes; exact (List.nil_sublist _).cons_cons _
  | .fragment _ _ gone children => by unfold Fiber.hosts Fiber.nodes; exact (hostsOf_nodup children).trans (List.sublist_append_right _ _)
theorem hostsOf_nodup : ∀ fs : List Fiber, (hostsOf fs).Sublist (nodesAll fs)
  | [] => by unfold hostsOf nodesAll; exact .refl _
  | f :: fs => by unfold hostsOf nodesAll; exact f.hosts_nodup.append (hostsOf_nodup fs)
end

mutual
/-- The nodes of a fiber that are done are in the node around it. -/
theorem Fiber.Done.host {d : Dom} {a : Option Nat} : ∀ {f : Fiber}, f.Done d a → ∀ x ∈ f.hosts, ∃ w, d x = some ⟨a, w⟩
  | .text .., h, x, hx => by unfold Fiber.Done at h; unfold Fiber.hosts at hx; rw [List.mem_singleton.1 hx]; exact ⟨_, h⟩
  | .element .., h, x, hx => by unfold Fiber.Done at h; unfold Fiber.hosts at hx; rw [List.mem_singleton.1 hx]; exact ⟨_, h.1.choose_spec.2⟩
  | .fragment .., h, x, hx => by unfold Fiber.Done at h; unfold Fiber.hosts at hx; exact AllDone.host h x hx
theorem AllDone.host {d : Dom} {a : Option Nat} : ∀ {fs : List Fiber}, AllDone d a fs → ∀ x ∈ hostsOf fs, ∃ w, d x = some ⟨a, w⟩
  | [], _, x, hx => by unfold hostsOf at hx; cases hx
  | f :: fs, h, x, hx => by
    unfold AllDone at h; unfold hostsOf at hx
    exact (List.mem_append.1 hx).elim (h.1.host x) (h.2.host x)
end

mutual
/-- When the nodes of a fiber come into another node, it's done there. -/
theorem Fiber.Done.move {d d' : Dom} {a : Option Nat} {p : Nat} : ∀ {f : Fiber}, f.Done d a → f.nodes.Nodup → (∀ x ∈ f.hosts, ∀ from_ w, d x = some ⟨from_, w⟩ → d' x = some ⟨some p, w⟩) →
    (∀ x ∈ f.nodes, x ∉ f.hosts → d' x = d x) → f.Done d' (some p)
  | .text .., h, _, to, _ => by unfold Fiber.Done at h ⊢; unfold Fiber.hosts at to; exact to _ List.mem_cons_self _ _ h
  | .element _ n _ _ _ gone children, h, nodup, to, same => by
    unfold Fiber.Done at h ⊢; unfold Fiber.hosts at to same; unfold Fiber.nodes at nodup same
    obtain ⟨⟨as, ha, hn⟩, hc⟩ := h
    refine ⟨⟨as, ha, to n List.mem_cons_self _ _ hn⟩, hc.keep fun x hx => ?_⟩
    have m := List.mem_append_right (hostsOf gone) hx
    exact same x (List.mem_cons_of_mem _ m) fun e => (List.nodup_cons.1 nodup).1 (List.mem_singleton.1 e ▸ m)
  | .fragment _ _ gone children, h, nodup, to, same => by
    unfold Fiber.Done at h ⊢; unfold Fiber.hosts at to same; unfold Fiber.nodes at nodup same
    exact AllDone.move h (List.nodup_append.1 nodup).2.1 to fun x hx => same x (List.mem_append_right _ hx)
theorem AllDone.move {d d' : Dom} {a : Option Nat} {p : Nat} : ∀ {fs : List Fiber}, AllDone d a fs → (nodesAll fs).Nodup → (∀ x ∈ hostsOf fs, ∀ from_ w, d x = some ⟨from_, w⟩ → d' x = some ⟨some p, w⟩) →
    (∀ x ∈ nodesAll fs, x ∉ hostsOf fs → d' x = d x) → AllDone d' (some p) fs
  | [], _, _, _, _ => by unfold AllDone; trivial
  | f :: fs, h, nodup, to, same => by
    unfold AllDone at h ⊢; unfold hostsOf at to same; unfold nodesAll at nodup same
    obtain ⟨n₁, n₂, apart⟩ := List.nodup_append.1 nodup
    refine ⟨h.1.move n₁ (fun x hx => to x (List.mem_append_left _ hx)) fun x hx out => same x (List.mem_append_left _ hx) fun m => ?_,
      h.2.move n₂ (fun x hx => to x (List.mem_append_right _ hx)) fun x hx out => same x (List.mem_append_right _ hx) fun m => ?_⟩
    · exact (List.mem_append.1 m).elim out fun m => apart x hx x (hostsOf_nodes fs x m) rfl
    · exact (List.mem_append.1 m).elim (fun m => apart x (f.hosts_nodup.subset m) x hx rfl) out
end

mutual
theorem Fiber.fresh_commit : ∀ (f : Fiber) (p : Nat) (before : Option Nat), f.IsFresh → commit p before f = []
  | .text _ _ _ none, _, _, h => by unfold Fiber.IsFresh at h; unfold commit placing; simp [h.1]
  | .text _ _ _ (some _), _, _, h => by unfold Fiber.IsFresh at h; cases h.2
  | .element _ _ _ _ none _ _, _, _, h => by unfold Fiber.IsFresh at h; unfold commit placing; simp [h.1]
  | .element _ _ _ _ (some _) _ _, _, _, h => by unfold Fiber.IsFresh at h; cases h.2.1
  | .fragment _ _ gone children, p, before, h => by
    unfold Fiber.IsFresh at h; unfold commit placing removals
    simp [h.1, h.2.2.1, fresh_commitAll children p before h.2.2.2, hostsOf]
theorem fresh_commitAll : ∀ (fs : List Fiber) (p : Nat) (before : Option Nat), AreFresh fs → commitAll p before fs = []
  | [], _, _, _ => by unfold commitAll; rfl
  | f :: fs, p, before, h => by
    unfold AreFresh at h; unfold commitAll
    rw [f.fresh_commit p _ h.1, fresh_commitAll fs p before h.2]; rfl
end

theorem others_parent {d d' : Dom} {p : Nat} {ns : List Nat} {above : Option Nat} {w w' : What} (hp : d p = some ⟨above, w⟩) (hp' : d' p = some ⟨above, w'⟩)
    (o : ∀ m, m ≠ p → m ∉ ns → d' m = d m) (m : Nat) (hm : m ∉ ns) : (d' m).map Cell.parent = (d m).map Cell.parent := by
  by_cases e : m = p
  · subst e; rw [hp, hp']; rfl
  · rw [o m e hm]

theorem Free.still {d d' : Dom} {ns : List Nat} {p : Nat} (h : Free d ns p) (same : ∀ m, m ∉ ns → (d' m).map Cell.parent = (d m).map Cell.parent) : Free d' ns p :=
  fun a ha => h a (above_same ha fun m hm => same m (h m hm))

/-- `placing` of a fiber with one node. -/
theorem place_one {d : Dom} (g : d.Good) {p n : Nat} {before above from_ : Option Nat} {tag : Units} {as : List Attribute} {own : List Node} {cs cs' : List Nat} {w : What} {isPlaced : Bool}
    (hp : Parent d p above tag as own cs) (hn : d n = some ⟨from_, w⟩) (here : from_ = none ∧ isPlaced = true ∨ from_ = some p) (free : Free d [n] p)
    (hm : runMoves (if isPlaced then [.put n before] else []) cs = some cs') :
    ∃ d', Runs (if isPlaced then [putOp p before n] else []) d d' ∧ d'.Good ∧ Parent d' p above tag as own cs' ∧ d' n = some ⟨some p, w⟩ ∧ ∀ m, m ≠ p → m ≠ n → d' m = d m := by
  cases isPlaced with
  | true =>
    obtain ⟨d', r, g', hp', all, o⟩ := puts_run (ns := [n]) g hp hm (by simp) free fun m hm => by
      rw [List.mem_singleton.1 hm]; exact ⟨from_, w, hn, here.elim (fun h => .inl h.1) .inr⟩
    exact ⟨d', r, g', hp', all n List.mem_cons_self _ _ hn, fun m hmp hmn => o m hmp (by simpa using hmn)⟩
  | false =>
    cases hm
    rcases here with h | rfl
    · cases h.2
    · exact ⟨d, rfl, g, hp, hn, fun _ _ _ => rfl⟩

/-- What is said of the second pass for a fiber, or for some: it runs, the children of the node around it move as the moves say, and nothing else changes but its own nodes. -/
def Commits (d : Dom) (p : Nat) (above : Option Nat) (tag : Units) (as : List Attribute) (own : List Node) (ops : List Op) (cs' ns : List Nat) (done : Dom → Prop) : Prop :=
  ∃ d', Runs ops d d' ∧ d'.Good ∧ Parent d' p above tag as own cs' ∧ done d' ∧ ∀ m, m ≠ p → m ∉ ns → d' m = d m

/-- A fiber whose node isn't on the page yet, or that is only moved. -/
theorem commit_one {d : Dom} (g : d.Good) {p n : Nat} {before above from_ : Option Nat} {tag : Units} {as : List Attribute} {own : List Node} {cs cs' : List Nat} {w : What} {isPlaced : Bool}
    (hp : Parent d p above tag as own cs) (hn : d n = some ⟨from_, w⟩) (here : from_ = none ∧ isPlaced = true ∨ from_ = some p) (free : Free d [n] p)
    (hm : runMoves (if isPlaced then [.put n before] else []) cs = some cs') :
    ∃ d', Runs (placing p before isPlaced [n]) d d' ∧ d'.Good ∧ Parent d' p above tag as own cs' ∧ d' n = some ⟨some p, w⟩ ∧ ∀ m, m ≠ p → m ≠ n → d' m = d m := by
  have : placing p before isPlaced [n] = if isPlaced then [putOp p before n] else [] := by unfold placing; rfl
  rw [this]; exact place_one g hp hn here free hm

theorem text_same {a b : Value} (h : isSame a b = true) : a.text? = b.text? := by
  rcases isSame_cases h with rfl | ⟨s, t, rfl, rfl⟩
  · rfl
  · exact textOf_zero s t

theorem own_same {last next : Props} {u v : Value} (hl : last.only = some u) (hn : next.only = some v) (h : isSame v u = true) : last.own = next.own := by
  unfold Props.own; rw [hl, hn, Option.bind_some, Option.bind_some, text_same h]

/-- What `updates` does to an element that stayed. -/
theorem updates_run {d : Dom} (g : d.Good) {n : Nat} {above : Option Nat} {tag : Units} {last next : Props} {as : List Attribute} {cs : List Nat} (hl : Apart last.attributes) (hn : Apart next.attributes)
    (ha : HasProps tag as last) (h : d n = some ⟨above, .element (tag.map small) as (if next.only.isSome then last.own else []) cs⟩) (leaf : next.only.isSome = true → cs = [])
    (texts : ∀ v, next.only = some v → v.text?.isSome = true) :
    ∃ d', Runs (updates n tag last next) d d' ∧ d'.Good ∧ (∃ as, HasProps tag as next ∧ d' n = some ⟨above, .element (tag.map small) as next.own cs⟩) ∧ ∀ m, m ≠ n → d' m = d m := by
  obtain ⟨d₁, r₁, g₁, h₁, o₁⟩ := changes_run (changes tag last.attributes next.attributes) g h
  have ha' : HasProps tag (onAll (changes tag last.attributes next.attributes) as) next := changes_right hl hn ha
  unfold updates contentChange
  cases e : next.only with
  | none =>
    rw [e] at h₁
    refine ⟨d₁, by simpa using r₁, g₁, ⟨_, ha', ?_⟩, o₁⟩
    have : next.own = [] := by unfold Props.own; rw [e]; rfl
    rw [this]; exact h₁
  | some v =>
    rw [e] at h₁ leaf
    obtain rfl := leaf rfl
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (texts v e)
    have own : next.own = textNode s := by unfold Props.own; rw [e]; simp [hs]
    simp only [Option.isSome_some, ite_true] at h₁
    cases same : last.only.any (isSame v) with
    | true =>
      simp only [same, ite_true, List.append_nil]
      refine ⟨d₁, r₁, g₁, ⟨_, ha', ?_⟩, o₁⟩
      have : last.own = next.own := by
        cases hl : last.only with
        | none => rw [hl] at same; cases same
        | some u =>
          rw [hl] at same
          exact own_same hl e same
      rw [← this]; exact h₁
    | false =>
      simp only [same, Bool.false_eq_true, ite_false, hs, Option.map_some, Option.toList_some]
      obtain ⟨d₂, r₂, g₂, h₂, o₂⟩ := content_run g₁ h₁ s
      exact ⟨d₂, r₁.append r₂, g₂, ⟨_, ha', by rw [own]; exact h₂⟩, fun m hm => (o₂ m hm).trans (o₁ m hm)⟩

/-- `reset`: an element that had a text only, and now has other children, or the other way round. -/
theorem reset_run {d : Dom} (g : d.Good) {n : Nat} {above : Option Nat} {tag : Units} {last next : Props} {as : List Attribute} {cs : List Nat}
    (h : d n = some ⟨above, .element tag as last.own cs⟩) (leaf : last.only.isSome = true → cs = []) :
    ∃ d', Runs (reset n last next) d d' ∧ d'.Good ∧ d' n = some ⟨above, .element tag as (if next.only.isSome then last.own else []) cs⟩ ∧ ∀ m, m ≠ n → d' m = d m := by
  unfold reset
  cases hl : last.only with
  | none =>
    have : last.own = [] := by unfold Props.own; rw [hl]; rfl
    refine ⟨d, by simp [Runs], g, ?_, fun _ _ => rfl⟩
    rw [h, this]; simp
  | some v =>
    rw [hl] at leaf
    obtain rfl := leaf rfl
    cases hn : next.only with
    | some u => exact ⟨d, by simp [Runs], g, by rw [h]; simp, fun _ _ => rfl⟩
    | none =>
      obtain ⟨d', r, g', h', o⟩ := content_run g h []
      exact ⟨d', by simpa using r, g', by rw [h']; simp [textNode], o⟩

theorem Free.one {d : Dom} {ns : List Nat} {p n : Nat} (h : Free d ns p) (hn : n ∈ ns) : Free d [n] p := h.sub fun x hx => List.mem_singleton.1 hx ▸ hn

/-- Of an element's children everything is known when its second pass begins. -/
theorem order_of {cs : List Nat} {gone children : List Fiber} (nodup : cs.Nodup) (levels : (hostsOf gone ++ levelOf children).Nodup) (order : cs.filter ((stayOf children).contains ·) = stayOf children)
    (split : cs.Perm (hostsOf gone ++ stayOf children ++ leaveOf children)) (tracked : AreTracked children) :
    ∃ cs₁, runMoves ((hostsOf gone).map .drop) cs = some cs₁ ∧ runMoves (movesAll none children) cs₁ = some (hostsOf children) := by
  obtain ⟨ng, nc, apart⟩ := List.nodup_append.1 levels
  have inGone : ∀ x ∈ hostsOf gone, x ∈ cs := fun x hx => split.mem_iff.2 (by simp [hx])
  refine ⟨_, drops_right nodup ng inGone, ?_⟩
  have part := split.filter fun x => !(hostsOf gone).contains x
  have rest : (hostsOf gone ++ stayOf children ++ leaveOf children).filter (fun x => !(hostsOf gone).contains x) = stayOf children ++ leaveOf children := by
    rw [List.append_assoc, List.filter_append, List.filter_eq_nil_iff.2 (by simp), List.nil_append]
    refine List.filter_eq_self.2 fun x hx => ?_
    have : x ∈ levelOf children := (List.mem_append.1 hx).elim (fun h => hostsOf_level children x (stayOf_hosts children x h)) (leaveOf_level children x)
    simpa using fun m => apart x m x this rfl
  rw [rest] at part
  have all : ∀ x ∈ cs.filter (fun x => !(hostsOf gone).contains x), x ∈ levelOf children := fun x hx =>
    (List.mem_append.1 (part.mem_iff.1 hx)).elim (fun h => hostsOf_level children x (stayOf_hosts children x h)) (leaveOf_level children x)
  refine order_right tracked ⟨nodup.sublist List.filter_sublist, nc, ?_, fun _ h => nomatch h⟩ ?_ all
  · rw [List.filter_eq_self.2 fun x hx => by simpa using all x hx]; exact part
  · rw [List.filter_filter]
    refine (List.filter_congr fun x _ => ?_).trans order
    by_cases m : x ∈ stayOf children
    · have : x ∉ hostsOf gone := fun g => apart x g x (hostsOf_level children x (stayOf_hosts children x m)) rfl
      simp [m, this]
    · simp [m]

/-- The element is put at its place after its children are done, and that changes none of them. -/
theorem placed_run {d : Dom} (g : d.Good) {p n : Nat} {before above : Option Nat} {tag t : Units} {as : List Attribute} {own own' : List Node} {cs cs' : List Nat} {last next : Props} {isPlaced : Bool}
    {children : List Fiber} (hl : Apart last.attributes) (hx : Apart next.attributes) (texts : ∀ v, next.only = some v → children = [] ∧ v.text?.isSome = true)
    (hp : Parent d p above tag as own cs) (np : n ≠ p) (inside : n ∉ nodesAll children ∧ p ∉ nodesAll children)
    (hn : ∃ as', HasProps t as' last ∧ d n = some ⟨some p, .element (t.map small) as' own' (hostsOf children)⟩) (now : own' = if next.only.isSome then last.own else []) (hc : AllDone d (some n) children)
    (free : Free d [n] p) (hm : runMoves (if isPlaced then [.put n before] else []) cs = some cs') :
    ∃ d', Runs (placing p before isPlaced [n] ++ updates n t last next) d d' ∧ d'.Good ∧ Parent d' p above tag as own cs' ∧
      ((∃ as', HasProps t as' next ∧ d' n = some ⟨some p, .element (t.map small) as' next.own (hostsOf children)⟩) ∧ AllDone d' (some n) children) ∧ ∀ m, m ≠ p → m ≠ n → d' m = d m := by
  obtain ⟨as', ha, hn⟩ := hn
  subst now
  obtain ⟨d₁, r₁, g₁, hp₁, hn₁, o₁⟩ := commit_one g hp hn (.inr rfl) free hm
  obtain ⟨d₂, r₂, g₂, hn₂, o₂⟩ := updates_run g₁ hl hx ha hn₁ (fun h => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
    rw [(texts v hv).1]; unfold hostsOf; rfl) fun v hv => (texts v hv).2
  refine ⟨d₂, r₁.append r₂, g₂, (o₂ p (Ne.symm np)).trans hp₁, ⟨hn₂, hc.keep fun x hx => ?_⟩, fun m hmp hmn => (o₂ m hmn).trans (o₁ m hmp hmn)⟩
  have xn : x ≠ n := fun e => inside.1 (e ▸ hx)
  exact (o₂ x xn).trans (o₁ x (fun e => inside.2 (e ▸ hx)) xn)

mutual
/-- spec 031 FR9: the second pass for a fiber. -/
theorem Fiber.commits : ∀ (f : Fiber) {d : Dom} {p : Nat} {before above : Option Nat} {tag : Units} {as : List Attribute} {own : List Node} {cs cs' : List Nat}, d.Good → Parent d p above tag as own cs →
    f.Ready d p → f.IsTracked → f.nodes.Nodup → Free d f.nodes p → runMoves (f.moves before) cs = some cs' →
    Commits d p above tag as own (commit p before f) cs' f.nodes (f.Done · (some p))
  | .text q n data old, d, p, before, above, tag, as, own, cs, cs', g, hp, ready, tracked, nodup, free, hm => by
    unfold Fiber.Ready at ready; unfold Fiber.IsTracked at tracked; unfold Fiber.nodes at free; unfold Fiber.moves at hm
    cases old with
    | none =>
      obtain ⟨d', r, g', hp', hn', o⟩ := commit_one g hp ready (.inl ⟨rfl, tracked rfl⟩) free hm
      exact ⟨d', by unfold commit; exact r, g', hp', by unfold Fiber.Done; exact hn', fun m hmp hm => o m hmp (by unfold Fiber.nodes at hm; simpa using hm)⟩
    | some last =>
      obtain ⟨d', r, g', hp', hn', o⟩ := commit_one g hp ready (.inr rfl) free hm
      have np : n ≠ p := fun e => free p .self (e ▸ List.mem_cons_self)
      unfold commit
      by_cases e : last = data
      · subst e
        exact ⟨d', by simpa using r, g', hp', by unfold Fiber.Done; exact hn', fun m hmp hm => o m hmp (by unfold Fiber.nodes at hm; simpa using hm)⟩
      · refine ⟨d'.set n ⟨some p, .text data⟩, r.append ?_, g'.same_links hn' (fun _ _ _ _ e => nomatch e) (fun _ _ _ _ e => nomatch e), (Dom.set_other _ _ (Ne.symm np)).trans hp', ?_, fun m hmp hm => ?_⟩
        · rw [ite_eq_right (by simpa using e)]; exact .one trivial (by simp only [Op.on, hn'])
        · unfold Fiber.Done; exact Dom.set_same _ _ _
        · unfold Fiber.nodes at hm
          have mn : m ≠ n := by simpa using hm
          rw [Dom.set_other _ _ mn]; exact o m hmp mn
  | .element q n t props none gone children, d, p, before, above, tag, as, own, cs, cs', g, hp, ready, tracked, nodup, free, hm => by
    unfold Fiber.Ready at ready; unfold Fiber.IsTracked at tracked; unfold Fiber.moves at hm
    have ready : (∃ as, HasProps t as props ∧ d n = some ⟨none, .element (t.map small) as props.own (hostsOf children)⟩) ∧ AllDone d (some n) children := by unfold Fiber.Done at ready; exact ready
    obtain ⟨⟨as', ha, hn⟩, hc⟩ := ready
    unfold Fiber.nodes at nodup free
    obtain ⟨d', r, g', hp', hn', o⟩ := commit_one g hp hn (.inl ⟨rfl, tracked rfl⟩) (free.one List.mem_cons_self) hm
    refine ⟨d', by unfold commit; exact r, g', hp', ?_, fun m hmp hm => o m hmp fun e => hm (by unfold Fiber.nodes; exact e ▸ List.mem_cons_self)⟩
    unfold Fiber.Done
    refine ⟨⟨as', ha, hn'⟩, hc.keep fun x hx => ?_⟩
    have m := List.mem_append_right (hostsOf gone) hx
    exact o x (fun e => free p .self (e ▸ List.mem_cons_of_mem _ m)) fun e => (List.nodup_cons.1 nodup).1 (e ▸ m)
  | .element q n t props (some last) gone children, d, p, before, above, tag, as, own, cs, cs', g, hp, ready, tracked, nodup, free, hm => by
    unfold Fiber.Ready at ready; unfold Fiber.moves at hm; unfold Fiber.nodes at nodup free
    obtain ⟨hl, hx, only, texts, ⟨as', ds, ha, hn, order, split⟩, tr, inner⟩ := ready
    have np : n ≠ p := fun e => free p .self (e ▸ List.mem_cons_self)
    obtain ⟨nn, nodup⟩ := List.nodup_cons.1 nodup
    have pn : p ∉ hostsOf gone ++ nodesAll children := fun h => free p .self (List.mem_cons_of_mem _ h)
    obtain ⟨_, nc, apart⟩ := List.nodup_append.1 nodup
    have gl : (hostsOf gone ++ levelOf children).Nodup := nodup.sublist ((List.Sublist.refl _).append (levelOf_sublist children))
    have nds := (g.down hn).1
    obtain ⟨c₁, e₁, e₂⟩ := order_of nds gl order split tr
    have inside : n ∉ nodesAll children ∧ p ∉ nodesAll children := ⟨fun h => nn (List.mem_append_right _ h), fun h => pn (List.mem_append_right _ h)⟩
    have freeN : Free d (hostsOf gone ++ nodesAll children) n := free.inner hn nn fun x hx => List.mem_cons_of_mem _ hx
    -- whatever happens inside, what is above `p` stays as it is
    have outer {d' : Dom} {w : What} (hn' : d' n = some ⟨some p, w⟩) (o : ∀ m, m ≠ n → m ∉ hostsOf gone ++ nodesAll children → d' m = d m) : Parent d' p above tag as own cs ∧ Free d' [n] p := by
      refine ⟨(o p (Ne.symm np) pn).trans hp, fun a ha m => free a (above_same ha fun x hx => ?_) (List.mem_singleton.1 m ▸ List.mem_cons_self)⟩
      have out := free x hx
      simp only [List.mem_cons, not_or] at out
      rw [o x out.1 out.2]
    have finish {d' : Dom} {own' : List Node} (g' : d'.Good) (hn' : ∃ as', HasProps t as' last ∧ d' n = some ⟨some p, .element (t.map small) as' own' (hostsOf children)⟩)
        (now : own' = if props.only.isSome then last.own else []) (hc : AllDone d' (some n) children) (o : ∀ m, m ≠ n → m ∉ hostsOf gone ++ nodesAll children → d' m = d m) :
        Commits d' p above tag as own (placing p before q.isPlaced [n] ++ updates n t last props) cs' (Fiber.element q n t props (some last) gone children).nodes
          ((Fiber.element q n t props (some last) gone children).Done · (some p)) := by
      obtain ⟨hp', free'⟩ := outer hn'.choose_spec.2 o
      obtain ⟨d₂, r, g₂, hp₂, done, o₂⟩ := placed_run g' hl hx texts hp' np inside hn' now hc free' hm
      refine ⟨d₂, r, g₂, hp₂, by unfold Fiber.Done; exact done, fun m hmp hm => o₂ m hmp fun e => hm (by unfold Fiber.nodes; exact e ▸ List.mem_cons_self)⟩
    unfold commit
    cases children with
    | nil =>
      have none_ : hostsOf [] = [] := by unfold hostsOf; rfl
      have end_ : c₁ = [] := by unfold movesAll at e₂; rw [none_] at e₂; exact Option.some.inj e₂
      subst end_
      obtain ⟨d₁, r₁, g₁, hn₁, o₁⟩ := drops_run g hn e₁ fun h => nn (List.mem_append_left _ h)
      have o₁' : ∀ m, m ≠ n → m ∉ hostsOf gone ++ nodesAll [] → d₁ m = d m := fun m hm out => o₁ m hm fun h => out (List.mem_append_left _ h)
      obtain ⟨hp₁, free₁⟩ := outer hn₁ o₁'
      obtain ⟨d₂, r₂, g₂, hp₂, hn₂, o₂⟩ := commit_one g₁ hp₁ hn₁ (.inr rfl) free₁ hm
      obtain ⟨d₃, r₃, g₃, hn₃, o₃⟩ := reset_run (next := props) g₂ hn₂ fun _ => rfl
      obtain ⟨d₄, r₄, g₄, hn₄, o₄⟩ := updates_run g₃ hl hx ha hn₃ (fun _ => rfl) fun v hv => (texts v hv).2
      refine ⟨d₄, by simpa [removals] using ((r₁.append r₂).append r₃).append r₄, g₄, (o₄ p (Ne.symm np)).trans ((o₃ p (Ne.symm np)).trans hp₂), ?_, fun m hmp hm => ?_⟩
      · unfold Fiber.Done; rw [none_]; exact ⟨hn₄, by unfold AllDone; trivial⟩
      · unfold Fiber.nodes at hm
        simp only [List.mem_cons, not_or] at hm
        rw [o₄ m hm.1, o₃ m hm.1, o₂ m hmp hm.1, o₁' m hm.1 hm.2]
    | cons c children =>
      have no : props.only = none := by
        cases e : props.only with
        | none => rfl
        | some v => cases (texts v e).1
      obtain ⟨d₁, r₁, g₁, hn₁, o₁⟩ := reset_run (next := props) g hn fun h => by
        obtain ⟨a, b, c⟩ := only h
        rw [a, b, c] at split
        exact split.eq_nil
      obtain ⟨d₂, r₂, g₂, hn₂, o₂⟩ := drops_run g₁ hn₁ e₁ fun h => nn (List.mem_append_left _ h)
      have o₂' : ∀ m, m ≠ n → m ∉ hostsOf gone → d₂ m = d m := fun m hm out => (o₂ m hm out).trans (o₁ m hm)
      have same₂ : ∀ x ∈ nodesAll (c :: children), d₂ x = d x := fun x hx => o₂' x (fun e => inside.1 (e ▸ hx)) fun m => apart x m x hx rfl
      have free₂ : Free d₂ (nodesAll (c :: children)) n := fun a ha m => freeN a (above_same ha fun x hx => others_parent hn hn₂ o₂' x fun h => freeN x hx (List.mem_append_left _ h)) (List.mem_append_right _ m)
      obtain ⟨d₃, r₃, g₃, hn₃, done₃, o₃⟩ := commitAll_right (c :: children) g₂ hn₂ (inner.keep same₂) tr nc free₂ e₂
      have all := finish g₃ ⟨as', ha, hn₃⟩ rfl done₃ fun m hm out => by
        simp only [List.mem_append, not_or] at out
        rw [o₃ m hm out.2, o₂' m hm out.1]
      obtain ⟨d₄, r₄, g₄, hp₄, done₄, o₄⟩ := all
      refine ⟨d₄, by simpa [removals] using ((r₁.append r₂).append r₃).append r₄, g₄, hp₄, done₄, fun m hmp hm => (o₄ m hmp hm).trans ?_⟩
      unfold Fiber.nodes at hm
      simp only [List.mem_cons, not_or, List.mem_append] at hm
      rw [o₃ m hm.1 hm.2.2, o₂' m hm.1 hm.2.1]
  | .fragment q isNew gone children, d, p, before, above, tag, as, own, cs, cs', g, hp, ready, tracked, nodup, free, hm => by
    unfold Fiber.Ready at ready; unfold Fiber.IsTracked at tracked; unfold Fiber.moves at hm; unfold Fiber.nodes at nodup free
    obtain ⟨_, nc, apart⟩ := List.nodup_append.1 nodup
    have np : ∀ x ∈ hostsOf gone ++ nodesAll children, x ≠ p := fun x hx e => free p .self (e ▸ hx)
    have hc := hostsOf_nodup children
    unfold commit placing
    cases isNew with
    | true =>
      simp only [ite_true] at ready tracked
      obtain ⟨placed, rfl, fresh⟩ := tracked
      have none_ : hostsOf [] = [] := by unfold hostsOf; rfl
      simp only [placed, ite_true, fresh_movesAll children before fresh, none_, List.map_nil, List.nil_append] at hm
      obtain ⟨d', r, g', hp', all, o⟩ := puts_run g hp hm (nc.sublist hc) (free.sub fun x hx => List.mem_append_right _ (hc.subset hx)) fun n hn =>
        (ready.host n hn).elim fun w hw => ⟨none, w, hw, .inl rfl⟩
      refine ⟨d', by simpa [placed, fresh_commitAll children p before fresh, removals, none_] using r, g', hp', ?_, fun m hmp hm => o m hmp fun h => hm (by unfold Fiber.nodes; exact List.mem_append_right _ (hc.subset h))⟩
      unfold Fiber.Done
      exact ready.move nc all fun x hx out => o x (np x (List.mem_append_right _ hx)) out
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ready tracked
      rw [runMoves_append, runMoves_append] at hm
      cases e₁ : runMoves ((hostsOf gone).map .drop) cs with
      | none => rw [e₁] at hm; cases hm
      | some c₁ =>
        rw [e₁, Option.bind_some] at hm
        cases e₂ : runMoves (movesAll before children) c₁ with
        | none => rw [e₂] at hm; cases hm
        | some c₂ =>
          rw [e₂, Option.bind_some] at hm
          obtain ⟨d₁, r₁, g₁, hp₁, o₁⟩ := drops_run g hp e₁ fun h => free p .self (List.mem_append_left _ h)
          have same₁ : ∀ x ∈ nodesAll children, d₁ x = d x := fun x hx => o₁ x (np x (List.mem_append_right _ hx)) fun m => apart x m x hx rfl
          have free₁ : Free d₁ (nodesAll children) p := fun a ha m => free a (above_same ha fun x hx => others_parent hp hp₁ o₁ x fun n => free x hx (List.mem_append_left _ n)) (List.mem_append_right _ m)
          obtain ⟨d₂, r₂, g₂, hp₂, done₂, o₂⟩ := commitAll_right children g₁ hp₁ (ready.keep same₁) tracked nc free₁ e₂
          have out (m : Nat) (hmp : m ≠ p) (hm : m ∉ hostsOf gone ++ nodesAll children) : d₂ m = d m := by
            simp only [List.mem_append, not_or] at hm
            rw [o₂ m hmp hm.2, o₁ m hmp hm.1]
          cases placed : q.isPlaced with
          | false =>
            simp only [placed, Bool.false_eq_true, ite_false] at hm
            cases hm
            exact ⟨d₂, by simpa [removals] using r₁.append r₂, g₂, hp₂, by unfold Fiber.Done; exact done₂, fun m hmp hm => out m hmp (by unfold Fiber.nodes at hm; exact hm)⟩
          | true =>
            simp only [placed, ite_true] at hm
            have free₂ : Free d₂ (hostsOf children) p := fun a ha m => free₁ a (above_same ha fun x hx => others_parent hp₁ hp₂ o₂ x (free₁ x hx)) (hc.subset m)
            obtain ⟨d₃, r₃, g₃, hp₃, all, o₃⟩ := puts_run g₂ hp₂ hm (nc.sublist hc) free₂ fun n hn => (done₂.host n hn).elim fun w hw => ⟨some p, w, hw, .inr rfl⟩
            refine ⟨d₃, by simpa [removals] using (r₁.append r₂).append r₃, g₃, hp₃, ?_, fun m hmp hm => ?_⟩
            · unfold Fiber.Done
              exact done₂.move nc all fun x hx out => o₃ x (np x (List.mem_append_right _ hx)) out
            · unfold Fiber.nodes at hm
              rw [o₃ m hmp fun h => hm (List.mem_append_right _ (hc.subset h)), out m hmp hm]
theorem commitAll_right : ∀ (fs : List Fiber) {d : Dom} {p : Nat} {before above : Option Nat} {tag : Units} {as : List Attribute} {own : List Node} {cs cs' : List Nat}, d.Good → Parent d p above tag as own cs →
    AllReady d p fs → AreTracked fs → (nodesAll fs).Nodup → Free d (nodesAll fs) p → runMoves (movesAll before fs) cs = some cs' →
    Commits d p above tag as own (commitAll p before fs) cs' (nodesAll fs) (AllDone · (some p) fs)
  | [], d, p, before, above, tag, as, own, cs, cs', g, hp, _, _, _, _, hm => by
    unfold movesAll at hm; cases hm
    unfold commitAll
    exact ⟨d, rfl, g, hp, by unfold AllDone; trivial, fun _ _ _ => rfl⟩
  | f :: fs, d, p, before, above, tag, as, own, cs, cs', g, hp, ready, tracked, nodup, free, hm => by
    unfold AllReady at ready; unfold AreTracked at tracked; unfold nodesAll at nodup free; unfold movesAll at hm
    obtain ⟨n₁, n₂, apart⟩ := List.nodup_append.1 nodup
    rw [runMoves_append] at hm
    cases e : runMoves (f.moves ((stableOf fs).or before)) cs with
    | none => rw [e] at hm; cases hm
    | some c₁ =>
      rw [e] at hm
      obtain ⟨d₁, r₁, g₁, hp₁, done₁, o₁⟩ := f.commits g hp ready.1 tracked.1 n₁ (free.sub fun x => List.mem_append_left _) e
      have np : ∀ x ∈ f.nodes ++ nodesAll fs, x ≠ p := fun x hx e => free p .self (e ▸ hx)
      have same₁ : ∀ x ∈ nodesAll fs, d₁ x = d x := fun x hx => o₁ x (np x (List.mem_append_right _ hx)) fun m => apart x m x hx rfl
      have free₁ : Free d₁ (nodesAll fs) p := fun a ha m => free a (above_same ha fun x hx => others_parent hp hp₁ o₁ x fun n => free x hx (List.mem_append_left _ n)) (List.mem_append_right _ m)
      obtain ⟨d₂, r₂, g₂, hp₂, done₂, o₂⟩ := commitAll_right fs g₁ hp₁ (ready.2.keep same₁) tracked.2 n₂ free₁ hm
      refine ⟨d₂, by unfold commitAll; exact r₁.append r₂, g₂, hp₂, ?_, fun m hmp hm => ?_⟩
      · unfold AllDone
        exact ⟨done₁.keep fun x hx => o₂ x (np x (List.mem_append_left _ hx)) fun m => apart x hx x m rfl, done₂⟩
      · unfold nodesAll at hm
        simp only [List.mem_append, not_or] at hm
        rw [o₂ m hmp hm.2, o₁ m hmp hm.1]
end

end ReactDom.Page
