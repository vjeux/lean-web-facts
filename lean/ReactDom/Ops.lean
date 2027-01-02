import ReactDom.Moves
import ReactDom.Attributes

/-!
# Each operation on a page that hangs together

`Dom.Good` says that a page hangs together: who is a child of a node has it as its parent, and the other way round. Every operation leaves it so. Here is what each one comes to on such a page.
-/

namespace ReactDom.Page

structure Dom.Good (d : Dom) : Prop where
  down : ∀ {p above tag as own cs}, d p = some ⟨above, .element tag as own cs⟩ → cs.Nodup ∧ ∀ n ∈ cs, ∃ w, d n = some ⟨some p, w⟩
  up : ∀ {n p w}, d n = some ⟨some p, w⟩ → ∃ above tag as own cs, d p = some ⟨above, .element tag as own cs⟩ ∧ n ∈ cs

theorem Dom.set_same (d : Dom) (n : Nat) (c : Cell) : d.set n c n = some c := ite_eq_left rfl
theorem Dom.set_other (d : Dom) {n m : Nat} (c : Cell) (h : m ≠ n) : d.set n c m = d m := ite_eq_right h

/-- A node that is in no other one is no child. -/
theorem Dom.Good.no_child {d : Dom} (g : d.Good) {n p : Nat} {w : What} {above : Option Nat} {tag : Units} {as : List Attribute} {own : List Node} {cs : List Nat} (hn : d n = some ⟨none, w⟩)
    (hp : d p = some ⟨above, .element tag as own cs⟩) : n ∉ cs := fun h => by
  obtain ⟨w', e⟩ := (g.down hp).2 n h
  rw [hn] at e; cases e

/-- Two pages that are the same but for what a node is, which has the same parent and the same children. -/
theorem Dom.Good.same_links {d : Dom} (g : d.Good) {n : Nat} {above : Option Nat} {w w' : What} (hn : d n = some ⟨above, w⟩)
    (links : ∀ tag as own cs, w' = .element tag as own cs → ∃ tag as own, w = .element tag as own cs) (back : ∀ tag as own cs, w = .element tag as own cs → ∃ tag as own, w' = .element tag as own cs) :
    (d.set n ⟨above, w'⟩).Good := by
  constructor
  · intro p a tag as own cs hp
    have keep : ∀ m v, d m = some ⟨some p, v⟩ → ∃ v, d.set n ⟨above, w'⟩ m = some ⟨some p, v⟩ := fun m v hm => by
      by_cases e : m = n
      · subst e; rw [hn] at hm; cases hm; exact ⟨w', d.set_same _ _⟩
      · exact ⟨v, (d.set_other _ e).trans hm⟩
    by_cases e : p = n
    · subst e
      rw [d.set_same] at hp
      cases hp
      obtain ⟨_, _, _, rfl⟩ := links _ _ _ _ rfl
      have := g.down hn
      exact ⟨this.1, fun m hm => (this.2 m hm).elim fun v hv => keep m v hv⟩
    · rw [d.set_other _ e] at hp
      have := g.down hp
      exact ⟨this.1, fun m hm => (this.2 m hm).elim fun v hv => keep m v hv⟩
  · intro m p v hm
    have : ∃ v, d m = some ⟨some p, v⟩ := by
      by_cases e : m = n
      · subst e; rw [d.set_same] at hm; cases hm; exact ⟨w, hn⟩
      · rw [d.set_other _ e] at hm; exact ⟨v, hm⟩
    obtain ⟨v, hm⟩ := this
    obtain ⟨a, tag, as, own, cs, hp, mem⟩ := g.up hm
    by_cases e : p = n
    · subst e
      rw [hn] at hp; cases hp
      obtain ⟨tag, as, own, rfl⟩ := back _ _ _ _ rfl
      exact ⟨_, _, _, _, _, d.set_same _ _, mem⟩
    · exact ⟨_, _, _, _, _, (d.set_other _ e).trans hp, mem⟩

/-- A new node without children. -/
theorem Dom.Good.new {d : Dom} (g : d.Good) {n : Nat} (hn : d n = none) {w : What} (leaf : ∀ tag as own cs, w = .element tag as own cs → cs = []) : (d.set n ⟨none, w⟩).Good := by
  constructor
  · intro p a tag as own cs hp
    by_cases e : p = n
    · subst e; rw [d.set_same] at hp; cases hp
      have := leaf _ _ _ _ rfl
      subst this; exact ⟨.nil, fun _ h => nomatch h⟩
    · rw [d.set_other _ e] at hp
      refine ⟨(g.down hp).1, fun m hm => ?_⟩
      obtain ⟨v, hv⟩ := (g.down hp).2 m hm
      exact ⟨v, (d.set_other _ fun e => by rw [e, hn] at hv; cases hv).trans hv⟩
  · intro m p v hm
    by_cases e : m = n
    · subst e; rw [d.set_same] at hm; cases hm
    · rw [d.set_other _ e] at hm
      obtain ⟨a, tag, as, own, cs, hp, mem⟩ := g.up hm
      exact ⟨_, _, _, _, _, (d.set_other _ fun e => by rw [e, hn] at hp; cases hp).trans hp, mem⟩

/-- A page where one node has another parent, and its parent has other children. -/
structure Linked (d d' : Dom) (p n : Nat) (cs cs' : List Nat) (now : Option Nat) : Prop where
  parent : ∀ above tag as own, d p = some ⟨above, .element tag as own cs⟩ → d' p = some ⟨above, .element tag as own cs'⟩
  node : ∀ above w, d n = some ⟨above, w⟩ → d' n = some ⟨now, w⟩
  others : ∀ m, m ≠ p → m ≠ n → d' m = d m

/-- `insertBefore` and `appendChild` of a node that is in no other one than the new parent. -/
theorem insert_right {d : Dom} (g : d.Good) {p n : Nat} {above from_ : Option Nat} {tag : Units} {as : List Attribute} {own : List Node} {cs cs' : List Nat} {w : What} {before : Option Nat}
    (hp : d p = some ⟨above, .element tag as own cs⟩) (hn : d n = some ⟨from_, w⟩) (ne : n ≠ p) (here : from_ = none ∨ from_ = some p) (to : insertAt before n (cs.erase n) = some cs')
    (nodup : cs'.Nodup) (mem : ∀ x, x ∈ cs' ↔ x = n ∨ x ∈ cs) :
    ∃ d', d.insert p n before = some d' ∧ d'.Good ∧ d' p = some ⟨above, .element tag as own cs'⟩ ∧ d' n = some ⟨some p, w⟩ ∧ ∀ m, m ≠ p → m ≠ n → d' m = d m := by
  have whole : ∃ d', d.insert p n before = some d' ∧ d' p = some ⟨above, .element tag as own cs'⟩ ∧ d' n = some ⟨some p, w⟩ ∧ ∀ m, m ≠ p → m ≠ n → d' m = d m := by
    rcases here with rfl | rfl
    · have out := g.no_child hn hp
      rw [List.erase_of_not_mem out] at to
      refine ⟨_, by simp only [Dom.insert, Dom.detach, hn, hp, to]; rfl, ?_, Dom.set_same _ _ _, fun m hmp hmn => ?_⟩
      · rw [Dom.set_other _ _ (Ne.symm ne), Dom.set_same]
      · rw [Dom.set_other _ _ hmn, Dom.set_other _ _ hmp]
    · have inside : n ∈ cs := by
        obtain ⟨_, _, _, _, _, e, m⟩ := g.up hn
        rw [hp] at e; cases e; exact m
      have e₁ : d.detach n = some ((d.set p ⟨above, .element tag as own (cs.erase n)⟩).set n ⟨none, w⟩) := by simp only [Dom.detach, hn, hp, inside, ite_true]
      refine ⟨_, by simp only [Dom.insert, e₁, Dom.set_same, Dom.set_other _ _ (Ne.symm ne), to]; rfl, ?_, Dom.set_same _ _ _, fun m hmp hmn => ?_⟩
      · rw [Dom.set_other _ _ (Ne.symm ne), Dom.set_same]
      · rw [Dom.set_other _ _ hmn, Dom.set_other _ _ hmp, Dom.set_other _ _ hmn, Dom.set_other _ _ hmp]
  obtain ⟨d', e, hp', hn', others⟩ := whole
  refine ⟨d', e, ⟨?_, ?_⟩, hp', hn', others⟩
  clear e
  · intro q a tag' as' own' ds hq
    have keep : ∀ m v, m ≠ n → d m = some ⟨some q, v⟩ → ∃ v, d' m = some ⟨some q, v⟩ := fun m v mn hm => by
      by_cases e : m = p
      · subst e; rw [hp] at hm; cases hm; exact ⟨_, hp'⟩
      · exact ⟨v, (others m e mn).trans hm⟩
    by_cases e : q = p
    · subst e
      rw [hp'] at hq; cases hq
      refine ⟨nodup, fun m hm => ?_⟩
      rcases (mem m).1 hm with rfl | hm
      · exact ⟨_, hn'⟩
      · by_cases mn : m = n
        · subst mn; exact ⟨_, hn'⟩
        · exact ((g.down hp).2 m hm).elim fun v hv => keep m v mn hv
    · have hq₀ : d q = some ⟨if q = n then from_ else a, .element tag' as' own' ds⟩ := by
        by_cases qn : q = n
        · subst qn; rw [hn'] at hq; cases hq; rw [ite_eq_left rfl]; exact hn
        · rw [ite_eq_right qn, ← others q e qn]; exact hq
      refine ⟨(g.down hq₀).1, fun m hm => ?_⟩
      obtain ⟨v, hv⟩ := (g.down hq₀).2 m hm
      refine keep m v (fun mn => ?_) hv
      subst mn
      rw [hn] at hv; cases hv
      rcases here with h | h
      · cases h
      · exact e (Option.some.inj h)
  · intro m q v hm
    have at_ : ∀ q a tag' as' own' ds, q ≠ p → d q = some ⟨a, .element tag' as' own' ds⟩ → ∃ a, d' q = some ⟨a, .element tag' as' own' ds⟩ := fun q a tag' as' own' ds qp hq => by
      by_cases qn : q = n
      · subst qn; rw [hn] at hq; cases hq; exact ⟨_, hn'⟩
      · exact ⟨a, (others q qp qn).trans hq⟩
    by_cases mn : m = n
    · subst mn
      rw [hn'] at hm; cases hm
      exact ⟨_, _, _, _, _, hp', (mem m).2 (.inl rfl)⟩
    · have hm₀ : ∃ v, d m = some ⟨some q, v⟩ := by
        by_cases mp : m = p
        · subst mp; rw [hp'] at hm; cases hm; exact ⟨_, hp⟩
        · rw [others m mp mn] at hm; exact ⟨v, hm⟩
      obtain ⟨v, hm₀⟩ := hm₀
      obtain ⟨a, tag', as', own', ds, hq, hmem⟩ := g.up hm₀
      by_cases qp : q = p
      · subst qp
        rw [hp] at hq; cases hq
        exact ⟨_, _, _, _, _, hp', (mem m).2 (.inr hmem)⟩
      · obtain ⟨a, hq⟩ := at_ q a tag' as' own' ds qp hq
        exact ⟨_, _, _, _, _, hq, hmem⟩

/-- `removeChild` of a child. -/
theorem remove_right {d : Dom} (g : d.Good) {p n : Nat} {above : Option Nat} {tag : Units} {as : List Attribute} {own : List Node} {cs : List Nat} (hp : d p = some ⟨above, .element tag as own cs⟩)
    (mem : n ∈ cs) (ne : n ≠ p) : ∃ d' w, (Op.remove p n).on d = some d' ∧ d'.Good ∧ d' p = some ⟨above, .element tag as own (cs.erase n)⟩ ∧ d n = some ⟨some p, w⟩ ∧ d' n = some ⟨none, w⟩ ∧
      ∀ m, m ≠ p → m ≠ n → d' m = d m := by
  obtain ⟨nodup, inside⟩ := g.down hp
  obtain ⟨w, hn⟩ := inside n mem
  refine ⟨(d.set p ⟨above, .element tag as own (cs.erase n)⟩).set n ⟨none, w⟩, w, by simp only [Op.on, Dom.detach, hn, hp, mem, ite_true], ?_, ?_, hn, Dom.set_same _ _ _, fun m hmp hmn => ?_⟩
  · have hp' : ((d.set p ⟨above, .element tag as own (cs.erase n)⟩).set n ⟨none, w⟩) p = some ⟨above, .element tag as own (cs.erase n)⟩ := by
      rw [Dom.set_other _ _ (Ne.symm ne), Dom.set_same]
    have hn' : ((d.set p ⟨above, .element tag as own (cs.erase n)⟩).set n ⟨none, w⟩) n = some ⟨none, w⟩ := Dom.set_same _ _ _
    have others : ∀ m, m ≠ p → m ≠ n → ((d.set p ⟨above, .element tag as own (cs.erase n)⟩).set n ⟨none, w⟩) m = d m := fun m hmp hmn => by
      rw [Dom.set_other _ _ hmn, Dom.set_other _ _ hmp]
    generalize (d.set p ⟨above, .element tag as own (cs.erase n)⟩).set n ⟨none, w⟩ = d' at hp' hn' others
    constructor
    · intro q a tag' as' own' ds hq
      have keep : ∀ m v, m ≠ n → d m = some ⟨some q, v⟩ → ∃ v, d' m = some ⟨some q, v⟩ := fun m v mn hm => by
        by_cases e : m = p
        · subst e; rw [hp] at hm; cases hm; exact ⟨_, hp'⟩
        · exact ⟨v, (others m e mn).trans hm⟩
      by_cases e : q = p
      · subst e
        rw [hp'] at hq; cases hq
        refine ⟨nodup.erase n, fun m hm => ?_⟩
        obtain ⟨mn, hm⟩ := nodup.mem_erase_iff.1 hm
        exact (inside m hm).elim fun v hv => keep m v mn hv
      · have hq₀ : d q = some ⟨if q = n then some p else a, .element tag' as' own' ds⟩ := by
          by_cases qn : q = n
          · subst qn; rw [hn'] at hq; cases hq; rw [ite_eq_left rfl]; exact hn
          · rw [ite_eq_right qn, ← others q e qn]; exact hq
        refine ⟨(g.down hq₀).1, fun m hm => ?_⟩
        obtain ⟨v, hv⟩ := (g.down hq₀).2 m hm
        refine keep m v (fun mn => ?_) hv
        subst mn
        rw [hn] at hv; cases hv; exact e rfl
    · intro m q v hm
      have mn : m ≠ n := fun e => by subst e; rw [hn'] at hm; cases hm
      have hm₀ : ∃ v, d m = some ⟨some q, v⟩ := by
        by_cases mp : m = p
        · subst mp; rw [hp'] at hm; cases hm; exact ⟨_, hp⟩
        · rw [others m mp mn] at hm; exact ⟨v, hm⟩
      obtain ⟨v, hm₀⟩ := hm₀
      obtain ⟨a, tag', as', own', ds, hq, hmem⟩ := g.up hm₀
      by_cases qp : q = p
      · subst qp
        rw [hp] at hq; cases hq
        exact ⟨_, _, _, _, _, hp', nodup.mem_erase_iff.2 ⟨mn, hmem⟩⟩
      · by_cases qn : q = n
        · subst qn; rw [hn] at hq; cases hq; exact ⟨_, _, _, _, _, hn', hmem⟩
        · exact ⟨_, _, _, _, _, (others q qp qn).trans hq, hmem⟩
  · rw [Dom.set_other _ _ (Ne.symm ne), Dom.set_same]
  · rw [Dom.set_other _ _ hmn, Dom.set_other _ _ hmp]

/-! ## Several operations -/

theorem Runs.append {ops ops' : List Op} {d d' d'' : Dom} (h : Runs ops d d') (h' : Runs ops' d' d'') : Runs (ops ++ ops') d d'' := by
  induction ops generalizing d with
  | nil => cases h; exact h'
  | cons op ops ih => obtain ⟨a, e, he, h⟩ := h; exact ⟨a, e, he, ih h⟩

theorem Runs.one {op : Op} {d d' : Dom} (a : op.isAllowed d) (h : op.on d = some d') : Runs [op] d d' := ⟨a, d', h, rfl⟩

/-- All changes of attributes of one element. -/
theorem changes_run {n : Nat} {above : Option Nat} {tag : Units} {own : List Node} {cs : List Nat} : ∀ (l : List Change) {d : Dom} {as : List Attribute}, d.Good →
    d n = some ⟨above, .element tag as own cs⟩ → ∃ d', Runs (l.map (.change n)) d d' ∧ d'.Good ∧ d' n = some ⟨above, .element tag (onAll l as) own cs⟩ ∧ ∀ m, m ≠ n → d' m = d m
  | [], d, as, g, h => ⟨d, rfl, g, h, fun _ _ => rfl⟩
  | c :: l, d, as, g, h => by
    have g' : (d.set n ⟨above, .element tag (c.on as) own cs⟩).Good := g.same_links h (fun _ _ _ _ e => by cases e; exact ⟨_, _, _, rfl⟩) fun _ _ _ _ e => by cases e; exact ⟨_, _, _, rfl⟩
    obtain ⟨d', r, g'', h', o⟩ := changes_run l g' (Dom.set_same _ _ _)
    exact ⟨d', ⟨trivial, _, by simp only [Op.on, h], r⟩, g'', h', fun m hm => (o m hm).trans (Dom.set_other _ _ hm)⟩

/-- `textContent = s` of an element without children that have numbers. -/
theorem content_run {d : Dom} (g : d.Good) {n : Nat} {above : Option Nat} {tag : Units} {as : List Attribute} {own : List Node} (h : d n = some ⟨above, .element tag as own []⟩) (s : Units) :
    ∃ d', Runs [.content n s] d d' ∧ d'.Good ∧ d' n = some ⟨above, .element tag as (textNode s) []⟩ ∧ ∀ m, m ≠ n → d' m = d m := by
  have same : d.loose [] = d := by funext m; simp [Dom.loose]
  refine ⟨d.set n ⟨above, .element tag as (textNode s) []⟩, .one trivial (by simp only [Op.on, h, same]), ?_, Dom.set_same _ _ _, fun m hm => Dom.set_other _ _ hm⟩
  exact g.same_links h (fun _ _ _ _ e => by cases e; exact ⟨_, _, _, rfl⟩) fun _ _ _ _ e => by cases e; exact ⟨_, _, _, rfl⟩

/-- What is above a node stays so as long as those above it have the same parents. -/
theorem above_same {d d' : Dom} {p a : Nat} (ha : Above d' a p) : (∀ m, Above d m p → (d' m).map Cell.parent = (d m).map Cell.parent) → Above d a p := by
  induction ha with
  | self => exact fun _ => .self
  | @up n q w hn above ih =>
    intro h
    have := h n .self
    rw [hn] at this
    cases e : d n with
    | none => rw [e] at this; cases this
    | some c =>
      obtain ⟨above', w'⟩ := c
      rw [e] at this
      simp only [Option.map_some, Option.some.injEq] at this
      subst this
      exact .up e (ih fun m hm => h m (.up e hm))

/-- None of these nodes is a node, or above it. So they can come into it. -/
def Free (d : Dom) (ns : List Nat) (p : Nat) : Prop := ∀ a, Above d a p → a ∉ ns

theorem Free.sub {d : Dom} {ns ms : List Nat} {p : Nat} (h : Free d ns p) (sub : ∀ x ∈ ms, x ∈ ns) : Free d ms p := fun a ha m => h a ha (sub a m)

theorem Free.keep {d d' : Dom} {ns : List Nat} {p : Nat} (h : Free d ns p) (others : ∀ m, m ≠ p → m ∉ ns → d' m = d m) (same : (d' p).map Cell.parent = (d p).map Cell.parent) : Free d' ns p := by
  intro a ha
  refine h a (above_same ha fun m hm => ?_)
  by_cases e : m = p
  · subst e; exact same
  · rw [others m e (h m hm)]

theorem Free.inner {d : Dom} {ns ms : List Nat} {p n : Nat} {w : What} (h : Free d ns p) (hn : d n = some ⟨some p, w⟩) (out : n ∉ ms) (sub : ∀ x ∈ ms, x ∈ ns) : Free d ms n := by
  intro a ha m
  cases ha with
  | self => exact out m
  | up e above => rw [hn] at e; cases e; exact h a above (sub a m)

/-! ## Moves on a page -/

/-- What a page has at a node, with these children. -/
def Parent (d : Dom) (p : Nat) (above : Option Nat) (tag : Units) (as : List Attribute) (own : List Node) (cs : List Nat) : Prop := d p = some ⟨above, .element tag as own cs⟩

theorem putOp_on (p : Nat) (before : Option Nat) (n : Nat) (d : Dom) : (putOp p before n).on d = d.insert p n before := by cases before <;> rfl
theorem putOp_allowed {p : Nat} {before : Option Nat} {n : Nat} {d : Dom} (h : ¬ Above d n p) : (putOp p before n).isAllowed d := by cases before <;> exact h

/-- Nodes that are put at a place, one after the other. They are in no other node, or in this one. -/
theorem puts_run {p : Nat} {before above : Option Nat} {tag : Units} {as : List Attribute} {own : List Node} : ∀ {ns cs cs' : List Nat} {d : Dom}, d.Good → Parent d p above tag as own cs →
    runMoves (ns.map (.put · before)) cs = some cs' → ns.Nodup → Free d ns p → (∀ n ∈ ns, ∃ from_ w, d n = some ⟨from_, w⟩ ∧ (from_ = none ∨ from_ = some p)) →
    ∃ d', Runs (ns.map (putOp p before)) d d' ∧ d'.Good ∧ Parent d' p above tag as own cs' ∧ (∀ n ∈ ns, ∀ from_ w, d n = some ⟨from_, w⟩ → d' n = some ⟨some p, w⟩) ∧ ∀ m, m ≠ p → m ∉ ns → d' m = d m
  | [], cs, cs', d, g, hp, hm, _, _, _ => by cases hm; exact ⟨d, rfl, g, hp, fun _ h => (nomatch h), fun _ _ _ => rfl⟩
  | n :: ns, cs, cs', d, g, hp, hm, nodup, free, from_ => by
    obtain ⟨nn, nodup⟩ := List.nodup_cons.1 nodup
    obtain ⟨f, w, hn, here⟩ := from_ n List.mem_cons_self
    have np : n ≠ p := fun e => free p .self (e ▸ List.mem_cons_self)
    have hm : ((Move.put n before).on cs).bind (runMoves (ns.map (.put · before))) = some cs' := hm
    cases to : (Move.put n before).on cs with
    | none => rw [to] at hm; cases hm
    | some c₁ =>
      rw [to] at hm
      have nd := (g.down hp).1
      obtain ⟨c, e, put⟩ := put_right (n := n) (before := before) nd fun b hb => by
        subst hb
        have : b ∈ cs.erase n := by
          simp only [Move.on, insertAt] at to
          split at to
          · assumption
          · cases to
        exact ⟨(nd.mem_erase_iff.1 this).2, (nd.mem_erase_iff.1 this).1⟩
      rw [to] at e; cases e
      obtain ⟨d₁, e₁, g₁, hp₁, hn₁, o₁⟩ := insert_right g hp hn np here to put.nodup put.mem
      have free₁ : Free d₁ (n :: ns) p := free.keep (fun m hmp hm => o₁ m hmp fun e => hm (e ▸ List.mem_cons_self)) (by rw [hp₁, show d p = _ from hp]; rfl)
      obtain ⟨d₂, r, g₂, hp₂, all, o₂⟩ := puts_run g₁ hp₁ hm nodup (free₁.sub fun x => List.mem_cons_of_mem _) fun m hm => by
        have mn : m ≠ n := fun e => nn (e ▸ hm)
        have mp : m ≠ p := fun e => free p .self (e ▸ List.mem_cons_of_mem _ hm)
        rw [o₁ m mp mn]; exact from_ m (List.mem_cons_of_mem _ hm)
      refine ⟨d₂, ⟨putOp_allowed fun h => free n h List.mem_cons_self, d₁, (putOp_on ..).trans e₁, r⟩, g₂, hp₂, fun m hm f' w' h => ?_, fun m hmp hm => ?_⟩
      · rcases List.mem_cons.1 hm with rfl | hm
        · rw [hn] at h; cases h
          rw [o₂ m np nn]; exact hn₁
        · have mn : m ≠ n := fun e => nn (e ▸ hm)
          have mp : m ≠ p := fun e => free p .self (e ▸ List.mem_cons_of_mem _ hm)
          exact all m hm f' w' ((o₁ m mp mn).trans h)
      · simp only [List.mem_cons, not_or] at hm
        rw [o₂ m hmp hm.2, o₁ m hmp hm.1]

/-- Children that go. -/
theorem drops_run {p : Nat} {above : Option Nat} {tag : Units} {as : List Attribute} {own : List Node} : ∀ {ns cs cs' : List Nat} {d : Dom}, d.Good → Parent d p above tag as own cs →
    runMoves (ns.map .drop) cs = some cs' → p ∉ ns → ∃ d', Runs (ns.map (.remove p)) d d' ∧ d'.Good ∧ Parent d' p above tag as own cs' ∧ ∀ m, m ≠ p → m ∉ ns → d' m = d m
  | [], cs, cs', d, g, hp, hm, _ => by cases hm; exact ⟨d, rfl, g, hp, fun _ _ _ => rfl⟩
  | n :: ns, cs, cs', d, g, hp, hm, pn => by
    simp only [List.mem_cons, not_or] at pn
    have hm : (if n ∈ cs then some (cs.erase n) else none).bind (runMoves (ns.map .drop)) = some cs' := hm
    split at hm
    · next mem =>
      obtain ⟨d₁, w, e, g₁, hp₁, _, _, o₁⟩ := remove_right g hp mem (Ne.symm pn.1)
      obtain ⟨d₂, r, g₂, hp₂, o₂⟩ := drops_run g₁ hp₁ hm pn.2
      refine ⟨d₂, ⟨trivial, d₁, e, r⟩, g₂, hp₂, fun m hmp hm => ?_⟩
      simp only [List.mem_cons, not_or] at hm
      rw [o₂ m hmp hm.2, o₁ m hmp hm.1]
    · cases hm

end ReactDom.Page
