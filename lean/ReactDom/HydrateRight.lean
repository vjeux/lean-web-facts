import ReactDom.Hydrate
import ReactDom.ParseRight
import ReactDom.Unknown

/-!
# React takes over the page of a server

What is so after `hydrateRoot` of `Hydrate.lean`, for any page that a server can have sent:

- `hydrated_taken`: where React reports no difference, it asks for nothing, and each fiber of the tree has a node that was there.
- `hydrated_asks`: then every later render asks for the same as after `createRoot`.
- `hydrate_same` and `hydrated_renders`: for the nodes of the same tree there is no difference, and after any later renders the page has the nodes of the last one.
- `difference_right`: after a difference React does what it does on a new page, and nothing of the server is left.
- `server_right`: the same from the text on that the server writes.

When React reports a difference stands in `Differences.lean`. All of this is about the descriptions of React, of the DOM and of the parser. `lake exe react-dom-check hydrate` compares these with
React, and nothing here is proved of React's own code.
-/

namespace ReactDom.Page

/-! ## The page that the parser has made -/

mutual
/-- The page has this node with the number `n`, and those inside with the numbers behind it. -/
def Item.At (d : Dom) (parent : Option Nat) (n : Nat) : Item → Prop
  | .text s => d n = some ⟨parent, .text s⟩
  | .comment => d n = some ⟨parent, .comment⟩
  | .element tag attributes children => d n = some ⟨parent, .element tag attributes [] (numbers (n + 1) children)⟩ ∧ AllAt d (some n) (n + 1) children
def AllAt (d : Dom) (parent : Option Nat) (n : Nat) : List Item → Prop
  | [] => True
  | i :: is => i.At d parent n ∧ AllAt d parent (n + i.size) is
end

theorem Item.size_pos (i : Item) : 0 < i.size := by cases i <;> unfold Item.size <;> omega

theorem sizeOfAll_append (is js : List Item) : sizeOfAll (is ++ js) = sizeOfAll is + sizeOfAll js := by
  induction is with
  | nil => simp [sizeOfAll]
  | cons i is ih => simp only [List.cons_append, sizeOfAll, ih, Nat.add_assoc]

theorem numbers_append (is js : List Item) (n : Nat) : numbers n (is ++ js) = numbers n is ++ numbers (n + sizeOfAll is) js := by
  induction is generalizing n with
  | nil => simp [sizeOfAll, numbers]
  | cons i is ih => simp only [List.cons_append, numbers, ih, sizeOfAll, Nat.add_assoc]

theorem allAt_append {d : Dom} {parent : Option Nat} (is js : List Item) (n : Nat) : AllAt d parent n (is ++ js) ↔ AllAt d parent n is ∧ AllAt d parent (n + sizeOfAll is) js := by
  induction is generalizing n with
  | nil => simp [sizeOfAll, AllAt]
  | cons i is ih => simp only [List.cons_append, AllAt, ih, sizeOfAll, Nat.add_assoc, and_assoc]

mutual
theorem Item.cells_length : ∀ (i : Item) (parent : Option Nat) (n : Nat), (i.cells parent n).length = i.size
  | .text _, _, _ | .comment, _, _ => by unfold Item.cells Item.size; rfl
  | .element _ _ children, parent, n => by unfold Item.cells Item.size; rw [List.length_cons, cellsOf_length children]; omega
theorem cellsOf_length : ∀ (is : List Item) (parent : Option Nat) (n : Nat), (cellsOf parent n is).length = sizeOfAll is
  | [], _, _ => by unfold cellsOf sizeOfAll; rfl
  | i :: is, parent, n => by unfold cellsOf sizeOfAll; rw [List.length_append, i.cells_length, cellsOf_length is]
end

mutual
theorem Item.cells_at : ∀ (i : Item) (parent : Option Nat) (n : Nat) (l r : List Cell), l.length = n → i.At (fun m => (l ++ i.cells parent n ++ r)[m]?) parent n
  | .text _, parent, n, l, r, h | .comment, parent, n, l, r, h => by unfold Item.cells Item.At; simp [← h]
  | .element tag attributes children, parent, n, l, r, h => by
    have inner := cellsOf_at children (some n) (n + 1) (l ++ [⟨parent, .element tag attributes [] (numbers (n + 1) children)⟩]) r (by simp [h])
    unfold Item.cells Item.At
    refine ⟨by simp [← h], ?_⟩
    simpa using inner
theorem cellsOf_at : ∀ (is : List Item) (parent : Option Nat) (n : Nat) (l r : List Cell), l.length = n → AllAt (fun m => (l ++ cellsOf parent n is ++ r)[m]?) parent n is
  | [], _, _, _, _, _ => by unfold AllAt; trivial
  | i :: is, parent, n, l, r, h => by
    have one := i.cells_at parent n l (cellsOf parent (n + i.size) is ++ r) h
    have rest := cellsOf_at is parent (n + i.size) (l ++ i.cells parent n) r (by rw [List.length_append, i.cells_length, h])
    unfold cellsOf AllAt
    simp only [List.append_assoc] at one rest ⊢
    exact ⟨one, rest⟩
end

/-- What the page of a server is. -/
theorem load_at (items : List Item) : load items 0 = some ⟨none, .element "div" [] [] (numbers 1 items)⟩ ∧ AllAt (load items) (some 0) 1 items := by
  have := (Item.element "div" [] items).cells_at none 0 [] [] rfl
  simp only [List.nil_append, List.append_nil] at this
  unfold Item.At at this; exact this

theorem load_beyond {items : List Item} {n : Nat} (h : 1 + sizeOfAll items ≤ n) : load items n = none := by
  have := (Item.element "div" [] items).cells_length none 0
  unfold Item.size at this
  unfold load
  simpa [this] using h

/-! ## What a fiber takes -/

/-- Comments beside each other. -/
def AllComments (is : List Item) : Prop := ∀ i ∈ is, i = .comment

theorem nextText_is {isTop : Bool} {m : Nat} {s : Units} {r : Rest} : ∀ {is : List Item} {n : Nat}, nextText isTop n is = some (m, s, r) →
    ∃ before, is = before ++ .text s :: r.items ∧ m = n + sizeOfAll before ∧ r.first = m + 1 ∧ (isTop = false → AllComments before)
  | [], _, h => by unfold nextText at h; cases h
  | .text t :: is, n, h => by
    unfold nextText at h; cases h
    exact ⟨[], rfl, by simp [sizeOfAll], rfl, fun _ _ h => nomatch h⟩
  | .comment :: is, n, h => by
    unfold nextText at h
    obtain ⟨before, rfl, rfl, e, c⟩ := nextText_is h
    exact ⟨.comment :: before, rfl, by simp only [sizeOfAll, Item.size]; omega, e, fun t i hi => (List.mem_cons.1 hi).elim id (c t i)⟩
  | .element a b c :: is, n, h => by
    unfold nextText at h
    split at h
    · next top =>
      obtain ⟨before, rfl, rfl, e, _⟩ := nextText_is h
      exact ⟨.element a b c :: before, rfl, by simp only [sizeOfAll]; omega, e, fun t => by rw [top] at t; cases t⟩
    · cases h

theorem nextElement_is {isTop : Bool} {tag : Units} {m : Nat} {children : List Item} {r : Rest} : ∀ {is : List Item} {n : Nat}, nextElement isTop tag n is = some (m, children, r) →
    ∃ before attributes, is = before ++ .element tag attributes children :: r.items ∧ m = n + sizeOfAll before ∧ r.first = m + 1 + sizeOfAll children ∧ (isTop = false → AllComments before)
  | [], _, h | .text _ :: _, _, h => by unfold nextElement at h; cases h
  | .comment :: is, n, h => by
    unfold nextElement at h
    obtain ⟨before, as, rfl, rfl, e, c⟩ := nextElement_is h
    exact ⟨.comment :: before, as, rfl, by simp only [sizeOfAll, Item.size]; omega, e, fun t i hi => (List.mem_cons.1 hi).elim id (c t i)⟩
  | .element t as inside :: is, n, h => by
    unfold nextElement at h
    split at h
    · next same =>
      cases h
      obtain rfl : t = tag := LawfulBEq.eq_of_beq same
      exact ⟨[], as, rfl, by simp [sizeOfAll], by simp only [Item.size]; omega, fun _ _ h => nomatch h⟩
    · split at h
      · next top =>
        obtain ⟨before, as', rfl, rfl, e, _⟩ := nextElement_is h
        exact ⟨.element t as inside :: before, as', rfl, by simp only [sizeOfAll]; omega, e, fun t => by rw [top] at t; cases t⟩
      · cases h

/-- Whether there's a comment at a number. -/
def Dom.isComment (d : Dom) (n : Nat) : Bool := match d n with
  | some ⟨_, .comment⟩ => true
  | _ => false

theorem comments_at {d : Dom} {parent : Option Nat} : ∀ {is : List Item} {n : Nat}, AllAt d parent n is → AllComments is → ∀ x ∈ numbers n is, d x = some ⟨parent, .comment⟩
  | [], _, _, _, _, hx => by unfold numbers at hx; cases hx
  | i :: is, n, h, c, x, hx => by
    obtain rfl := c i List.mem_cons_self
    unfold AllAt Item.At at h; unfold numbers at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact comments_at h.2 (fun j hj => c j (List.mem_cons_of_mem _ hj)) x hx

theorem numbers_within : ∀ (is : List Item) (n : Nat), Within n (n + sizeOfAll is) (numbers n is)
  | [], _, _, h => by unfold numbers at h; cases h
  | i :: is, n, x, hx => by
    have := i.size_pos
    unfold numbers at hx; unfold sizeOfAll
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := numbers_within is (n + i.size) x hx; omega

/-- The texts that some nodes of a page have inside. -/
inductive TextOf (d : Dom) : List Nat → Units → Prop where
  | nil : TextOf d [] []
  | comment {n : Nat} {parent : Option Nat} {ns : List Nat} {s : Units} (h : d n = some ⟨parent, .comment⟩) (rest : TextOf d ns s) : TextOf d (n :: ns) s
  | text {n : Nat} {parent : Option Nat} {ns : List Nat} {s s' : Units} (h : d n = some ⟨parent, .text s⟩) (rest : TextOf d ns s') : TextOf d (n :: ns) (s ++ s')
  | element {n : Nat} {parent : Option Nat} {tag : Units} {attributes : List Attribute} {cs ns : List Nat} {s s' : Units} (h : d n = some ⟨parent, .element tag attributes [] cs⟩)
    (inner : TextOf d cs s) (rest : TextOf d ns s') : TextOf d (n :: ns) (s ++ s')

theorem textOf_at {d : Dom} : ∀ (is : List Item) {parent : Option Nat} {n : Nat}, AllAt d parent n is → TextOf d (numbers n is) (textContentOf is)
  | [], _, _, _ => by unfold numbers textContentOf; exact .nil
  | .text s :: is, _, n, h => by unfold AllAt Item.At at h; unfold numbers textContentOf Item.textContent; exact .text h.1 (textOf_at is h.2)
  | .comment :: is, _, n, h => by unfold AllAt Item.At at h; unfold numbers textContentOf Item.textContent; exact .comment h.1 (textOf_at is h.2)
  | .element tag as cs :: is, _, n, h => by unfold AllAt Item.At at h; unfold numbers textContentOf Item.textContent; exact .element h.1.1 (textOf_at cs h.1.2) (textOf_at is h.2)

mutual
/-- The page has for a fiber the node that it has taken: a text for a text, and for an element one with the same tag, whose children are those that its fibers have taken, with comments between them.
Nothing is said of attributes. In an element with `suppressHydrationWarning` a text can be any other one. And in an element whose content is one text there can be anything, when all its texts together
are that one. -/
def Fiber.Taken (d : Dom) (parent : Nat) (isQuiet : Bool) : Fiber → Prop
  | .text _ n data _ => ∃ s, d n = some ⟨some parent, .text s⟩ ∧ (isQuiet = true ∨ isSameText s data = true)
  | .element _ n tag props _ _ children => ∃ attributes cs, d n = some ⟨some parent, .element (tag.map small) attributes [] cs⟩ ∧
    (props.only = none → cs.filter (!d.isComment ·) = hostsOf children) ∧ (∀ v, props.only = some v → ∃ s, TextOf d cs s ∧ (props.isQuiet = true ∨ isSameText s (v.text?.getD []) = true)) ∧
    AllTaken d n props.isQuiet children
  | .fragment _ _ _ children => AllTaken d parent isQuiet children
def AllTaken (d : Dom) (parent : Nat) (isQuiet : Bool) : List Fiber → Prop
  | [] => True
  | f :: fs => f.Taken d parent isQuiet ∧ AllTaken d parent isQuiet fs
end

/-- What fibers have taken of some nodes: each has a node of its own, and has kept everything else. At the top of the page other nodes can stand between, and elsewhere only comments. -/
structure Took (d : Dom) (parent n : Nat) (isTop isQuiet : Bool) (fs : List Fiber) (is : List Item) (fs' : List Fiber) (r : Rest) : Prop where
  split : ∃ before, is = before ++ r.items ∧ r.first = n + sizeOfAll before ∧ (hostsOf fs').Sublist (numbers n before) ∧ (isTop = false → (numbers n before).filter (!d.isComment ·) = hostsOf fs')
  within : Within n r.first (liveOf fs')
  nodup : (liveOf fs').Nodup
  /-- They are the fibers that were there, but for the numbers of the nodes. -/
  shape : seenAll (fun _ => 0) fs' = seenAll (fun _ => 0) fs
  taken : AllTaken d parent isQuiet fs'

theorem filter_comments {d : Dom} {parent : Option Nat} {is : List Item} {n : Nat} (h : AllAt d parent n is) (c : AllComments is) : (numbers n is).filter (!d.isComment ·) = [] :=
  List.filter_eq_nil_iff.2 fun x hx => by simp [Dom.isComment, comments_at h c x hx]

/-- One node that is taken, with those before it. -/
theorem split_one {d : Dom} {parent : Nat} {isTop : Bool} {n : Nat} {before rest : List Item} {i : Item} (h : AllAt d (some parent) n (before ++ i :: rest))
    (plain : d.isComment (n + sizeOfAll before) = false) (c : isTop = false → AllComments before) :
    ∃ before', before ++ i :: rest = before' ++ rest ∧ n + sizeOfAll before + i.size = n + sizeOfAll before' ∧
      ([n + sizeOfAll before].Sublist (numbers n before')) ∧ (isTop = false → (numbers n before').filter (!d.isComment ·) = [n + sizeOfAll before]) := by
  refine ⟨before ++ [i], by simp, by simp only [sizeOfAll_append, sizeOfAll]; omega, ?_, fun top => ?_⟩
  · rw [numbers_append]; unfold numbers numbers; exact List.sublist_append_right _ _
  · rw [numbers_append, List.filter_append, filter_comments ((allAt_append _ _ _).1 h).1 (c top)]
    unfold numbers numbers; simp [plain]

theorem allTaken_append {d : Dom} {parent : Nat} {isQuiet : Bool} {fs gs : List Fiber} (h : AllTaken d parent isQuiet fs) (h' : AllTaken d parent isQuiet gs) :
    AllTaken d parent isQuiet (fs ++ gs) := by
  induction fs with
  | nil => exact h'
  | cons f fs ih => unfold AllTaken at h; show f.Taken d parent isQuiet ∧ _; exact ⟨h.1, ih h.2⟩

theorem Took.append {d : Dom} {parent n : Nat} {isTop isQuiet : Bool} {fs gs fs' gs' : List Fiber} {is : List Item} {r r' : Rest} (h : Took d parent n isTop isQuiet fs is fs' r)
    (h' : Took d parent r.first isTop isQuiet gs r.items gs' r') : Took d parent n isTop isQuiet (fs ++ gs) is (fs' ++ gs') r' := by
  obtain ⟨before, rfl, e, sub, all⟩ := h.split
  obtain ⟨before', e₁, e₂, sub', all'⟩ := h'.split
  have le : n ≤ r.first := by omega
  have le' : r.first ≤ r'.first := by omega
  refine ⟨⟨before ++ before', by rw [e₁, List.append_assoc], by rw [e₂, e, sizeOfAll_append, Nat.add_assoc], ?_, fun top => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hostsOf_append, numbers_append, ← e]; exact sub.append sub'
  · rw [hostsOf_append, numbers_append, ← e, List.filter_append, all top, all' top]
  · rw [liveOf_append]; exact h.within.append h'.within le le'
  · rw [liveOf_append]; exact List.nodup_append.2 ⟨h.nodup, h'.nodup, h.within.apart h'.within⟩
  · have a := h.shape; have b := h'.shape
    simp only [seenAll_is] at a b ⊢
    rw [List.map_append, List.map_append, a, b]
  · exact allTaken_append h.taken h'.taken

mutual
/-- spec 031 FR9: a fiber that finds no difference has a node of the page, and so have all inside. -/
theorem took_fiber : ∀ (f : Fiber) {d : Dom} {parent n : Nat} {isTop isQuiet : Bool} {is : List Item} {f' : Fiber} {r : Rest}, AllAt d (some parent) n is →
    f.hydrate isTop isQuiet ⟨n, is⟩ = .ok (f', r) → Took d parent n isTop isQuiet [f] is [f'] r
  | .text p _ data old, d, parent, n, isTop, isQuiet, is, f', r, h, e => by
    unfold Fiber.hydrate at e
    split at e
    · cases e
    · next m s r' hn =>
      split at e
      · next same =>
        cases e
        obtain ⟨before, rfl, rfl, e, c⟩ := nextText_is (n := n) hn
        have here : d (n + sizeOfAll before) = some ⟨some parent, .text s⟩ := by have := ((allAt_append _ _ _).1 h).2; unfold AllAt Item.At at this; exact this.1
        obtain ⟨before', a₁, a₂, a₃, a₄⟩ := split_one h (by simp [Dom.isComment, here]) c
        unfold Item.size at a₂
        refine ⟨⟨before', a₁, e.trans a₂, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · simpa [hostsOf, Fiber.hosts] using a₃
        · simpa [hostsOf, Fiber.hosts] using a₄
        · intro x hx; simp only [liveOf, Fiber.live, List.append_nil, List.mem_singleton] at hx; omega
        · simp [liveOf, Fiber.live]
        · simp [seenAll, Fiber.seen]
        · simp only [AllTaken, Fiber.Taken, and_true]; exact ⟨s, here, by simpa using same⟩
      · cases e
  | .element p _ tag props old gone children, d, parent, n, isTop, isQuiet, is, f', r, h, e => by
    unfold Fiber.hydrate at e
    split at e
    · cases e
    · next m inside r' hn =>
      obtain ⟨before, as, rfl, rfl, e', c⟩ := nextElement_is (n := n) hn
      have here := ((allAt_append _ _ _).1 h).2
      unfold AllAt Item.At at here
      obtain ⟨⟨here, inner⟩, -⟩ := here
      obtain ⟨before', a₁, a₂, a₃, a₄⟩ := split_one h (by simp [Dom.isComment, here]) c
      unfold Item.size at a₂
      split at e
      · cases e
      · next children' left hc =>
        have took := took_all children inner hc
        obtain ⟨front, rfl, b₁, -, b₂⟩ := took.split
        rw [sizeOfAll_append] at a₂ e'
        split at e
        · cases e
        · next hl =>
          cases e
          have bounds := took.within
          refine ⟨⟨before', a₁, by omega, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
          · simpa [hostsOf, Fiber.hosts] using a₃
          · simpa [hostsOf, Fiber.hosts] using a₄
          · intro x hx
            simp only [liveOf, Fiber.live, List.append_nil, List.mem_cons] at hx
            rcases hx with rfl | hx
            · omega
            · have := bounds x hx; omega
          · simp only [liveOf, Fiber.live, List.append_nil]
            exact List.nodup_cons.2 ⟨fun hm => by have := bounds _ hm; omega, took.nodup⟩
          · simp [seenAll, Fiber.seen, took.shape]
          · simp only [AllTaken, Fiber.Taken, and_true]
            refine ⟨as, _, here, fun none_ => ?_, fun v hv => ⟨_, textOf_at _ inner, ?_⟩, took.taken⟩
            · unfold leftOver at hl
              rw [none_] at hl
              simp only at hl
              split at hl
              · next all =>
                have comments : AllComments left.items := fun i hi => by have := List.all_eq_true.1 all i hi; cases i <;> first | rfl | cases this
                rw [numbers_append, List.filter_append, b₂ rfl, filter_comments ((allAt_append _ _ _).1 inner).2 comments, List.append_nil]
              · cases hl
            · unfold leftOver at hl
              rw [hv] at hl
              simp only at hl
              split at hl
              · next same => simpa using same
              · cases hl
  | .fragment p isNew gone children, d, parent, n, isTop, isQuiet, is, f', r, h, e => by
    unfold Fiber.hydrate at e
    split at e
    · cases e
    · next children' r' hc =>
      cases e
      have took := took_all children h hc
      obtain ⟨before, a₁, a₂, a₃, a₄⟩ := took.split
      refine ⟨⟨before, a₁, a₂, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · simpa [hostsOf, Fiber.hosts] using a₃
      · simpa [hostsOf, Fiber.hosts] using a₄
      · simpa [liveOf, Fiber.live] using took.within
      · simpa [liveOf, Fiber.live] using took.nodup
      · simp [seenAll, Fiber.seen, took.shape]
      · simpa [AllTaken, Fiber.Taken] using took.taken
theorem took_all : ∀ (fs : List Fiber) {d : Dom} {parent n : Nat} {isTop isQuiet : Bool} {is : List Item} {fs' : List Fiber} {r : Rest}, AllAt d (some parent) n is →
    hydrateAll isTop isQuiet ⟨n, is⟩ fs = .ok (fs', r) → Took d parent n isTop isQuiet fs is fs' r
  | [], d, parent, n, isTop, isQuiet, is, fs', r, h, e => by
    unfold hydrateAll at e; cases e
    exact ⟨⟨[], rfl, by simp [sizeOfAll], by unfold hostsOf; exact List.nil_sublist _, fun _ => by simp [numbers, hostsOf]⟩, by unfold liveOf; exact fun _ h => (nomatch h),
      by unfold liveOf; exact .nil, rfl, by unfold AllTaken; trivial⟩
  | f :: fs, d, parent, n, isTop, isQuiet, is, fs', r, h, e => by
    unfold hydrateAll at e
    split at e
    · cases e
    · next f' r₁ hf =>
      split at e
      · cases e
      · next fs₁ r₂ hfs =>
        cases e
        have first := took_fiber f h hf
        obtain ⟨before, rfl, a, -⟩ := first.split
        exact first.append (took_all fs (a ▸ ((allAt_append _ _ _).1 h).2) hfs)
end

/-! ## The same fibers as after a first render -/

mutual
/-- When two fibers are the same but for the numbers of the nodes, there is a function that gives one of these for each of the others. -/
theorem Fiber.twin_of_shape : ∀ (f g : Fiber), g.seen (fun _ => 0) = f.seen (fun _ => 0) → f.live.Nodup → ∃ σ, g.seen id = f.seen σ
  | .text p n data o, .text q m data' o', h, _ => by
    unfold Fiber.seen at h; injection h with a _ b
    exact ⟨fun _ => m, by unfold Fiber.seen; rw [a, b]; rfl⟩
  | .element p n tag props o gone cs, .element q m tag' props' o' gone' cs', h, nodup => by
    unfold Fiber.seen at h; injection h with a _ b c _ _ d
    unfold Fiber.live at nodup
    obtain ⟨out, nodup⟩ := List.nodup_cons.1 nodup
    obtain ⟨σ, e⟩ := twins_of_shape cs cs' d nodup
    refine ⟨fun x => if x = n then m else σ x, ?_⟩
    unfold Fiber.seen
    have : seenAll (fun x => if x = n then m else σ x) cs = seenAll σ cs := seenAll_congr fun x hx => ite_eq_right fun (e : x = n) => out (e ▸ hx)
    rw [a, b, c, this, ite_eq_left rfl, e]; rfl
  | .fragment p b gone cs, .fragment q b' gone' cs', h, nodup => by
    unfold Fiber.seen at h; injection h with a _ _ d
    unfold Fiber.live at nodup
    obtain ⟨σ, e⟩ := twins_of_shape cs cs' d nodup
    exact ⟨σ, by unfold Fiber.seen; rw [a, e]⟩
  | .text .., .element .., h, _ | .text .., .fragment .., h, _ | .element .., .text .., h, _ | .element .., .fragment .., h, _ | .fragment .., .text .., h, _ | .fragment .., .element .., h, _ => by
    unfold Fiber.seen at h; cases h
theorem twins_of_shape : ∀ (fs gs : List Fiber), seenAll (fun _ => 0) gs = seenAll (fun _ => 0) fs → (liveOf fs).Nodup → ∃ σ, seenAll id gs = seenAll σ fs
  | [], [], _, _ => ⟨id, rfl⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by unfold seenAll at h; cases h
  | f :: fs, g :: gs, h, nodup => by
    unfold seenAll at h; injection h with a b
    unfold liveOf at nodup
    obtain ⟨n₁, n₂, apart⟩ := List.nodup_append.1 nodup
    obtain ⟨σ, e⟩ := f.twin_of_shape g a n₁
    obtain ⟨τ, e'⟩ := twins_of_shape fs gs b n₂
    refine ⟨fun x => if x ∈ f.live then σ x else τ x, ?_⟩
    unfold seenAll
    rw [e, e', Fiber.seen_congr (σ := fun x => if x ∈ f.live then σ x else τ x) (τ := σ) fun x hx => ite_eq_left hx,
      seenAll_congr (σ := fun x => if x ∈ f.live then σ x else τ x) (τ := τ) fun x hx => ite_eq_right fun hf => apart x hf x hx rfl]
end

/-- `placeChild` notes for a new fiber whether it has to be put at its place. Nothing else depends on `tracks` where there are no fibers of before. -/
def Plan.still (p : Plan) : Plan := { p with isPlaced := false }

theorem fiber_still (t : Tree) (p : Option Plan) (m : Made) :
    seenAll id (fiber (p.map Plan.still) t m).1.toList = seenAll id (fiber p t m).1.toList ∧ (fiber (p.map Plan.still) t m).2 = (fiber p t m).2 := by
  cases p with
  | none => exact ⟨rfl, rfl⟩
  | some p =>
    obtain ⟨index, old, isPlaced⟩ := p
    unfold fiber
    cases t with
    | nothing | bool => exact ⟨rfl, rfl⟩
    | text s => cases old with
      | none => exact ⟨rfl, rfl⟩
      | some f => cases f <;> exact ⟨rfl, rfl⟩
    | number x => cases old with
      | none => exact ⟨rfl, rfl⟩
      | some f => cases f <;> exact ⟨rfl, rfl⟩
    | list | fragment => exact ⟨rfl, rfl⟩
    | element => cases old with
      | none => exact ⟨rfl, rfl⟩
      | some f => cases f <;> exact ⟨rfl, rfl⟩

theorem seenAll_append (σ : Nat → Nat) (fs gs : List Fiber) : seenAll σ (fs ++ gs) = seenAll σ fs ++ seenAll σ gs := by simp only [seenAll_is, List.map_append]

theorem fibers_still : ∀ (ts : List Tree) (ps : List (Option Plan)) (m : Made),
    seenAll id (fibers (ps.map (Option.map Plan.still)) ts m).1 = seenAll id (fibers ps ts m).1 ∧ (fibers (ps.map (Option.map Plan.still)) ts m).2 = (fibers ps ts m).2
  | [], ps, m => by cases ps <;> exact ⟨by unfold fibers; rfl, by unfold fibers; rfl⟩
  | t :: ts, [], m => ⟨rfl, rfl⟩
  | t :: ts, p :: ps, m => by
    obtain ⟨a, b⟩ := fiber_still t p m
    obtain ⟨c, d⟩ := fibers_still ts ps (fiber p t m).2
    rw [List.map_cons]
    unfold fibers
    simp only [seenAll_append, a, b, c, d, and_self]

theorem fromMap_still : ∀ (ts : List Tree) (last index : Nat), (fromMap false [] last index ts).1 = (fromMap true [] last index ts).1.map (Option.map Plan.still)
  | [], _, _ => rfl
  | t :: ts, last, index => by
    unfold fromMap
    cases formOf t with
    | none => simp only [fromMap_still ts, List.map_cons, Option.map_none]
    | some fk => exact congrArg (some _ :: ·) (fromMap_still ts last (index + 1))

/-- The fibers of a page that is there and those of a new one are the same. -/
theorem children_still (t : Tree) (m : Made) : seenAll id (children false [] t m).1 = seenAll id (children true [] t m).1 ∧ (children false [] t m).2.2 = (children true [] t m).2.2 := by
  have one (t : Tree) : (single false [] t).1 = (single true [] t).1.map Plan.still := by
    unfold single
    cases formOf t with
    | none => rfl
    | some fk => obtain ⟨form, key⟩ := fk; cases form <;> rfl
  have inside (t : Tree) : seenAll id (level false [] t m).1 = seenAll id (level true [] t m).1 ∧ (level false [] t m).2.2 = (level true [] t m).2.2 := by
    cases t with
    | list ts =>
      unfold level items
      cases ts with
      | nil => unfold inOrder; exact ⟨rfl, rfl⟩
      | cons t ts => unfold inOrder; simp only [fromMap_still]; exact fibers_still (t :: ts) _ m
    | nothing | bool | text | number | element | fragment => unfold level; simp only [one]; exact fiber_still _ _ m
  cases t with
  | fragment key content => cases key <;> (unfold children; exact inside _)
  | nothing | bool | text | number | list | element => unfold children; exact inside _

mutual
theorem Fiber.seen_seen (σ : Nat → Nat) : ∀ f : Fiber, (f.seen id).seen σ = f.seen σ
  | .text .. => by simp only [Fiber.seen, id]
  | .element _ _ _ _ _ _ children => by simp only [Fiber.seen, id, seenAll_seen σ children]
  | .fragment _ _ _ children => by simp only [Fiber.seen, seenAll_seen σ children]
theorem seenAll_seen (σ : Nat → Nat) : ∀ fs : List Fiber, seenAll σ (seenAll id fs) = seenAll σ fs
  | [] => rfl
  | f :: fs => by simp only [seenAll, f.seen_seen σ, seenAll_seen σ fs]
end

mutual
theorem Fiber.shows_seen (σ : Nat → Nat) : ∀ f : Fiber, (f.seen σ).shows = f.shows
  | .text .. => by unfold Fiber.seen Fiber.shows; rfl
  | .element _ _ _ _ _ _ children => by unfold Fiber.seen Fiber.shows; rw [showsAll_seen σ children]
  | .fragment _ _ _ children => by unfold Fiber.seen Fiber.shows; exact showsAll_seen σ children
theorem showsAll_seen (σ : Nat → Nat) : ∀ fs : List Fiber, showsAll (seenAll σ fs) = showsAll fs
  | [] => rfl
  | f :: fs => by unfold seenAll showsAll; rw [f.shows_seen σ, showsAll_seen σ fs]
end

/-! ## A page that is taken over without a difference -/

/-- The fibers of a first render have nodes of their own. -/
theorem first_fibers {t : Tree} (proper : t.Proper) : (liveOf (children false [] t { ops := [], next := 1 }).1).Nodup ∧
    Within 1 (children false [] t { ops := [], next := 1 }).2.2.next (liveOf (children false [] t { ops := [], next := 1 }).1) ∧
    1 ≤ (children false [] t { ops := [], next := 1 }).2.2.next ∧ AllSound (children false [] t { ops := [], next := 1 }).1 ∧ Ordered (children false [] t { ops := [], next := 1 }).1 := by
  have on_ := container_on []
  obtain ⟨d, new, -, -, order⟩ := children_new t (m := { ops := [], next := 1 }) proper on_.good on_.unused
  exact ⟨new.nodup, new.within, new.makes.up, new.sound, order⟩

theorem takeOver_ok {items : List Item} {t : Tree} {root : Root} {ops : List Op} (h : hydrateRoot items t = (root, ops, none)) :
    ops = [] ∧ root.next = 1 + sizeOfAll items ∧ ∃ r, hydrateAll true false ⟨1, items⟩ (children false [] t { ops := [], next := 1 }).1 = .ok (root.fibers, r) := by
  unfold hydrateRoot takeOver at h
  split at h
  · next fibers e =>
    cases h
    split at e
    · cases e
    · cases hh : hydrateAll true false ⟨1, items⟩ (children false [] t { ops := [], next := 1 }).1 with
      | error => rw [hh] at e; cases e
      | ok x => rw [hh] at e; cases e; exact ⟨rfl, rfl, x.2, rfl⟩
  · cases h

/-- spec 031 FR9: **when React reports no difference, each of its fibers has a node that was there**, whatever the server has sent. They are the fibers of the tree, and `Fiber.Taken` says what has to
be so of their nodes, and so what React doesn't look at. Nothing is asked of the DOM. At the top of the page other nodes can be there in addition. -/
theorem hydrated_taken {items : List Item} {t : Tree} {root : Root} {ops : List Op} (h : hydrateRoot items t = (root, ops, none)) :
    ops = [] ∧ showsAll root.fibers = nodes t ∧ AllTaken (load items) 0 false root.fibers ∧ (hostsOf root.fibers).Sublist (numbers 1 items) := by
  obtain ⟨rfl, -, r, e⟩ := takeOver_ok h
  have took := took_all _ (load_at items).2 e
  obtain ⟨before, is, -, sub, -⟩ := took.split
  refine ⟨rfl, ?_, took.taken, ?_⟩
  · rw [← showsAll_seen (fun _ => 0), took.shape, showsAll_seen]; exact children_shows t false [] _
  · rw [is, numbers_append]; exact sub.trans (List.sublist_append_left _ _)

/-- spec 031 FR9: **when React reports no difference, every later render asks for the same as after `createRoot` and a first render.** `σ` gives for each node that React would have made the one that
was there instead, and for other ones others. A new node of a later render gets the next number, and no node of the page has that one. This holds whatever the server has sent, also where React hasn't
seen that it's something else. -/
theorem hydrated_asks {items : List Item} {t : Tree} (proper : t.Proper) {root : Root} {ops : List Op} (h : hydrateRoot items t = (root, ops, none)) :
    root.next = 1 + sizeOfAll items ∧ ∃ σ : Nat → Nat, Root.Twin σ (({} : Root).render t).1 root ∧
      (∀ a ∈ liveOf (({} : Root).render t).1.fibers, ∀ b ∈ liveOf (({} : Root).render t).1.fibers, σ a = σ b → a = b) ∧
      ∀ ts, root.asks ts = ((({} : Root).render t).1.asks ts).map (·.map (Op.renumber σ)) := by
  obtain ⟨rfl, next, r, e⟩ := takeOver_ok h
  have took := took_all _ (load_at items).2 e
  obtain ⟨nodup, within, le, -, -⟩ := first_fibers proper
  obtain ⟨σ₀, twin⟩ := twins_of_shape _ _ took.shape nodup
  obtain ⟨same, made⟩ := children_still t { ops := [], next := 1 }
  have fibers₁ : (({} : Root).render t).1.fibers = (children true [] t { ops := [], next := 1 }).1 := rfl
  have next₁ : (({} : Root).render t).1.next = (children true [] t { ops := [], next := 1 }).2.2.next := rfl
  have live : liveOf (children false [] t { ops := [], next := 1 }).1 = liveOf (children true [] t { ops := [], next := 1 }).1 := by
    have := congrArg liveOf same
    simpa [liveOf_seen] using this
  rw [live, made] at within
  rw [made] at le
  rw [← seenAll_seen σ₀ (children false [] t { ops := [], next := 1 }).1, same, seenAll_seen] at twin
  generalize (children true [] t { ops := [], next := 1 }) = first at *
  let σ : Nat → Nat := fun x => if x = 0 then 0 else if first.2.2.next ≤ x then 1 + sizeOfAll items + (x - first.2.2.next) else σ₀ x
  have old {x : Nat} (hx : x ∈ liveOf first.1) : σ x = σ₀ x := by
    have := within x hx
    show (if x = 0 then 0 else if _ ≤ x then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have twin : Root.Twin σ (({} : Root).render t).1 root := by
    refine ⟨?_, fun k => ?_, ite_eq_left rfl⟩
    · unfold Twins; rw [fibers₁, ← seenAll_is, ← seenAll_is, twin]; exact (seenAll_congr fun x hx => old hx).symm
    · rw [next₁, next]
      show (if first.2.2.next + k = 0 then 0 else if _ ≤ _ then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  refine ⟨next, σ, twin, fun a ha b hb same => ?_, fun ts => renders_alike ts twin⟩
  have all := twin.fibers.live ▸ took.nodup
  exact inj_of all a ha b hb same
where
  inj_of {σ : Nat → Nat} {l : List Nat} (h : (l.map σ).Nodup) : ∀ a ∈ l, ∀ b ∈ l, σ a = σ b → a = b := by
    induction l with
    | nil => intro _ h; cases h
    | cons x l ih =>
      obtain ⟨out, h⟩ := List.nodup_cons.1 h
      intro a ha b hb e
      rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
      · rw [ea, eb]
      · exact absurd (ea ▸ e ▸ List.mem_map_of_mem hb') out
      · exact absurd (eb ▸ e ▸ List.mem_map_of_mem ha') out
      · exact ih h a ha' b hb' e

/-! ## The same tree -/

/-- Nodes without the comments. -/
def bareOf : List Item → List Node
  | [] => []
  | .text s :: is => .text s :: bareOf is
  | .comment :: is => bareOf is
  | .element tag attributes children :: is => .element tag attributes (bareOf children) :: bareOf is

theorem bareOf_withComments : ∀ (ns : List Node) (after : Bool), bareOf (withComments after ns) = ns
  | [], _ => by unfold withComments bareOf; rfl
  | .text s :: ns, after => by unfold withComments; cases after <;> simp [bareOf, bareOf_withComments ns true]
  | .element tag as cs :: ns, after => by unfold withComments Node.item; simp [bareOf, bareOf_withComments ns false, bareOf_withComments cs false]

theorem bare_nil : ∀ {is : List Item}, bareOf is = [] → AllComments is
  | [], _, _, h => nomatch h
  | .comment :: is, h, i, hi => by unfold bareOf at h; exact (List.mem_cons.1 hi).elim id (bare_nil h i)
  | .text _ :: _, h, _, _ | .element .. :: _, h, _, _ => by unfold bareOf at h; cases h

theorem bare_cons {m : Node} {ns : List Node} : ∀ {is : List Item}, bareOf is = m :: ns → ∃ cs i rest, is = cs ++ i :: rest ∧ AllComments cs ∧ bareOf [i] = [m] ∧ bareOf rest = ns
  | [], h => by unfold bareOf at h; cases h
  | .comment :: is, h => by
    unfold bareOf at h
    obtain ⟨cs, i, rest, rfl, c, one, e⟩ := bare_cons h
    exact ⟨.comment :: cs, i, rest, rfl, fun j hj => (List.mem_cons.1 hj).elim id (c j), one, e⟩
  | .text s :: is, h => by unfold bareOf at h; injection h with a b; exact ⟨[], _, _, rfl, (fun _ h => nomatch h), by simp [bareOf, a], b⟩
  | .element tag as cs :: is, h => by unfold bareOf at h; injection h with a b; exact ⟨[], _, _, rfl, (fun _ h => nomatch h), by simp [bareOf, a], b⟩

theorem nextText_comments {isTop : Bool} {s : Units} {rest : List Item} : ∀ {cs : List Item} {n : Nat}, AllComments cs →
    nextText isTop n (cs ++ .text s :: rest) = some (n + sizeOfAll cs, s, ⟨n + sizeOfAll cs + 1, rest⟩)
  | [], _, _ => by simp [nextText, sizeOfAll]
  | c :: cs, n, h => by
    obtain rfl := h c List.mem_cons_self
    rw [List.cons_append]; unfold nextText
    rw [nextText_comments fun i hi => h i (List.mem_cons_of_mem _ hi)]
    simp only [sizeOfAll, Item.size, Nat.add_assoc]

theorem nextElement_comments {isTop : Bool} {tag : Units} {as : List Attribute} {inside rest : List Item} : ∀ {cs : List Item} {n : Nat}, AllComments cs →
    nextElement isTop tag n (cs ++ .element tag as inside :: rest) = some (n + sizeOfAll cs, inside, ⟨n + sizeOfAll cs + (1 + sizeOfAll inside), rest⟩)
  | [], _, _ => by simp [nextElement, sizeOfAll, Item.size]
  | c :: cs, n, h => by
    obtain rfl := h c List.mem_cons_self
    rw [List.cons_append]; unfold nextElement
    rw [nextElement_comments fun i hi => h i (List.mem_cons_of_mem _ hi)]
    simp only [sizeOfAll, Item.size, Nat.add_assoc]

theorem textContent_comments : ∀ {is : List Item}, AllComments is → textContentOf is = []
  | [], _ => rfl
  | i :: is, h => by
    obtain rfl := h i List.mem_cons_self
    unfold textContentOf Item.textContent; exact textContent_comments fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem textContent_bare {s : Units} {is : List Item} (h : bareOf is = textNode s) : textContentOf is = s := by
  have append : ∀ cs js, textContentOf (cs ++ js) = textContentOf cs ++ textContentOf js := by
    intro cs js
    induction cs with
    | nil => rfl
    | cons c cs ih => simp only [List.cons_append, textContentOf, ih, List.append_assoc]
  cases s with
  | nil => exact textContent_comments (bare_nil h)
  | cons u s =>
    obtain ⟨cs, i, rest, rfl, c, one, e⟩ := bare_cons (show bareOf is = .text (u :: s) :: [] from h)
    rw [append, textContent_comments c]
    cases i with
    | comment | element => simp [bareOf] at one
    | text t =>
      unfold bareOf at one; injection one with a; injection a with a; subst a
      unfold textContentOf Item.textContent; rw [textContent_comments (bare_nil e)]; simp

/-- What a node that React has no fiber for counts as: the text of an element that has nothing else, or nothing. -/
def Dom.textAt (d : Dom) (n : Nat) : List Node := match d n with
  | some ⟨_, .text s⟩ => [.text s]
  | _ => []

theorem textAt_comments {d : Dom} {ns : List Nat} (h : ∀ x ∈ ns, d.isComment x = true) : ns.flatMap d.textAt = [] := by
  refine List.flatMap_eq_nil_iff.2 fun x hx => ?_
  have := h x hx
  unfold Dom.isComment at this; unfold Dom.textAt
  split at this
  · next e => rw [e]
  · cases this

theorem textAt_bare {d : Dom} {parent : Option Nat} {s : Units} {is : List Item} {n : Nat} (at_ : AllAt d parent n is) (h : bareOf is = textNode s) : (numbers n is).flatMap d.textAt = textNode s := by
  have comments {is : List Item} {n : Nat} (at_ : AllAt d parent n is) (c : AllComments is) : (numbers n is).flatMap d.textAt = [] :=
    textAt_comments fun x hx => by simp [Dom.isComment, comments_at at_ c x hx]
  cases s with
  | nil => exact comments at_ (bare_nil h)
  | cons u s =>
    obtain ⟨cs, i, rest, rfl, c, one, e⟩ := bare_cons (show bareOf is = .text (u :: s) :: [] from h)
    obtain ⟨a, b⟩ := (allAt_append _ _ _).1 at_
    rw [numbers_append, List.flatMap_append, comments a c]
    cases i with
    | comment | element => simp [bareOf] at one
    | text t =>
      unfold bareOf at one; injection one with w; injection w with w; subst w
      unfold AllAt Item.At at b
      unfold numbers; rw [List.flatMap_cons, comments b.2 (bare_nil e)]
      simp [Dom.textAt, b.1, textNode]

mutual
/-- A node that a fiber has taken is no comment. -/
theorem Fiber.Taken.plain {d : Dom} : ∀ {f : Fiber} {parent : Nat} {isQuiet : Bool}, f.Taken d parent isQuiet → ∀ x ∈ f.live, d.isComment x = false
  | .text .., _, _, h, x, hx => by
    unfold Fiber.Taken at h; unfold Fiber.live at hx
    obtain ⟨s, h, -⟩ := h
    rw [List.mem_singleton.1 hx]; simp [Dom.isComment, h]
  | .element .., _, _, h, x, hx => by
    unfold Fiber.Taken at h; unfold Fiber.live at hx
    obtain ⟨as, cs, h, -, -, inner⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [Dom.isComment, h]
    · exact AllTaken.plain inner x hx
  | .fragment .., _, _, h, x, hx => by unfold Fiber.Taken at h; unfold Fiber.live at hx; exact AllTaken.plain h x hx
theorem AllTaken.plain {d : Dom} : ∀ {fs : List Fiber} {parent : Nat} {isQuiet : Bool}, AllTaken d parent isQuiet fs → ∀ x ∈ liveOf fs, d.isComment x = false
  | [], _, _, _, x, hx => by unfold liveOf at hx; cases hx
  | f :: fs, _, _, h, x, hx => by unfold AllTaken at h; unfold liveOf at hx; exact (List.mem_append.1 hx).elim (h.1.plain x) (AllTaken.plain h.2 x)
end

theorem isSameText_self (s : Units) : isSameText s s = true := by simp [isSameText]

theorem bare_one_text {i : Item} {s : Units} (h : bareOf [i] = [.text s]) : i = .text s := by cases i <;> simp [bareOf] at h; rw [h]
theorem bare_one_element {i : Item} {tag : Units} {as : List Attribute} {cs : List Node} (h : bareOf [i] = [.element tag as cs]) : ∃ inside, i = .element tag as inside ∧ bareOf inside = cs := by
  cases i <;> simp [bareOf] at h
  obtain ⟨rfl, rfl, h⟩ := h; exact ⟨_, rfl, h⟩

/-- A node that isn't an element. -/
def Dom.isLeaf (d : Dom) (n : Nat) : Prop := d.isComment n = true ∨ ∃ parent s, d n = some ⟨parent, .text s⟩

theorem comments_range {d : Dom} {parent : Option Nat} : ∀ {is : List Item} {n : Nat}, AllAt d parent n is → AllComments is → ∀ x, n ≤ x → x < n + sizeOfAll is → d.isComment x = true
  | [], n, _, _, x, ha, hb => by unfold sizeOfAll at hb; omega
  | i :: is, n, h, c, x, ha, hb => by
    obtain rfl := c i List.mem_cons_self
    unfold AllAt Item.At Item.size at h; unfold sizeOfAll Item.size at hb
    by_cases e : x = n
    · subst e; simp [Dom.isComment, h.1]
    · exact comments_range h.2 (fun j hj => c j (List.mem_cons_of_mem _ hj)) x (by omega) (by omega)

theorem leaves_range {d : Dom} {parent : Option Nat} {s : Units} {is : List Item} {n : Nat} (h : AllAt d parent n is) (same : bareOf is = textNode s) (x : Nat)
    (ha : n ≤ x) (hb : x < n + sizeOfAll is) : d.isLeaf x := by
  cases s with
  | nil => exact .inl (comments_range h (bare_nil same) x ha hb)
  | cons u s =>
    obtain ⟨cs, i, rest, rfl, c, one, e⟩ := bare_cons (show bareOf is = .text (u :: s) :: [] from same)
    obtain rfl := bare_one_text one
    obtain ⟨a, b⟩ := (allAt_append _ _ _).1 h
    unfold AllAt Item.At Item.size at b
    simp only [sizeOfAll_append, sizeOfAll, Item.size] at hb
    by_cases before : x < n + sizeOfAll cs
    · exact .inl (comments_range a c x ha before)
    · by_cases here : x = n + sizeOfAll cs
      · rw [here]; exact .inr ⟨_, _, b.1⟩
      · exact .inl (comments_range b.2 (bare_nil e) x (by omega) (by omega))

/-- Of the numbers from `a` to `b` these are the ones that React knows. -/
def Knows (known : Nat → Bool) (a b : Nat) (ns : List Nat) : Prop := ∀ x, a ≤ x → x < b → (known x = true ↔ x ∈ ns)

theorem outlineOf_is (ns : List Node) : outlineOf ns = ns.map Node.outline := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [outlineOf, ih, List.map_cons]

theorem outline_text {ms : List Node} {s : Units} (h : outlineOf ms = outlineOf [.text s]) : ms = [.text s] := by
  cases ms with
  | nil => simp [outlineOf] at h
  | cons m ms =>
    simp only [outlineOf, List.cons.injEq] at h
    obtain ⟨a, b⟩ := h
    have none_ : ms = [] := by rw [outlineOf_is] at b; exact List.map_eq_nil_iff.1 b
    cases m with
    | text t => unfold Node.outline at a; rw [none_, a]
    | element => unfold Node.outline at a; cases a

theorem outline_element {ms cs : List Node} {tag : Units} {as : List Attribute} (h : outlineOf ms = outlineOf [.element tag as cs]) :
    ∃ as' cs', ms = [.element tag as' cs'] ∧ outlineOf cs' = outlineOf cs := by
  cases ms with
  | nil => simp [outlineOf] at h
  | cons m ms =>
    simp only [outlineOf, List.cons.injEq] at h
    obtain ⟨a, b⟩ := h
    have none_ : ms = [] := by rw [outlineOf_is] at b; exact List.map_eq_nil_iff.1 b
    cases m with
    | text => unfold Node.outline at a; cases a
    | element tag' as' cs' => unfold Node.outline at a; injection a with a _ c; exact ⟨as', cs', by rw [none_, a], c⟩

theorem outline_textNode {ms : List Node} {s : Units} (h : outlineOf ms = outlineOf (textNode s)) : ms = textNode s := by
  cases s with
  | nil => have h : outlineOf ms = [] := h; rw [outlineOf_is] at h; exact List.map_eq_nil_iff.1 h
  | cons u s => exact outline_text h

theorem outline_split {ms as bs : List Node} (h : outlineOf ms = outlineOf (as ++ bs)) :
    ∃ ms₁ ms₂, ms = ms₁ ++ ms₂ ∧ outlineOf ms₁ = outlineOf as ∧ outlineOf ms₂ = outlineOf bs ∧ ms₁.length = as.length := by
  simp only [outlineOf_is, List.map_append] at h ⊢
  obtain ⟨ms₁, ms₂, rfl, a, b⟩ := List.map_eq_append_iff.1 h
  exact ⟨ms₁, ms₂, rfl, a, b, by simpa using congrArg List.length a⟩

/-- Of the nodes in an element React knows all but the comments, when its fibers have taken what they need and only comments are left. -/
theorem known_children {d : Dom} {parent n : Nat} {isQuiet : Bool} {fs fs' : List Fiber} {is : List Item} {r : Rest} {known : Nat → Bool} (h : AllAt d (some parent) n is)
    (e : hydrateAll false isQuiet ⟨n, is⟩ fs = .ok (fs', r)) (rest : AllComments r.items) (k : Knows known n (n + sizeOfAll is) (liveOf fs')) :
    (numbers n is).filter known = hostsOf fs' ∧ ((numbers n is).filter (!known ·)).flatMap d.textAt = [] := by
  have took := took_all fs h e
  obtain ⟨before, rfl, -, -, all⟩ := took.split
  have hosts : (numbers n (before ++ r.items)).filter (!d.isComment ·) = hostsOf fs' := by
    rw [numbers_append, List.filter_append, all rfl, filter_comments ((allAt_append _ _ _).1 h).2 rest, List.append_nil]
  have knows : ∀ x ∈ numbers n (before ++ r.items), known x = !d.isComment x := fun x hx => by
    have bounds := numbers_within _ n x hx
    have k := k x bounds.1 bounds.2
    cases hc : d.isComment x with
    | true => rw [Bool.not_true, ← Bool.not_eq_true, k]; exact fun hl => by rw [took.taken.plain x hl] at hc; cases hc
    | false => exact k.2 ((hostsOf_live fs').subset (hosts ▸ List.mem_filter.2 ⟨hx, by simp [hc]⟩))
  refine ⟨(List.filter_congr knows).trans hosts, textAt_comments fun x hx => ?_⟩
  have := List.mem_filter.1 hx
  rw [knows x this.1] at this; simpa using this.2

mutual
/-- spec 031 FR9: when the page has what a fiber shows, whatever its attributes, the fiber finds its node. And when it has the same attributes, too, the page is as React sees it after a first render.
-/
theorem same_fiber : ∀ (f : Fiber) {d : Dom} {parent n : Nat} {isQuiet : Bool} {is : List Item} {ms ns : List Node}, f.Sound → AllAt d (some parent) n is →
    bareOf is = ms ++ ns → outlineOf ms = outlineOf f.shows →
    ∃ f' r, (∀ isTop, f.hydrate isTop isQuiet ⟨n, is⟩ = .ok (f', r)) ∧ bareOf r.items = ns ∧ (∀ x, n ≤ x → x < r.first → x ∉ f'.live → d.isLeaf x) ∧
      (ms = f.shows → ∀ known, Knows known n r.first f'.live → f'.Done (d.view known d.textAt) (some parent))
  | .text p _ data old, d, parent, n, isQuiet, is, ms, ns, _, h, e, like => by
    unfold Fiber.shows at like
    obtain rfl := outline_text like
    obtain ⟨cs, i, rest, rfl, c, one, e'⟩ := bare_cons e
    obtain rfl := bare_one_text one
    obtain ⟨front, here⟩ := (allAt_append _ _ _).1 h
    unfold AllAt Item.At at here
    refine ⟨.text p (n + sizeOfAll cs) data old, ⟨n + sizeOfAll cs + 1, rest⟩, fun isTop => ?_, e', fun x ha hb hx => ?_, fun _ known k => ?_⟩
    · unfold Fiber.hydrate; simp only [nextText_comments c, isSameText_self, Bool.or_true, ite_true]
    · simp only [Fiber.live, List.mem_singleton] at hx; simp only at hb
      exact .inl (comments_range front c x ha (by omega))
    · have k := (k (n + sizeOfAll cs) (by omega) (by simp only; omega)).2 (by unfold Fiber.live; exact List.mem_cons_self)
      unfold Fiber.Done; rw [view_known k, here.1]; rfl
  | .element p n₀ tag props old gone children, d, parent, n, isQuiet, is, ms, ns, sound, h, e, like => by
    unfold Fiber.shows at like ⊢; unfold Fiber.Sound at sound
    obtain ⟨-, only, -, sound⟩ := sound
    obtain ⟨as, content, rfl, like'⟩ := outline_element like
    obtain ⟨cs, i, rest, rfl, c, one, e'⟩ := bare_cons e
    obtain ⟨inside, rfl, same⟩ := bare_one_element one
    obtain ⟨front, here⟩ := (allAt_append _ _ _).1 h
    unfold AllAt Item.At at here
    obtain ⟨⟨here, inner⟩, -⟩ := here
    have before := comments_range front c
    have next (isTop : Bool) := nextElement_comments (isTop := isTop) (tag := tag.map small) (as := as) (inside := inside) (rest := rest) (n := n) c
    generalize hm : n + sizeOfAll cs = m at *
    have range := numbers_within inside (m + 1)
    cases ho : props.only with
    | some v =>
      obtain ⟨rfl, hv⟩ := only v ho
      obtain ⟨s, hv⟩ := Option.isSome_iff_exists.1 hv
      have own : props.own = textNode s := by unfold Props.own; rw [ho]; simp [hv]
      rw [own, showsAll, List.append_nil] at like'
      obtain rfl := outline_textNode like'
      refine ⟨.element p m tag props old gone [], ⟨m + (1 + sizeOfAll inside), rest⟩, fun isTop => ?_, e', fun x ha hb hx => ?_, fun equal known k => ?_⟩
      · unfold Fiber.hydrate
        simp only [next, hydrateAll, leftOver, ho, textContent_bare same, hv, Option.getD_some, isSameText_self, Bool.or_true, ite_true]
      · simp only [Fiber.live, liveOf, List.mem_singleton] at hx; simp only at hb
        by_cases lt : x < m
        · exact .inl (before x ha lt)
        · exact leaves_range inner same x (by omega) (by omega)
      · have live : (Fiber.element p m tag props old gone []).live = [m] := by unfold Fiber.live liveOf; rfl
        rw [live] at k
        have km := (k m (by omega) (by simp only; omega)).2 List.mem_cons_self
        have unknown : ∀ x ∈ numbers (m + 1) inside, known x = false := fun x hx => by
          have := range x hx
          rw [← Bool.not_eq_true, k x (by omega) (by simp only; omega)]; simp only [List.mem_singleton]; omega
        simp only [List.cons.injEq, Node.element.injEq, and_true] at equal
        obtain ⟨-, rfl, -⟩ := equal
        unfold Fiber.Done
        refine ⟨⟨_, fun _ => rfl, ?_⟩, by unfold AllDone; trivial⟩
        rw [view_known km, here]
        simp only [Option.map_some, What.view, List.nil_append]
        rw [List.filter_eq_self.2 fun x hx => by simp [unknown x hx], List.filter_eq_nil_iff.2 fun x hx => by simp [unknown x hx], textAt_bare inner same, own]
        unfold hostsOf; rfl
    | none =>
      have own : props.own = [] := by unfold Props.own; rw [ho]; rfl
      rw [own, List.nil_append] at like'
      obtain ⟨children', left, found, comments, leaves, done⟩ := same_all children (isQuiet := props.isQuiet) (ns := []) sound inner (by rw [List.append_nil]; exact same) like'
      have comments := bare_nil comments
      have all : left.items.all (·.isComment) = true := List.all_eq_true.2 fun i hi => by rw [comments i hi]; rfl
      have took := took_all children inner (found false)
      have live : (Fiber.element p m tag props old gone children').live = m :: liveOf children' := by unfold Fiber.live; rfl
      obtain ⟨front', hf, first, -⟩ := took.split
      have size := congrArg sizeOfAll hf
      rw [sizeOfAll_append] at size
      refine ⟨.element p m tag props old gone children', ⟨m + (1 + sizeOfAll inside), rest⟩, fun isTop => ?_, e', ?_⟩
      · unfold Fiber.hydrate; simp only [next, found, leftOver, ho, all, ite_true]
      rw [live]
      refine ⟨fun x ha hb hx => ?_, fun equal known k => ?_⟩
      · simp only [List.mem_cons, not_or] at hx; simp only at hb
        by_cases lt : x < m
        · exact .inl (before x ha lt)
        · by_cases mid : x < left.first
          · exact leaves x (by omega) mid hx.2
          · rw [hf] at inner
            exact .inl (comments_range (first ▸ ((allAt_append _ _ _).1 inner).2) comments x (by omega) (by omega))
      have km := (k m (by omega) (by simp only; omega)).2 List.mem_cons_self
      have inside_ : Knows known (m + 1) (m + 1 + sizeOfAll inside) (liveOf children') := fun x ha hb => by
        have k := k x (by omega) (by simp only; omega)
        have ne : x ≠ m := by omega
        simpa only [List.mem_cons, ne, false_or] using k
      obtain ⟨hosts, others⟩ := known_children inner (found false) comments inside_
      simp only [List.cons.injEq, Node.element.injEq, and_true, own, List.nil_append] at equal
      obtain ⟨-, rfl, equal⟩ := equal
      unfold Fiber.Done
      refine ⟨⟨_, fun _ => rfl, ?_⟩, done equal known fun x ha hb => inside_ x ha (by omega)⟩
      rw [view_known km, here]
      simp only [Option.map_some, What.view, List.nil_append]
      rw [hosts, others, own]
  | .fragment p isNew gone children, d, parent, n, isQuiet, is, ms, ns, sound, h, e, like => by
    unfold Fiber.shows at like ⊢; unfold Fiber.Sound at sound
    obtain ⟨children', r, found, rest, leaves, done⟩ := same_all children (isQuiet := isQuiet) sound.2 h e like
    refine ⟨.fragment p isNew gone children', r, fun isTop => by unfold Fiber.hydrate; simp only [found], rest, by unfold Fiber.live; exact leaves, fun equal known k => ?_⟩
    unfold Fiber.live at k; unfold Fiber.Done; exact done equal known k
theorem same_all : ∀ (fs : List Fiber) {d : Dom} {parent n : Nat} {isQuiet : Bool} {is : List Item} {ms ns : List Node}, AllSound fs → AllAt d (some parent) n is →
    bareOf is = ms ++ ns → outlineOf ms = outlineOf (showsAll fs) →
    ∃ fs' r, (∀ isTop, hydrateAll isTop isQuiet ⟨n, is⟩ fs = .ok (fs', r)) ∧ bareOf r.items = ns ∧ (∀ x, n ≤ x → x < r.first → x ∉ liveOf fs' → d.isLeaf x) ∧
      (ms = showsAll fs → ∀ known, Knows known n r.first (liveOf fs') → AllDone (d.view known d.textAt) (some parent) fs')
  | [], d, parent, n, isQuiet, is, ms, ns, _, _, e, like => by
    obtain rfl : ms = [] := by rw [outlineOf_is] at like; exact List.map_eq_nil_iff.1 like
    exact ⟨[], ⟨n, is⟩, fun _ => by unfold hydrateAll; rfl, e, fun x ha hb => by simp only at hb; omega, fun _ _ _ => by unfold AllDone; trivial⟩
  | f :: fs, d, parent, n, isQuiet, is, ms, ns, sound, h, e, like => by
    unfold showsAll at like ⊢; unfold AllSound at sound
    obtain ⟨ms₁, ms₂, rfl, like₁, like₂, length⟩ := outline_split like
    rw [List.append_assoc] at e
    obtain ⟨f', r₁, found, e₁, leaves, done⟩ := same_fiber f (isQuiet := isQuiet) sound.1 h e like₁
    have took := took_fiber f h (found false)
    obtain ⟨before, rfl, first, -⟩ := took.split
    have rest := first ▸ ((allAt_append _ _ _).1 h).2
    obtain ⟨fs', r₂, found', e₂, leaves', done'⟩ := same_all fs (isQuiet := isQuiet) sound.2 rest e₁ like₂
    have took' := took_all fs rest (found' false)
    obtain ⟨before', -, first', -⟩ := took'.split
    have live : liveOf [f'] = f'.live := by unfold liveOf liveOf; exact List.append_nil _
    have within := live ▸ took.within
    refine ⟨f' :: fs', r₂, fun isTop => by unfold hydrateAll; simp only [found, found'], e₂, fun x ha hb hx => ?_, fun equal known k => ?_⟩
    · unfold liveOf at hx
      simp only [List.mem_append, not_or] at hx
      by_cases lt : x < r₁.first
      · exact leaves x ha lt hx.1
      · exact leaves' x (by omega) hb hx.2
    obtain ⟨equal, equal'⟩ := List.append_inj equal length
    unfold liveOf at k; unfold AllDone
    refine ⟨done equal known fun x ha hb => ?_, done' equal' known fun x ha hb => ?_⟩
    · rw [k x ha (by omega), List.mem_append]
      exact or_iff_left fun hx => by have := took'.within x hx; omega
    · rw [k x (by omega) hb, List.mem_append]
      exact or_iff_right fun hx => by have := within x hx; omega
end

/-! ## The page as React sees it -/

theorem ordered_seen {σ : Nat → Nat} {fs : List Fiber} : Ordered (seenAll σ fs) ↔ Ordered fs := by
  have k := seen_keeps σ
  have names : (fs.map (Fiber.seen σ)).map nameOf = fs.map nameOf := by rw [List.map_map]; exact List.map_congr_left fun f _ => nameOf_keeps k f
  have sorted : (fs.map (Fiber.seen σ)).Pairwise (fun f g => f.at_.index < g.at_.index) ↔ fs.Pairwise fun f g => f.at_.index < g.at_.index := by
    rw [List.pairwise_map]; simp only [k.index]
  rw [seenAll_is]
  exact ⟨fun h => ⟨names ▸ h.names, sorted.1 h.sorted⟩, fun h => ⟨names.symm ▸ h.names, sorted.2 h.sorted⟩⟩

mutual
theorem Fiber.sound_seen (σ : Nat → Nat) : ∀ f : Fiber, (f.seen σ).Sound ↔ f.Sound
  | .text .. => by unfold Fiber.seen Fiber.Sound; rfl
  | .element p n tag props o gone children => by
    have empty : seenAll σ children = [] ↔ children = [] := by rw [seenAll_is]; exact List.map_eq_nil_iff
    unfold Fiber.seen Fiber.Sound
    rw [allSound_seen σ children, ordered_seen, empty]
  | .fragment p b gone children => by unfold Fiber.seen Fiber.Sound; rw [allSound_seen σ children, ordered_seen]
theorem allSound_seen (σ : Nat → Nat) : ∀ fs : List Fiber, AllSound (seenAll σ fs) ↔ AllSound fs
  | [] => by unfold seenAll; rfl
  | f :: fs => by unfold seenAll AllSound; rw [f.sound_seen σ, allSound_seen σ fs]
end

mutual
theorem Fiber.Done.down {d : Dom} : ∀ {f : Fiber} {a : Option Nat}, f.Done d a → f.live.Nodup → ∀ p ∈ f.live, ∀ {above tag as own cs}, d p = some ⟨above, .element tag as own cs⟩ →
    cs.Nodup ∧ ∀ n ∈ cs, ∃ w, d n = some ⟨some p, w⟩
  | .text .., a, h, _, p, hp, _, _, _, _, _, e => by unfold Fiber.Done at h; unfold Fiber.live at hp; rw [List.mem_singleton.1 hp, h] at e; cases e
  | .element .., a, h, nodup, p, hp, _, _, _, _, _, e => by
    unfold Fiber.Done at h; unfold Fiber.live at hp nodup
    obtain ⟨⟨as, -, hn⟩, inner⟩ := h
    have below := (List.nodup_cons.1 nodup).2
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [hn] at e; cases e; exact ⟨below.sublist (hostsOf_live _), inner.host⟩
    · exact AllDone.down inner below p hp e
  | .fragment .., a, h, nodup, p, hp, _, _, _, _, _, e => by unfold Fiber.Done at h; unfold Fiber.live at hp nodup; exact AllDone.down h nodup p hp e
theorem AllDone.down {d : Dom} : ∀ {fs : List Fiber} {a : Option Nat}, AllDone d a fs → (liveOf fs).Nodup → ∀ p ∈ liveOf fs, ∀ {above tag as own cs}, d p = some ⟨above, .element tag as own cs⟩ →
    cs.Nodup ∧ ∀ n ∈ cs, ∃ w, d n = some ⟨some p, w⟩
  | [], _, _, _, p, hp, _, _, _, _, _, _ => by unfold liveOf at hp; cases hp
  | f :: fs, a, h, nodup, p, hp, _, _, _, _, _, e => by
    unfold AllDone at h; unfold liveOf at hp nodup
    obtain ⟨n₁, n₂, -⟩ := List.nodup_append.1 nodup
    exact (List.mem_append.1 hp).elim (fun hp => h.1.down n₁ p hp e) fun hp => AllDone.down h.2 n₂ p hp e
end

mutual
/-- A node of a fiber is at the top of it, or in another one of its nodes. -/
theorem Fiber.Done.up {d : Dom} : ∀ {f : Fiber} {a : Option Nat}, f.Done d a → ∀ n ∈ f.live, (n ∈ f.hosts ∧ ∃ w, d n = some ⟨a, w⟩) ∨
    ∃ p w above tag as own cs, d n = some ⟨some p, w⟩ ∧ d p = some ⟨above, .element tag as own cs⟩ ∧ n ∈ cs
  | .text .., a, h, n, hn => by unfold Fiber.Done at h; unfold Fiber.live at hn; unfold Fiber.hosts; rw [List.mem_singleton.1 hn]; exact .inl ⟨List.mem_cons_self, _, h⟩
  | .element _ m .., a, h, n, hn => by
    unfold Fiber.Done at h; unfold Fiber.live at hn; unfold Fiber.hosts
    obtain ⟨⟨as, -, hm⟩, inner⟩ := h
    rcases List.mem_cons.1 hn with rfl | hn
    · exact .inl ⟨List.mem_cons_self, _, hm⟩
    · rcases AllDone.up inner n hn with ⟨host, w, e⟩ | inner
      · exact .inr ⟨m, w, _, _, _, _, _, e, hm, host⟩
      · exact .inr inner
  | .fragment .., a, h, n, hn => by unfold Fiber.Done at h; unfold Fiber.live at hn; unfold Fiber.hosts; exact AllDone.up h n hn
theorem AllDone.up {d : Dom} : ∀ {fs : List Fiber} {a : Option Nat}, AllDone d a fs → ∀ n ∈ liveOf fs, (n ∈ hostsOf fs ∧ ∃ w, d n = some ⟨a, w⟩) ∨
    ∃ p w above tag as own cs, d n = some ⟨some p, w⟩ ∧ d p = some ⟨above, .element tag as own cs⟩ ∧ n ∈ cs
  | [], _, _, n, hn => by unfold liveOf at hn; cases hn
  | f :: fs, a, h, n, hn => by
    unfold AllDone at h; unfold liveOf at hn; unfold hostsOf
    rcases List.mem_append.1 hn with hn | hn
    · exact (h.1.up n hn).imp_left fun ⟨m, w⟩ => ⟨List.mem_append_left _ m, w⟩
    · exact (AllDone.up h.2 n hn).imp_left fun ⟨m, w⟩ => ⟨List.mem_append_right _ m, w⟩
end

/-- A page with nothing but the container and the nodes of some fibers hangs together. -/
theorem good_of {d : Dom} {tag : Units} {as : List Attribute} {own : List Node} {fs : List Fiber} (container : d 0 = some ⟨none, .element tag as own (hostsOf fs)⟩) (done : AllDone d (some 0) fs)
    (nodup : (liveOf fs).Nodup) (others : ∀ n, n ≠ 0 → n ∉ liveOf fs → d n = none) : d.Good := by
  have here {n : Nat} {c : Cell} (h : d n = some c) : n = 0 ∨ n ∈ liveOf fs := by
    by_cases e : n = 0
    · exact .inl e
    · by_cases m : n ∈ liveOf fs
      · exact .inr m
      · rw [others n e m] at h; cases h
  constructor
  · intro p above tag' as' own' cs h
    rcases here h with rfl | m
    · rw [container] at h; cases h; exact ⟨nodup.sublist (hostsOf_live fs), done.host⟩
    · exact done.down nodup p m h
  · intro n p w h
    rcases here h with rfl | m
    · rw [container] at h; cases h
    · rcases done.up n m with ⟨host, w', e⟩ | ⟨p', w', above, tag', as', own', cs, e, hp, mem⟩
      · rw [h] at e; cases e; exact ⟨_, _, _, _, _, container, host⟩
      · rw [h] at e; cases e; exact ⟨_, _, _, _, _, hp, mem⟩

/-- On a page that hangs together for React, a node that it knows is in one that it knows. -/
theorem closed_of {known : Nat → Bool} {shown : Nat → List Node} {d : Dom} (g : (d.view known shown).Good) : Closed known d := by
  intro n p w k h
  have : d.view known shown n = some ⟨some p, w.view known shown⟩ := by rw [view_known k, h]; rfl
  obtain ⟨_, _, _, _, _, hp, -⟩ := g.up this
  cases kp : known p with
  | true => rfl
  | false => rw [view_unknown kp] at hp; cases hp

/-! ## Renders of a page with nodes that React doesn't know -/

/-- What is so between two renders of a page that was there before React. For React it's a page like any other (`Root.On`). `known` is so for all nodes that React has or will have, and the others are
what they were on the first page. -/
structure Root.Onto (known : Nat → Bool) (shown : Nat → List Node) (first : Dom) (root : Root) (d : Dom) : Prop where
  on_ : root.On (d.view known shown)
  closed : Closed known d
  others : ∀ n, known n = false → (d n).map Cell.what = (first n).map Cell.what
  outside : ∀ n, known n = false → n ≠ 0 ∧ n ∉ liveOf root.fibers ∧ n < root.next

variable {known : Nat → Bool} {shown : Nat → List Node} {first : Dom}

/-- One render. -/
theorem Root.Onto.render {root : Root} {d : Dom} (h : root.Onto known shown first d) {t : Tree} (proper : t.Proper) :
    ∃ d', Runs (root.render t).2 d d' ∧ (root.render t).1.Onto known shown first d' ∧ (∃ tag as, d'.view known shown 0 = some ⟨none, .element tag as [] (hostsOf (root.render t).1.fibers)⟩) ∧
      showsAll (root.render t).1.fibers = nodes t := by
  obtain ⟨e, runs, on_, tag, as, ns, h0, -⟩ := render_right h.on_ proper
  have speaks : ∀ op ∈ (root.render t).2, ∀ n ∈ op.nodes, known n = true := fun op hop n hn => by
    cases k : known n with
    | true => rfl
    | false => obtain ⟨a, b, c⟩ := h.outside n k; exact absurd hn ((render_known root t a b c).1 op hop)
  obtain ⟨d', runs', rfl, leaves⟩ := runs.of_view speaks h.closed
  refine ⟨d', runs', ⟨on_, leaves.closed, fun n k => (leaves.others n k).trans (h.others n k), fun n k => ?_⟩, ⟨tag, as, ?_⟩, children_shows t true root.fibers { ops := [], next := root.next }⟩
  · obtain ⟨a, b, c⟩ := h.outside n k
    exact ⟨a, (render_known root t a b c).2, Nat.lt_of_lt_of_le c (render_next root t)⟩
  · obtain ⟨_, _, _, e, -⟩ := on_.container
    rw [h0] at e ⊢; cases e; rfl

/-- Any renders, one after the other. -/
theorem Root.Onto.renders {root : Root} {d : Dom} (h : root.Onto known shown first d) (ts : List Tree) (t : Tree) (proper : ∀ u ∈ ts ++ [t], u.Proper) :
    ∃ root' d', RendersTo (ts ++ [t]) root d root' d' ∧ root'.Onto known shown first d' ∧ (∃ tag as, d'.view known shown 0 = some ⟨none, .element tag as [] (hostsOf root'.fibers)⟩) ∧
      showsAll root'.fibers = nodes t := by
  induction ts generalizing root d with
  | nil => obtain ⟨d', runs, rest⟩ := h.render (proper t (by simp)); exact ⟨_, d', ⟨d', runs, rfl, rfl⟩, rest⟩
  | cons u ts ih =>
    obtain ⟨d₁, runs, on_, -⟩ := h.render (proper u (by simp))
    obtain ⟨root', d', rest, has⟩ := ih on_ fun v hv => proper v (List.mem_cons_of_mem _ hv)
    exact ⟨root', d', ⟨d₁, runs, rest⟩, has⟩

/-! ## What is on the page then -/

/-- In the container are the nodes of React's fibers and no others, and they are those of the tree. Only the attributes of an element can be in another order (`Has`). -/
def Root.Shows (root : Root) (d : Dom) (t : Tree) : Prop := (∃ tag as, d 0 = some ⟨none, .element tag as [] (hostsOf root.fibers)⟩) ∧ HasAll d (hostsOf root.fibers) (nodes t)

/-- The page without the comments, wherever they are. -/
def Dom.bare (d : Dom) : Dom := fun n => match d n with
  | some ⟨_, .comment⟩ => none
  | some ⟨parent, .element tag attributes own children⟩ => some ⟨parent, .element tag attributes own (children.filter (!d.isComment ·))⟩
  | c => c

/-- What a node that React knows is, where React sees what it is. -/
theorem view_is {d : Dom} {n : Nat} {parent : Option Nat} {w : What} (h : d.view known shown n = some ⟨parent, w⟩) : known n = true ∧ ∃ w', d n = some ⟨parent, w'⟩ ∧ w'.view known shown = w := by
  cases k : known n with
  | false => rw [view_unknown k] at h; cases h
  | true =>
    rw [view_known k] at h
    cases hn : d n with
    | none => rw [hn] at h; cases h
    | some c => obtain ⟨p, w'⟩ := c; rw [hn] at h; cases h; exact ⟨rfl, w', rfl, rfl⟩

theorem view_text {d : Dom} {n : Nat} {parent : Option Nat} {s : Units} (h : d.view known shown n = some ⟨parent, .text s⟩) : d n = some ⟨parent, .text s⟩ := by
  obtain ⟨-, w, hn, e⟩ := view_is h; cases w <;> cases e; exact hn

theorem view_element {d : Dom} {n : Nat} {parent : Option Nat} {tag : Units} {as : List Attribute} {own : List Node} {cs : List Nat}
    (h : d.view known shown n = some ⟨parent, .element tag as own cs⟩) :
    ∃ own' cs', d n = some ⟨parent, .element tag as own' cs'⟩ ∧ own' ++ (cs'.filter (!known ·)).flatMap shown = own ∧ cs'.filter known = cs := by
  obtain ⟨-, w, hn, e⟩ := view_is h; cases w <;> cases e; exact ⟨_, _, hn, rfl, rfl⟩

/-- The nodes of a page that React doesn't know are comments and texts. -/
structure Spare (known : Nat → Bool) (d : Dom) (shown : Nat → List Node) : Prop where
  is : ∀ n, known n = false → d.isComment n = true ∧ shown n = [] ∨ ∃ parent s, d n = some ⟨parent, .text s⟩ ∧ shown n = [.text s]

theorem view_comment {d : Dom} {n : Nat} {parent : Option Nat} {w : What} (h : d.view known shown n = some ⟨parent, w⟩) (plain : w ≠ .comment) : d.isComment n = false := by
  obtain ⟨-, w', hn, e⟩ := view_is h
  unfold Dom.isComment; rw [hn]
  cases w' with
  | comment => exact absurd e.symm plain
  | text | element => rfl

mutual
theorem Fiber.Done.plain {d : Dom} : ∀ {f : Fiber} {a : Option Nat}, f.Done d a → ∀ x ∈ f.hosts, ∃ w, d x = some ⟨a, w⟩ ∧ w ≠ .comment
  | .text .., _, h, x, hx => by unfold Fiber.Done at h; unfold Fiber.hosts at hx; rw [List.mem_singleton.1 hx]; exact ⟨_, h, nofun⟩
  | .element .., _, h, x, hx => by unfold Fiber.Done at h; unfold Fiber.hosts at hx; rw [List.mem_singleton.1 hx]; obtain ⟨⟨_, -, h⟩, -⟩ := h; exact ⟨_, h, nofun⟩
  | .fragment .., _, h, x, hx => by unfold Fiber.Done at h; unfold Fiber.hosts at hx; exact AllDone.plain h x hx
theorem AllDone.plain {d : Dom} : ∀ {fs : List Fiber} {a : Option Nat}, AllDone d a fs → ∀ x ∈ hostsOf fs, ∃ w, d x = some ⟨a, w⟩ ∧ w ≠ .comment
  | [], _, _, x, hx => by unfold hostsOf at hx; cases hx
  | f :: fs, _, h, x, hx => by unfold AllDone at h; unfold hostsOf at hx; exact (List.mem_append.1 hx).elim (h.1.plain x) (AllDone.plain h.2 x)
end

/-- An element without a text of its own has, but for comments, the children that React knows. -/
theorem bare_element' {d : Dom} (spare : Spare known d shown) {n : Nat} {parent : Option Nat} {tag : Units} {as : List Attribute} {cs : List Nat}
    (h : d.view known shown n = some ⟨parent, .element tag as [] cs⟩) (plain : ∀ x ∈ cs, d.isComment x = false) : d.bare n = some ⟨parent, .element tag as [] cs⟩ := by
  obtain ⟨own, cs', hn, e, rfl⟩ := view_element h
  obtain ⟨rfl, e⟩ := List.append_eq_nil_iff.1 e
  unfold Dom.bare; rw [hn]
  have : cs'.filter (!d.isComment ·) = cs'.filter known := List.filter_congr fun x hx => by
    cases k : known x with
    | true => rw [plain x (List.mem_filter.2 ⟨hx, k⟩)]; rfl
    | false =>
      rcases spare.is x k with ⟨c, -⟩ | ⟨_, s, -, e'⟩
      · rw [c]; rfl
      · have := List.flatMap_eq_nil_iff.1 e x (List.mem_filter.2 ⟨hx, by simp [k]⟩)
        rw [e'] at this; cases this
  simp only [this]

/-- Where React knows none of the nodes in an element, they are comments and texts, and count as these texts. -/
theorem spare_has {d : Dom} (spare : Spare known d shown) : ∀ {cs : List Nat}, (∀ x ∈ cs, known x = false) → HasAll d.bare (cs.filter (!d.isComment ·)) (cs.flatMap shown)
  | [], _ => .nil
  | c :: cs, h => by
    have rest := spare_has spare fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases spare.is c (h c List.mem_cons_self) with ⟨a, b⟩ | ⟨p, s, a, b⟩
    · rw [List.filter_cons_of_neg (by simp [a]), List.flatMap_cons, b]; exact rest
    · rw [List.filter_cons_of_pos (by simp [Dom.isComment, a]), List.flatMap_cons, b]
      exact .cons (.text (above := p) (by simp [Dom.bare, a])) rest

mutual
/-- What is done for React is so on the page, but for comments. -/
theorem Fiber.Done.bare {d : Dom} (spare : Spare known d shown) : ∀ {f : Fiber} {a : Option Nat}, f.Done (d.view known shown) a → f.Sound → HasAll d.bare f.hosts f.shows
  | .text .., a, h, _ => by
    unfold Fiber.Done at h; unfold Fiber.hosts Fiber.shows
    exact .cons (.text (above := a) (by simp [Dom.bare, view_text h])) .nil
  | .element _ n tag props _ _ children, a, h, sound => by
    unfold Fiber.Done at h; unfold Fiber.Sound at sound; unfold Fiber.hosts Fiber.shows
    obtain ⟨⟨as, same, hn⟩, inner⟩ := h
    refine .cons ?_ .nil
    cases only : props.only with
    | none =>
      have own : props.own = [] := by unfold Props.own; rw [only]; rfl
      rw [own] at hn ⊢
      have plain : ∀ x ∈ hostsOf children, d.isComment x = false := fun x hx => by obtain ⟨w, e, ne⟩ := inner.plain x hx; exact view_comment e ne
      exact .element (own := []) (bare_element' spare hn plain) (perm_of_at same) (AllDone.bare spare inner sound.2.2.2)
    | some v =>
      obtain ⟨rfl, -⟩ := sound.2.1 v only
      obtain ⟨own, cs, hn, e, none_⟩ := view_element hn
      have unknown : ∀ x ∈ cs, known x = false := fun x hx => by simpa using List.filter_eq_nil_iff.1 (none_.trans (by unfold hostsOf; rfl)) x hx
      rw [List.filter_eq_self.2 fun x hx => by simp [unknown x hx]] at e
      rw [← e, show showsAll [] = [] from rfl, List.append_nil]
      exact .element (by unfold Dom.bare; rw [hn]) (perm_of_at same) (spare_has spare unknown)
  | .fragment .., a, h, sound => by unfold Fiber.Done at h; unfold Fiber.Sound at sound; unfold Fiber.hosts Fiber.shows; exact AllDone.bare spare h sound.2
theorem AllDone.bare {d : Dom} (spare : Spare known d shown) : ∀ {fs : List Fiber} {a : Option Nat}, AllDone (d.view known shown) a fs → AllSound fs → HasAll d.bare (hostsOf fs) (showsAll fs)
  | [], _, _, _ => by unfold hostsOf showsAll; exact .nil
  | f :: fs, a, h, sound => by unfold AllDone at h; unfold AllSound at sound; unfold hostsOf showsAll; exact (h.1.bare spare sound.1).append (AllDone.bare spare h.2 sound.2)
end

/-! ## The theorems -/

/-- The nodes that React knows: the container, those of its fibers, and all that aren't made yet. -/
def Root.knows (root : Root) (n : Nat) : Bool := n == 0 || (liveOf root.fibers).contains n || decide (root.next ≤ n)

theorem not_knows {root : Root} {n : Nat} (h : root.knows n = false) : n ≠ 0 ∧ n ∉ liveOf root.fibers ∧ n < root.next := by
  simp only [Root.knows, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_le] at h
  exact ⟨h.1.1, by simpa using h.1.2, h.2⟩

/-- spec 031 FR9: **hydration of the same tree finds no difference and asks for nothing.** The fibers at the top have all nodes of the container but the comments, and `hydrated_taken` says of each
fiber that its node was there. The attributes can be any others, since React doesn't look at them. -/
theorem hydrate_same {items : List Item} {t : Tree} (proper : t.Proper) (number : t ≠ .number .nan) (same : outlineOf (bareOf items) = outlineOf (nodes t)) :
    ∃ root, hydrateRoot items t = (root, [], none) ∧ hostsOf root.fibers = (numbers 1 items).filter (!(load items).isComment ·) := by
  obtain ⟨-, -, -, sound, -⟩ := first_fibers proper
  have shows : showsAll (children false [] t { ops := [], next := 1 }).1 = nodes t := children_shows t false [] _
  obtain ⟨fs', r, found, e, -⟩ := same_all _ (isQuiet := false) (ms := bareOf items) (ns := []) sound (load_at items).2 (List.append_nil _).symm (by rw [shows]; exact same)
  have took := took_all _ (load_at items).2 (found false)
  refine ⟨{ fibers := fs', next := 1 + sizeOfAll items }, by unfold hydrateRoot takeOver; simp only [found]; rfl, ?_⟩
  obtain ⟨before, is, start, -, all⟩ := took.split
  have behind : ∀ d, AllAt d (some 0) 1 items → AllAt d (some 0) r.first r.items := fun d h => by rw [is] at h; exact start ▸ ((allAt_append _ _ _).1 h).2
  have rest := filter_comments (behind _ (load_at items).2) (bare_nil e)
  have whole : ∀ q : Nat → Bool, (numbers 1 items).filter q = (numbers 1 before).filter q ++ (numbers r.first r.items).filter q := fun q => by rw [start, ← List.filter_append, ← numbers_append, ← is]
  rw [whole, all rfl, rest, List.append_nil]

/-- When the page has the attributes of the tree, too, it's for React like one of its own. -/
theorem same_onto {items : List Item} {t : Tree} (proper : t.Proper) (same : bareOf items = nodes t) {root : Root} {ops : List Op} (h : hydrateRoot items t = (root, ops, none)) :
    root.Onto root.knows (load items).textAt (load items) (load items) ∧ Spare root.knows (load items) (load items).textAt := by
  obtain ⟨-, -, -, sound, order⟩ := first_fibers proper
  have shows : showsAll (children false [] t { ops := [], next := 1 }).1 = nodes t := children_shows t false [] _
  obtain ⟨-, next, r', e⟩ := takeOver_ok h
  generalize (children false [] t { ops := [], next := 1 }).1 = fs at *
  obtain ⟨at0, at_⟩ := load_at items
  obtain ⟨fs', r, found, rest, leaves, done⟩ := same_all fs (isQuiet := false) (ms := bareOf items) (ns := []) sound at_ (List.append_nil _).symm (by rw [shows, same])
  have equal : root.fibers = fs' := by have := (found true).symm.trans e; cases this; rfl
  have done := done (by rw [shows, same])
  have comments := bare_nil rest
  have took := took_all fs at_ (found false)
  obtain ⟨before, is, start, -⟩ := took.split
  have size := congrArg sizeOfAll is
  rw [sizeOfAll_append] at size
  have le : r.first ≤ 1 + sizeOfAll items := by omega
  have behind : ∀ d, AllAt d (some 0) 1 items → AllAt d (some 0) r.first r.items := fun d h => by rw [is] at h; exact start ▸ ((allAt_append _ _ _).1 h).2
  have k : Knows root.knows 1 (1 + sizeOfAll items) (liveOf fs') := fun x ha hb => by
    simp only [Root.knows, next, equal, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem]
    exact ⟨fun h => h.elim (fun h => h.elim (fun h => by omega) id) fun h => by omega, fun h => .inl (.inr h)⟩
  obtain ⟨hosts, others⟩ := known_children at_ (found false) comments k
  have done := done root.knows fun x ha hb => k x ha (Nat.lt_of_lt_of_le hb le)
  have container : (load items).view root.knows (load items).textAt 0 = some ⟨none, .element "div" [] [] (hostsOf fs')⟩ := by
    rw [view_known rfl, at0]; simp only [Option.map_some, What.view, List.nil_append, hosts, others]
  have below : ∀ n ∈ liveOf fs', n < 1 + sizeOfAll items := fun n hn => by have := took.within n hn; omega
  have zero : 0 ∉ liveOf fs' := fun h => by have := took.within 0 h; omega
  have beyond {n : Nat} (h : 1 + sizeOfAll items ≤ n) : load items n = none := load_beyond h
  have good := good_of container done took.nodup fun n a b => by
    cases kn : root.knows n with
    | false => exact view_unknown kn
    | true =>
      rw [view_known kn]
      simp only [Root.knows, next, equal, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem, a, b, false_or] at kn
      rw [beyond kn]; rfl
  have on_ : root.On ((load items).view root.knows (load items).textAt) := by
    obtain ⟨fibers, first⟩ := root
    simp only at next equal
    subst next equal
    refine ⟨good, fun n hn => ?_, by show 0 < 1 + _; omega, ⟨done, ?_, took.nodup, below⟩, ?_, ⟨_, _, _, container, fun _ => rfl, zero⟩⟩
    · cases kn : Root.knows _ n with
      | false => exact view_unknown kn
      | true => rw [view_known kn, beyond hn]; rfl
    · exact (allSound_seen (fun _ => 0) _).1 (took.shape ▸ (allSound_seen (fun _ => 0) fs).2 sound)
    · exact ordered_seen.1 (took.shape ▸ (ordered_seen (σ := fun _ => 0)).2 order)
  refine ⟨⟨on_, closed_of good, fun _ _ => rfl, fun n kn => not_knows kn⟩, ⟨fun n kn => ?_⟩⟩
  obtain ⟨a, b, c⟩ := not_knows kn
  have leaf : (load items).isLeaf n := by
    by_cases lt : n < r.first
    · exact leaves n (by omega) lt (equal ▸ b)
    · exact .inl (comments_range (behind _ at_) comments n (by omega) (by rw [next] at c; omega))
  rcases leaf with h | ⟨p, s, h⟩
  · refine .inl ⟨h, ?_⟩
    have := textAt_comments (ns := [n]) fun x hx => by rw [List.mem_singleton.1 hx]; exact h
    simpa using this
  · exact .inr ⟨p, s, h, by simp [Dom.textAt, h]⟩

theorem Spare.later {root : Root} {d : Dom} (spare : Spare known first shown) (h : root.Onto known shown first d) : Spare known d shown := by
  refine ⟨fun n k => ?_⟩
  have same := h.others n k
  rcases spare.is n k with ⟨a, b⟩ | ⟨p, s, a, b⟩
  · refine .inl ⟨?_, b⟩
    unfold Dom.isComment at a ⊢
    split at a
    · next e => rw [e] at same; cases hd : d n with
      | none => rw [hd] at same; cases same
      | some c => obtain ⟨q, w⟩ := c; rw [hd] at same; cases same; rfl
    · cases a
  · rw [a] at same
    cases hd : d n with
    | none => rw [hd] at same; cases same
    | some c => obtain ⟨q, w⟩ := c; rw [hd] at same; cases same; exact .inr ⟨q, s, rfl, b⟩

/-- spec 031 FR9: **take over a page that has what the tree says, and render any trees after that, one after the other: the page has the nodes of the last one**, as after `createRoot` (`theorem
renders_right`), and the DOM throws no error. Comments of the server can still be there, also one that stood between two texts when these have gone. -/
theorem hydrated_renders {items : List Item} {t : Tree} (proper : t.Proper) (same : bareOf items = nodes t) {root : Root} {ops : List Op} (h : hydrateRoot items t = (root, ops, none))
    (ts : List Tree) (u : Tree) (all : ∀ v ∈ ts ++ [u], v.Proper) : ∃ root' d, RendersTo (ts ++ [u]) root (load items) root' d ∧ root'.Shows d.bare u := by
  obtain ⟨onto, spare⟩ := same_onto proper same h
  obtain ⟨root', d, renders, onto', ⟨tag, as, h0⟩, shows⟩ := onto.renders ts u all
  have spare := spare.later onto'
  have done := onto'.on_.olds.done
  refine ⟨root', d, renders, ⟨tag, as, bare_element' spare h0 fun x hx => ?_⟩, shows ▸ done.bare spare onto'.on_.olds.sound⟩
  obtain ⟨w, e, ne⟩ := done.plain x hx; exact view_comment e ne

/-! ## After a difference -/

/-- Something that isn't on any page of React, in the place of each node that it doesn't know. So where React sees none of these, there is no such node. -/
def strange (_ : Nat) : List Node := [.element "?" [] []]

theorem view_exact {d : Dom} {n : Nat} {parent : Option Nat} {tag : Units} {as : List Attribute} {own : List Node} {cs : List Nat} (h : d.view known strange n = some ⟨parent, .element tag as own cs⟩)
    (texts : ∀ m ∈ own, ∃ s, m = .text s) : d n = some ⟨parent, .element tag as own cs⟩ := by
  obtain ⟨own', cs', hn, e, rfl⟩ := view_element h
  have none_ : cs'.filter (!known ·) = [] := by
    cases hc : cs'.filter (!known ·) with
    | nil => rfl
    | cons c rest =>
      obtain ⟨s, e'⟩ := texts (.element "?" [] []) (by rw [← e, hc]; simp [strange])
      cases e'
  rw [none_, List.flatMap_nil, List.append_nil] at e
  have all : cs'.filter known = cs' := List.filter_eq_self.2 fun x hx => by
    have := List.filter_eq_nil_iff.1 none_ x hx; simpa using this
  rw [all, ← e]; exact hn

theorem own_texts (props : Props) : ∀ m ∈ props.own, ∃ s, m = .text s := by
  intro m hm
  unfold Props.own at hm
  split at hm
  · unfold textNode at hm; split at hm
    · cases hm
    · exact ⟨_, List.mem_singleton.1 hm⟩
  · cases hm

mutual
theorem Fiber.Done.exact {d : Dom} : ∀ {f : Fiber} {a : Option Nat}, f.Done (d.view known strange) a → ∀ x ∈ f.live, d x = d.view known strange x
  | .text .., _, h, x, hx => by unfold Fiber.Done at h; unfold Fiber.live at hx; rw [List.mem_singleton.1 hx, h]; exact view_text h
  | .element .., _, h, x, hx => by
    unfold Fiber.Done at h; unfold Fiber.live at hx
    obtain ⟨⟨as, -, hn⟩, inner⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hn]; exact view_exact hn (own_texts _)
    · exact AllDone.exact inner x hx
  | .fragment .., _, h, x, hx => by unfold Fiber.Done at h; unfold Fiber.live at hx; exact AllDone.exact h x hx
theorem AllDone.exact {d : Dom} : ∀ {fs : List Fiber} {a : Option Nat}, AllDone (d.view known strange) a fs → ∀ x ∈ liveOf fs, d x = d.view known strange x
  | [], _, _, x, hx => by unfold liveOf at hx; cases hx
  | f :: fs, _, h, x, hx => by unfold AllDone at h; unfold liveOf at hx; exact (List.mem_append.1 hx).elim (h.1.exact x) (AllDone.exact h.2 x)
end

/-- What the container has when React has thrown away what it doesn't know. -/
theorem Root.Onto.exact {root : Root} {d : Dom} (h : root.Onto known strange first d) {t : Tree} (container : ∃ tag as, d.view known strange 0 = some ⟨none, .element tag as [] (hostsOf root.fibers)⟩)
    (shows : showsAll root.fibers = nodes t) : root.Shows d t := by
  obtain ⟨tag, as, h0⟩ := container
  have done := h.on_.olds.done
  exact ⟨⟨tag, as, view_exact h0 fun _ h => (nomatch h)⟩, shows ▸ (done.live done.exact).has⟩

/-- spec 031 FR9: **after a difference React does what it does on a new page.** It renders the tree with a root that has no fibers, whatever the server has sent, and the nodes that it makes get the
next numbers. So nothing of the server is left, and no comment either: the container has the nodes of the tree, and all of them are new ones. The DOM throws no error. And so it goes on: after any
later renders it has exactly the nodes of the last tree. -/
theorem difference_right {items : List Item} {t : Tree} (proper : t.Proper) {root : Root} {ops : List Op} {e : Difference} (h : hydrateRoot items t = (root, ops, some e)) :
    ({ next := 1 + sizeOfAll items } : Root).render t = (root, ops) ∧ ∃ d, Runs ops (load items) d ∧ root.Shows d t ∧ (∀ n ∈ liveOf root.fibers, load items n = none) ∧
      ∀ ts u, (∀ v ∈ ts ++ [u], v.Proper) → ∃ root' d', RendersTo (ts ++ [u]) root d root' d' ∧ root'.Shows d' u := by
  let root₀ : Root := { next := 1 + sizeOfAll items }
  have h : root = (root₀.render t).1 ∧ ops = (root₀.render t).2 := by
    unfold hydrateRoot at h
    split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := h
  have beyond {n : Nat} (h : 1 + sizeOfAll items ≤ n) : load items n = none := load_beyond h
  have knows (n : Nat) : root₀.knows n = true ↔ n = 0 ∨ 1 + sizeOfAll items ≤ n := by simp [Root.knows, root₀, liveOf]
  have unknown : (numbers 1 items).filter root₀.knows = [] := List.filter_eq_nil_iff.2 fun x hx => by
    have := numbers_within items 1 x hx
    rw [knows]; omega
  have container : (load items).view root₀.knows strange 0 = some ⟨none, .element "div" [] ((numbers 1 items).filter (!root₀.knows ·) |>.flatMap strange) (hostsOf [])⟩ := by
    rw [view_known ((knows 0).2 (.inl rfl)), (load_at items).1]
    simp only [Option.map_some, What.view, List.nil_append, unknown]; rfl
  have others (n : Nat) (a : n ≠ 0) : (load items).view root₀.knows strange n = none := by
    cases k : root₀.knows n with
    | false => exact view_unknown k
    | true => rw [view_known k, beyond (((knows n).1 k).resolve_left a)]; rfl
  have good : ((load items).view root₀.knows strange).Good := good_of container (by unfold AllDone; trivial) (by unfold liveOf; exact .nil) fun n a _ => others n a
  have onto : root₀.Onto root₀.knows strange (load items) (load items) := by
    refine ⟨⟨good, fun n hn => others n (by have : 1 + sizeOfAll items ≤ n := hn; omega), by show 0 < 1 + _; omega,
      ⟨by unfold AllDone; trivial, by unfold AllSound; trivial, by unfold liveOf; exact .nil, by unfold liveOf; exact fun _ h => nomatch h⟩, ⟨.nil, .nil⟩,
      ⟨_, _, _, container, fun h => absurd rfl h, by unfold liveOf; exact fun h => nomatch h⟩⟩, closed_of good, fun _ _ => rfl, fun n k => not_knows k⟩
  obtain ⟨d, runs, onto, h0, shows⟩ := onto.render proper
  refine ⟨rfl, d, runs, onto.exact h0 shows, fun n hn => ?_, fun ts u all => ?_⟩
  · cases k : root₀.knows n with
    | false => exact absurd hn (onto.outside n k).2.1
    | true =>
      refine beyond (((knows n).1 k).resolve_left ?_)
      rintro rfl; exact onto.on_.container.choose_spec.choose_spec.choose_spec.2.2 hn
  · obtain ⟨root', d', renders, onto', h0, shows⟩ := onto.renders ts u all
    exact ⟨root', d', renders, onto'.exact h0 shows⟩

/-! ## From the server to the last render -/

/-- spec 031 FR9: **a server renders a tree, a browser reads what it has written, and `hydrateRoot` gets the same tree: React reports no difference, asks for nothing, and takes the nodes that are
there.** So every later render asks for the same as after `createRoot` (`hydrated_asks`). And where all attributes of the tree are the same on a server and in a browser, **the page has the nodes of
the last tree after any later renders.** Only the comments that the server has written between two texts can still be there. -/
theorem server_right {t : Tree} (described : t.isDescribed = true) (proper : t.Proper) (fits : t.fits ["div"] = true) (number : t ≠ .number .nan) :
    ∃ items root, parse (html t) = some items ∧ hydrateRoot items t = (root, [], none) ∧ hostsOf root.fibers = (numbers 1 items).filter (!(load items).isComment ·) ∧
      (t.hasSameAttributes = true → ∀ ts u, (∀ v ∈ ts ++ [u], v.Proper) → ∃ root' d, RendersTo (ts ++ [u]) root (load items) root' d ∧ root'.Shows d.bare u) := by
  obtain ⟨ns, e, outline, same⟩ := parse_outline described fits
  have bare := bareOf_withComments ns false
  obtain ⟨root, h, all⟩ := hydrate_same proper number (by rw [bare]; exact outline)
  exact ⟨_, root, e, h, all, fun attributes ts u all => hydrated_renders proper (bare.trans (same proper attributes)) h ts u all⟩

end ReactDom.Page
