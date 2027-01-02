import ReactDom.HydrateRight

/-!
# When React reports a difference

`Tree.Accepts` says which nodes React takes for those of a tree. It's about trees and nodes alone, without fibers and without numbers. `theorem hydrate_none`: `hydrateRoot` reports no difference
exactly where that is so for the nodes of the page, or for those at its beginning. And `theorem server_none` says the same of two trees, the one of the server and the one that `hydrateRoot` gets.

“Exactly” is about the trees that are described and the pages that `parse` gives. On others React takes more: it passes over a hidden `<input>` wherever it stands, so for `<div><b/></div>` the page
`<div><input type="hidden"><b></b></div>` is no difference. And it doesn't look at what is left over in a `<button>` or a `<form>`, so `<button><b></b></button>` is none for an empty button. `parse`
reads none of these three.
-/

namespace ReactDom.Page

mutual
/-- `textContent` of a node -/
def Node.textContent : Node → Units
  | .text s => s
  | .element _ _ children => textsOf children
def textsOf : List Node → Units
  | [] => []
  | n :: ns => n.textContent ++ textsOf ns
end

/-- What React passes over when it looks for a node: at the top of the page, elements that are for something else. -/
def PassesOver (isTop : Bool) (isFor : Units → Bool) (ns : List Node) : Prop := ∀ n ∈ ns, isTop = true ∧ ∃ tag attributes inside, n = .element tag attributes inside ∧ isFor tag = false

/-- React takes the next text. It has to be the same one, if not for `suppressHydrationWarning`. -/
def AcceptsText (isTop isQuiet : Bool) (ns : List Node) (s : Units) : Prop :=
  ∃ over server, ns = over ++ [.text server] ∧ PassesOver isTop (fun _ => false) over ∧ (isQuiet = true ∨ isSameText server s = true)

mutual
/-- Whether React takes these nodes for those of a tree, with what it passes over. It never looks at attributes. Where the content of an element is one text, only the text of all that is inside has to
be the same. `isQuiet` is so right in an element with `suppressHydrationWarning`. -/
def _root_.ReactDom.Tree.Accepts (isTop isQuiet : Bool) (ns : List Node) : Tree → Prop
  | .nothing | .bool _ => ns = []
  | .text s => if s.isEmpty then ns = [] else AcceptsText isTop isQuiet ns s
  | .number x => AcceptsText isTop isQuiet ns (numberText x)
  | .fragment _ content => content.Accepts isTop isQuiet ns
  | .list items => AllAccept isTop isQuiet ns items
  | .element tag _ attributes content =>
    let props : Props := { attributes, only := onlyOf content }
    ∃ over as inside, ns = over ++ [.element (tag.map small) as inside] ∧ PassesOver isTop (· == tag.map small) over ∧ match props.only with
      | some v => props.isQuiet = true ∨ isSameText (textsOf inside) (v.text?.getD []) = true
      | none => content.Accepts false props.isQuiet inside
def AllAccept (isTop isQuiet : Bool) (ns : List Node) : List Tree → Prop
  | [] => ns = []
  | t :: ts => ∃ ns₁ ns₂, ns = ns₁ ++ ns₂ ∧ t.Accepts isTop isQuiet ns₁ ∧ AllAccept isTop isQuiet ns₂ ts
end

/-! ## The same for fibers -/

mutual
def Fiber.Accepts (isTop isQuiet : Bool) (ns : List Node) : Fiber → Prop
  | .text _ _ data _ => AcceptsText isTop isQuiet ns data
  | .element _ _ tag props _ _ children =>
    ∃ over as inside, ns = over ++ [.element (tag.map small) as inside] ∧ PassesOver isTop (· == tag.map small) over ∧ match props.only with
      | some v => children = [] ∧ (props.isQuiet = true ∨ isSameText (textsOf inside) (v.text?.getD []) = true)
      | none => FibersAccept false props.isQuiet inside children
  | .fragment _ _ _ children => FibersAccept isTop isQuiet ns children
def FibersAccept (isTop isQuiet : Bool) (ns : List Node) : List Fiber → Prop
  | [] => ns = []
  | f :: fs => ∃ ns₁ ns₂, ns = ns₁ ++ ns₂ ∧ f.Accepts isTop isQuiet ns₁ ∧ FibersAccept isTop isQuiet ns₂ fs
end

theorem fibersAccept_append {a b : Bool} {fs gs : List Fiber} {ns : List Node} :
    FibersAccept a b ns (fs ++ gs) ↔ ∃ ns₁ ns₂, ns = ns₁ ++ ns₂ ∧ FibersAccept a b ns₁ fs ∧ FibersAccept a b ns₂ gs := by
  induction fs generalizing ns with
  | nil =>
    simp only [List.nil_append, FibersAccept]
    exact ⟨fun h => ⟨[], ns, rfl, rfl, h⟩, fun ⟨_, _, e, e', h⟩ => by rw [e, e']; exact h⟩
  | cons f fs ih =>
    simp only [List.cons_append, FibersAccept, ih]
    constructor
    · rintro ⟨a, _, rfl, h, b, c, rfl, h', h''⟩; exact ⟨a ++ b, c, by simp, ⟨a, b, rfl, h, h'⟩, h''⟩
    · rintro ⟨_, c, rfl, ⟨a, b, rfl, h, h'⟩, h''⟩; exact ⟨a, b ++ c, by simp, h, b, c, rfl, h', h''⟩

theorem fibersAccept_one {a b : Bool} {f : Fiber} {ns : List Node} : FibersAccept a b ns [f] ↔ f.Accepts a b ns := by
  simp only [FibersAccept]
  exact ⟨fun ⟨_, _, e, h, e'⟩ => by rw [e, e', List.append_nil]; exact h, fun h => ⟨ns, [], (List.append_nil _).symm, h, rfl⟩⟩

theorem accepts_plain {a b : Bool} {ns : List Node} : ∀ {t : Tree}, formOf t = none → (t.Accepts a b ns ↔ ns = [])
  | .nothing, _ | .bool _, _ => by unfold Tree.Accepts; rfl
  | .text s, h => by
    unfold Tree.Accepts
    cases hs : s.isEmpty with
    | true => simp
    | false => simp [formOf, hs] at h
  | .number _, h | .element .., h | .fragment .., h | .list _, h => by simp [formOf] at h

mutual
theorem fiber_accepts : ∀ (t : Tree) (p : Option Plan) (m : Made) {a b : Bool} {ns : List Node}, p.isSome = (formOf t).isSome → (FibersAccept a b ns (fiber p t m).1.toList ↔ t.Accepts a b ns)
  | .nothing, p, m, a, b, ns, h | .bool _, p, m, a, b, ns, h => by
    cases p with
    | none => rw [accepts_plain rfl]; unfold fiber; simp [FibersAccept]
    | some p => simp [formOf] at h
  | .text s, p, m, a, b, ns, h => by
    cases p with
    | none => rw [accepts_plain (by simpa using h.symm)]; unfold fiber; simp [FibersAccept]
    | some p =>
      have hs : s.isEmpty = false := by cases e : s.isEmpty <;> simp [formOf, e] at h ⊢
      unfold fiber Tree.Accepts
      simp only [hs, Bool.false_eq_true, ite_false]
      split <;> (rw [Option.toList_some, fibersAccept_one]; unfold Fiber.Accepts; rfl)
  | .number x, p, m, a, b, ns, h => by
    cases p with
    | none => simp [formOf] at h
    | some p =>
      unfold fiber Tree.Accepts
      simp only []
      split <;> (rw [Option.toList_some, fibersAccept_one]; unfold Fiber.Accepts; rfl)
  | .list ts, p, m, a, b, ns, h => by
    cases p with
    | none => simp [formOf] at h
    | some p =>
      have := items_accepts ts p.old.isSome (p.old.elim [] Fiber.children) m (a := a) (b := b) (ns := ns)
      unfold fiber Tree.Accepts
      simp only [Option.toList_some, fibersAccept_one]
      unfold Fiber.Accepts; exact this
  | .fragment key content, p, m, a, b, ns, h => by
    cases p with
    | none => simp [formOf] at h
    | some p =>
      have := children_accepts content p.old.isSome (p.old.elim [] Fiber.children) m (a := a) (b := b) (ns := ns)
      unfold fiber Tree.Accepts
      simp only [Option.toList_some, fibersAccept_one]
      unfold Fiber.Accepts; exact this
  | .element tag key attributes content, p, m, a, b, ns, h => by
    cases p with
    | none => simp [formOf] at h
    | some p =>
      have inner := fun (b : Bool) (ns : List Node) => children_accepts content p.old.isSome (p.old.elim [] Fiber.children) m (a := false) (b := b) (ns := ns)
      unfold fiber Tree.Accepts
      cases e : onlyOf content with
      | none => simp only [e, Option.isSome_none, Bool.false_eq_true, ite_false]; split <;> (rw [Option.toList_some, fibersAccept_one]; unfold Fiber.Accepts; simp only [inner])
      | some v => simp only [e, Option.isSome_some, ite_true]; split <;> (rw [Option.toList_some, fibersAccept_one]; unfold Fiber.Accepts; simp only [true_and])
termination_by t => (sizeOf t, 0)
theorem fibers_accept : ∀ (ts : List Tree) (ps : List (Option Plan)) (index : Nat) (m : Made) {a b : Bool} {ns : List Node}, Aligned index ps ts →
    (FibersAccept a b ns (fibers ps ts m).1 ↔ AllAccept a b ns ts)
  | [], ps, _, m, a, b, ns, _ => by cases ps <;> (unfold fibers AllAccept FibersAccept; rfl)
  | t :: ts, [], _, _, _, _, _, h => h.elim
  | t :: ts, p :: ps, index, m, a, b, ns, h => by
    obtain ⟨h₁, -, h₂⟩ := aligned_cons h
    unfold fibers AllAccept
    simp only [fibersAccept_append, fiber_accepts t p m h₁, fibers_accept ts ps (index + 1) _ h₂]
termination_by ts => (sizeOf ts, 0)
theorem items_accepts : ∀ (ts : List Tree) (tracks : Bool) (old : List Fiber) (m : Made) {a b : Bool} {ns : List Node}, FibersAccept a b ns (items tracks old ts m).1 ↔ AllAccept a b ns ts
  | ts, tracks, old, m, _, _, _ => by unfold items; exact fibers_accept ts _ 0 m (inOrder_aligned tracks ts old 0 0)
termination_by ts => (sizeOf ts, 1)
theorem level_accepts : ∀ (t : Tree) (tracks : Bool) (old : List Fiber) (m : Made) {a b : Bool} {ns : List Node}, FibersAccept a b ns (level tracks old t m).1 ↔ t.Accepts a b ns
  | .list ts, tracks, old, m, _, _, _ => by unfold level Tree.Accepts; exact items_accepts ts tracks old m
  | .nothing, tracks, old, m, _, _, _ => by unfold level; exact fiber_accepts _ _ m (single_some ..)
  | .bool _, tracks, old, m, _, _, _ => by unfold level; exact fiber_accepts _ _ m (single_some ..)
  | .text _, tracks, old, m, _, _, _ => by unfold level; exact fiber_accepts _ _ m (single_some ..)
  | .number _, tracks, old, m, _, _, _ => by unfold level; exact fiber_accepts _ _ m (single_some ..)
  | .fragment key c, tracks, old, m, _, _, _ => by unfold level; exact fiber_accepts (.fragment key c) _ m (single_some ..)
  | .element a b c e, tracks, old, m, _, _, _ => by unfold level; exact fiber_accepts (.element a b c e) _ m (single_some ..)
termination_by t => (sizeOf t, 2)
/-- The fibers of a tree take what the tree takes. -/
theorem children_accepts : ∀ (t : Tree) (tracks : Bool) (old : List Fiber) (m : Made) {a b : Bool} {ns : List Node}, FibersAccept a b ns (children tracks old t m).1 ↔ t.Accepts a b ns
  | .fragment none c, tracks, old, m, _, _, _ => by unfold children Tree.Accepts; exact level_accepts c tracks old m
  | .fragment (some k) c, tracks, old, m, _, _, _ => by unfold children; exact level_accepts (.fragment (some k) c) tracks old m
  | .list ts, tracks, old, m, _, _, _ => by unfold children; exact level_accepts (.list ts) tracks old m
  | .nothing, tracks, old, m, _, _, _ => by unfold children; exact level_accepts _ tracks old m
  | .bool _, tracks, old, m, _, _, _ => by unfold children; exact level_accepts _ tracks old m
  | .text _, tracks, old, m, _, _, _ => by unfold children; exact level_accepts _ tracks old m
  | .number _, tracks, old, m, _, _, _ => by unfold children; exact level_accepts _ tracks old m
  | .element a b c e, tracks, old, m, _, _, _ => by unfold children; exact level_accepts (.element a b c e) tracks old m
termination_by t => (sizeOf t, 3)
end

/-! ## What the fibers take of a page -/

theorem textContent_is : ∀ is : List Item, textContentOf is = textsOf (bareOf is)
  | [] => by simp only [textContentOf, bareOf, textsOf]
  | .text s :: is => by simp only [textContentOf, bareOf, textsOf, Item.textContent, Node.textContent, textContent_is is]
  | .comment :: is => by simp only [textContentOf, bareOf, Item.textContent, List.nil_append, textContent_is is]
  | .element _ _ cs :: is => by simp only [textContentOf, bareOf, textsOf, Item.textContent, Node.textContent, textContent_is is, textContent_is cs]

theorem all_comments {is : List Item} : is.all (·.isComment) = true ↔ bareOf is = [] := by
  constructor
  · induction is with
    | nil => intro _; simp only [bareOf]
    | cons i is ih =>
      intro h
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 (List.all_cons ▸ h)
      cases i with
      | comment => simp only [bareOf]; exact ih b
      | text | element => cases a
  · intro h; exact List.all_eq_true.2 fun i hi => by rw [bare_nil h i hi]; rfl

theorem nextText_takes {a : Bool} {m : Nat} {s : Units} {r : Rest} : ∀ {is : List Item} {n : Nat}, nextText a n is = some (m, s, r) →
    ∃ over, bareOf is = over ++ .text s :: bareOf r.items ∧ PassesOver a (fun _ => false) over
  | [], _, h => by unfold nextText at h; cases h
  | .text t :: is, n, h => by unfold nextText at h; cases h; exact ⟨[], by simp only [bareOf, List.nil_append], fun _ h => nomatch h⟩
  | .comment :: is, n, h => by unfold nextText at h; simp only [bareOf]; exact nextText_takes h
  | .element tag as cs :: is, n, h => by
    unfold nextText at h
    split at h
    · next top =>
      obtain ⟨over, e, passes⟩ := nextText_takes h
      exact ⟨.element tag as (bareOf cs) :: over, by simp only [bareOf, e, List.cons_append], fun n hn => (List.mem_cons.1 hn).elim (fun e => ⟨top, _, _, _, e, rfl⟩) (passes n)⟩
    · cases h

theorem takes_nextText {a : Bool} {s : Units} {rest : List Node} : ∀ {is : List Item} {over : List Node} {n : Nat}, bareOf is = over ++ .text s :: rest → PassesOver a (fun _ => false) over →
    ∃ m r, nextText a n is = some (m, s, r) ∧ bareOf r.items = rest
  | [], over, _, h, _ => by simp [bareOf] at h
  | .comment :: is, over, n, h, passes => by unfold nextText; exact takes_nextText (by simpa only [bareOf] using h) passes
  | .text t :: is, over, n, h, passes => by
    simp only [bareOf] at h
    cases over with
    | nil => injection h with e h; injection e with e; exact ⟨n, ⟨n + 1, is⟩, by unfold nextText; rw [e], h⟩
    | cons o over =>
      injection h with e
      obtain ⟨-, _, _, _, e', -⟩ := passes o List.mem_cons_self
      rw [e'] at e; cases e
  | .element tag as cs :: is, over, n, h, passes => by
    simp only [bareOf] at h
    cases over with
    | nil => injection h with e; cases e
    | cons o over =>
      injection h with _ h
      obtain ⟨m, r, e, e'⟩ := takes_nextText (n := n + (Item.element tag as cs).size) h fun m hm => passes m (List.mem_cons_of_mem _ hm)
      exact ⟨m, r, by unfold nextText; rw [ite_eq_left (passes o List.mem_cons_self).1]; exact e, e'⟩

theorem nextElement_takes {a : Bool} {tag : Units} {m : Nat} {inside : List Item} {r : Rest} : ∀ {is : List Item} {n : Nat}, nextElement a tag n is = some (m, inside, r) →
    ∃ over as, bareOf is = over ++ .element tag as (bareOf inside) :: bareOf r.items ∧ PassesOver a (· == tag) over
  | [], _, h | .text _ :: _, _, h => by unfold nextElement at h; cases h
  | .comment :: is, n, h => by unfold nextElement at h; simp only [bareOf]; exact nextElement_takes h
  | .element t as cs :: is, n, h => by
    unfold nextElement at h
    split at h
    · next same =>
      cases h
      obtain rfl : t = tag := LawfulBEq.eq_of_beq same
      exact ⟨[], as, by simp only [bareOf, List.nil_append], fun _ h => nomatch h⟩
    · next other =>
      split at h
      · next top =>
        obtain ⟨over, as', e, passes⟩ := nextElement_takes h
        exact ⟨.element t as (bareOf cs) :: over, as', by simp only [bareOf, e, List.cons_append],
          fun n hn => (List.mem_cons.1 hn).elim (fun e => ⟨top, _, _, _, e, by simpa using other⟩) (passes n)⟩
      · cases h

theorem takes_nextElement {a : Bool} {tag : Units} {as : List Attribute} {inside rest : List Node} : ∀ {is : List Item} {over : List Node} {n : Nat},
    bareOf is = over ++ .element tag as inside :: rest → PassesOver a (· == tag) over → ∃ m cs r, nextElement a tag n is = some (m, cs, r) ∧ bareOf cs = inside ∧ bareOf r.items = rest
  | [], over, _, h, _ => by simp [bareOf] at h
  | .comment :: is, over, n, h, passes => by unfold nextElement; exact takes_nextElement (by simpa only [bareOf] using h) passes
  | .text t :: is, over, n, h, passes => by
    simp only [bareOf] at h
    cases over with
    | nil => injection h with e; cases e
    | cons o over =>
      injection h with e
      obtain ⟨-, _, _, _, e', -⟩ := passes o List.mem_cons_self
      rw [e'] at e; cases e
  | .element t as' cs :: is, over, n, h, passes => by
    simp only [bareOf] at h
    cases over with
    | nil =>
      injection h with e h; injection e with e _ e'
      exact ⟨n, cs, _, by unfold nextElement; rw [e, ite_eq_left (beq_self_eq_true _)], e', h⟩
    | cons o over =>
      injection h with e h
      obtain ⟨m, cs', r, found, e', e''⟩ := takes_nextElement (n := n + (Item.element t as' cs).size) h fun m hm => passes m (List.mem_cons_of_mem _ hm)
      obtain ⟨top, _, _, _, e₁, other⟩ := passes o List.mem_cons_self
      rw [← e] at e₁; injection e₁ with e₁
      exact ⟨m, cs', r, by unfold nextElement; rw [ite_eq_right (by rw [e₁]; simpa using other), ite_eq_left top]; exact found, e', e''⟩

mutual
/-- What a fiber that finds no difference has taken and passed over, it accepts. -/
theorem fiber_takes : ∀ (f : Fiber) {a b : Bool} {r r' : Rest} {f' : Fiber}, f.Sound → f.hydrate a b r = .ok (f', r') → ∃ ns, bareOf r.items = ns ++ bareOf r'.items ∧ f.Accepts a b ns
  | .text p _ data old, a, b, r, r', f', _, h => by
    unfold Fiber.hydrate at h
    split at h
    · cases h
    · next m s r₁ hn =>
      split at h
      · next same =>
        cases h
        obtain ⟨over, e, passes⟩ := nextText_takes hn
        exact ⟨over ++ [.text s], by rw [e]; simp, by unfold Fiber.Accepts; exact ⟨over, s, rfl, passes, by simpa using same⟩⟩
      · cases h
  | .element p _ tag props old gone children, a, b, r, r', f', sound, h => by
    unfold Fiber.Sound at sound; unfold Fiber.hydrate at h
    split at h
    · cases h
    · next m inside r₁ hn =>
      obtain ⟨over, as, e, passes⟩ := nextElement_takes hn
      split at h
      · cases h
      · next children' left hc =>
        split at h
        · cases h
        · next hl =>
          cases h
          refine ⟨over ++ [.element (tag.map small) as (bareOf inside)], by rw [e]; simp, ?_⟩
          unfold Fiber.Accepts
          refine ⟨over, as, _, rfl, passes, ?_⟩
          unfold leftOver at hl
          cases ho : props.only with
          | some v =>
            rw [ho] at hl
            simp only at hl
            split at hl
            · next same => exact ⟨(sound.2.1 v ho).1, by rw [← textContent_is]; simpa using same⟩
            · cases hl
          | none =>
            rw [ho] at hl
            simp only at hl
            split at hl
            · next all =>
              obtain ⟨ns, e', accepts⟩ := fibers_take children sound.2.2.2 hc
              simp only at e'
              rw [all_comments.1 all, List.append_nil] at e'
              rw [e']; exact accepts
            · cases hl
  | .fragment p isNew gone children, a, b, r, r', f', sound, h => by
    unfold Fiber.Sound at sound; unfold Fiber.hydrate at h
    split at h
    · cases h
    · next children' r₁ hc =>
      cases h
      obtain ⟨ns, e, accepts⟩ := fibers_take children sound.2 hc
      exact ⟨ns, e, by unfold Fiber.Accepts; exact accepts⟩
theorem fibers_take : ∀ (fs : List Fiber) {a b : Bool} {r r' : Rest} {fs' : List Fiber}, AllSound fs → hydrateAll a b r fs = .ok (fs', r') →
    ∃ ns, bareOf r.items = ns ++ bareOf r'.items ∧ FibersAccept a b ns fs
  | [], a, b, r, r', fs', _, h => by unfold hydrateAll at h; cases h; exact ⟨[], rfl, by unfold FibersAccept; rfl⟩
  | f :: fs, a, b, r, r', fs', sound, h => by
    unfold AllSound at sound; unfold hydrateAll at h
    split at h
    · cases h
    · next f' r₁ hf =>
      split at h
      · cases h
      · next fs₁ r₂ hfs =>
        cases h
        obtain ⟨ns₁, e₁, accepts₁⟩ := fiber_takes f sound.1 hf
        obtain ⟨ns₂, e₂, accepts₂⟩ := fibers_take fs sound.2 hfs
        exact ⟨ns₁ ++ ns₂, by rw [e₁, e₂, List.append_assoc], by unfold FibersAccept; exact ⟨ns₁, ns₂, rfl, accepts₁, accepts₂⟩⟩
end

mutual
/-- And what it accepts, it takes. -/
theorem takes_fiber : ∀ (f : Fiber) {a b : Bool} {r : Rest} {ns rest : List Node}, f.Accepts a b ns → bareOf r.items = ns ++ rest → ∃ f' r', f.hydrate a b r = .ok (f', r') ∧ bareOf r'.items = rest
  | .text p _ data old, a, b, r, ns, rest, accepts, e => by
    unfold Fiber.Accepts at accepts
    obtain ⟨over, s, rfl, passes, same⟩ := accepts
    obtain ⟨m, r', found, e'⟩ := takes_nextText (n := r.first) (by rw [e, List.append_assoc]; rfl) passes
    exact ⟨_, r', by unfold Fiber.hydrate; simp only [found]; rw [ite_eq_left (by simpa using same)], e'⟩
  | .element p _ tag props old gone children, a, b, r, ns, rest, accepts, e => by
    unfold Fiber.Accepts at accepts
    obtain ⟨over, as, inside, rfl, passes, content⟩ := accepts
    obtain ⟨m, cs, r', found, e', e''⟩ := takes_nextElement (n := r.first) (by rw [e, List.append_assoc]; rfl) passes
    cases ho : props.only with
    | some v =>
      rw [ho] at content
      obtain ⟨rfl, same⟩ := content
      refine ⟨_, r', by unfold Fiber.hydrate; simp only [found, hydrateAll, leftOver, ho]; rw [ite_eq_left (by rw [textContent_is, e']; simpa using same)], e''⟩
    | none =>
      rw [ho] at content
      obtain ⟨children', left, h, e₁⟩ := takes_fibers children (r := ⟨m + 1, cs⟩) (rest := []) content (by rw [e', List.append_nil])
      exact ⟨_, r', by unfold Fiber.hydrate; simp only [found, h, leftOver, ho]; rw [ite_eq_left (all_comments.2 e₁)], e''⟩
  | .fragment p isNew gone children, a, b, r, ns, rest, accepts, e => by
    unfold Fiber.Accepts at accepts
    obtain ⟨children', r', h, e'⟩ := takes_fibers children accepts e
    exact ⟨.fragment p isNew gone children', r', by unfold Fiber.hydrate; simp only [h], e'⟩
theorem takes_fibers : ∀ (fs : List Fiber) {a b : Bool} {r : Rest} {ns rest : List Node}, FibersAccept a b ns fs → bareOf r.items = ns ++ rest →
    ∃ fs' r', hydrateAll a b r fs = .ok (fs', r') ∧ bareOf r'.items = rest
  | [], a, b, r, ns, rest, accepts, e => by unfold FibersAccept at accepts; subst accepts; exact ⟨[], r, by unfold hydrateAll; rfl, e⟩
  | f :: fs, a, b, r, ns, rest, accepts, e => by
    unfold FibersAccept at accepts
    obtain ⟨ns₁, ns₂, rfl, accepts₁, accepts₂⟩ := accepts
    obtain ⟨f', r₁, h₁, e₁⟩ := takes_fiber f accepts₁ (by rw [e, List.append_assoc])
    obtain ⟨fs', r₂, h₂, e₂⟩ := takes_fibers fs accepts₂ e₁
    exact ⟨f' :: fs', r₂, by unfold hydrateAll; simp only [h₁, h₂], e₂⟩
end

/-! ## Attributes make no difference -/

theorem outline_nil {ms : List Node} (h : outlineOf ms = outlineOf []) : ms = [] := by rw [outlineOf_is] at h; exact List.map_eq_nil_iff.1 h

mutual
theorem Node.texts_outline : ∀ n : Node, n.outline.textContent = n.textContent
  | .text _ => by simp only [Node.outline]
  | .element _ _ cs => by simp only [Node.outline, Node.textContent, textsOf_outline cs]
theorem textsOf_outline : ∀ ns : List Node, textsOf (outlineOf ns) = textsOf ns
  | [] => by simp only [outlineOf]
  | n :: ns => by simp only [outlineOf, textsOf, n.texts_outline, textsOf_outline ns]
end

theorem PassesOver.like {a : Bool} {isFor : Units → Bool} : ∀ {ns ms : List Node}, PassesOver a isFor ns → outlineOf ms = outlineOf ns → PassesOver a isFor ms
  | [], ms, _, e => by rw [outline_nil e]; exact fun _ h => nomatch h
  | n :: ns, ms, h, e => by
    obtain ⟨ms₁, ms₂, rfl, e₁, e₂, -⟩ := outline_split (as := [n]) e
    obtain ⟨top, tag, as, inside, rfl, other⟩ := h n List.mem_cons_self
    obtain ⟨as', inside', rfl, -⟩ := outline_element e₁
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨top, _, _, _, rfl, other⟩
    · exact PassesOver.like (fun k hk => h k (List.mem_cons_of_mem _ hk)) e₂ m hm

theorem AcceptsText.like {a b : Bool} {ns ms : List Node} {s : Units} (h : AcceptsText a b ns s) (e : outlineOf ms = outlineOf ns) : AcceptsText a b ms s := by
  obtain ⟨over, server, rfl, passes, same⟩ := h
  obtain ⟨ms₁, ms₂, rfl, e₁, e₂, -⟩ := outline_split e
  exact ⟨ms₁, server, by rw [outline_text e₂], passes.like e₁, same⟩

mutual
theorem _root_.ReactDom.Tree.Accepts.like : ∀ {t : Tree} {a b : Bool} {ns ms : List Node}, t.Accepts a b ns → outlineOf ms = outlineOf ns → t.Accepts a b ms
  | .nothing, _, _, _, _, h, e | .bool _, _, _, _, _, h, e => by unfold Tree.Accepts at h ⊢; subst h; exact outline_nil e
  | .text s, _, _, _, _, h, e => by
    unfold Tree.Accepts at h ⊢
    cases hs : s.isEmpty with
    | true => simp only [hs, ite_true] at h ⊢; subst h; exact outline_nil e
    | false => simp only [hs, Bool.false_eq_true, ite_false] at h ⊢; exact h.like e
  | .number _, _, _, _, _, h, e => by unfold Tree.Accepts at h ⊢; exact AcceptsText.like h e
  | .fragment _ content, _, _, _, _, h, e => by unfold Tree.Accepts at h ⊢; exact Tree.Accepts.like h e
  | .list _, _, _, _, _, h, e => by unfold Tree.Accepts at h ⊢; exact AllAccept.like h e
  | .element tag _ attributes content, _, _, _, _, h, e => by
    unfold Tree.Accepts at h ⊢
    obtain ⟨over, as, inside, rfl, passes, same⟩ := h
    obtain ⟨ms₁, ms₂, rfl, e₁, e₂, -⟩ := outline_split e
    obtain ⟨as', inside', rfl, e₃⟩ := outline_element e₂
    refine ⟨ms₁, as', inside', rfl, passes.like e₁, ?_⟩
    have texts : textsOf inside' = textsOf inside := by rw [← textsOf_outline, e₃, textsOf_outline]
    cases ho : onlyOf content with
    | some v => simp only [ho] at same ⊢; rw [texts]; exact same
    | none => simp only [ho] at same ⊢; exact Tree.Accepts.like same e₃
theorem AllAccept.like : ∀ {ts : List Tree} {a b : Bool} {ns ms : List Node}, AllAccept a b ns ts → outlineOf ms = outlineOf ns → AllAccept a b ms ts
  | [], _, _, _, _, h, e => by unfold AllAccept at h ⊢; subst h; exact outline_nil e
  | t :: ts, _, _, _, _, h, e => by
    unfold AllAccept at h ⊢
    obtain ⟨ns₁, ns₂, rfl, h₁, h₂⟩ := h
    obtain ⟨ms₁, ms₂, rfl, e₁, e₂, -⟩ := outline_split e
    exact ⟨ms₁, ms₂, rfl, h₁.like e₁, h₂.like e₂⟩
end

/-! ## The theorems -/

/-- spec 031 FR9: **`hydrateRoot` reports no difference exactly where the tree takes the nodes of the page, or those at its beginning.** What is left over at the top of the page stays there. And *NaN*
alone is a difference on every page. React itself does this on the pages that `parse` gives: on one with a hidden `<input>`, a `<button>` or a `<form>` it takes more. -/
theorem hydrate_none {items : List Item} {t : Tree} (proper : t.Proper) :
    (hydrateRoot items t).2.2 = none ↔ t ≠ .number .nan ∧ ∃ ns rest, bareOf items = ns ++ rest ∧ t.Accepts true false ns := by
  obtain ⟨-, -, -, sound, -⟩ := first_fibers proper
  have accepts {ns : List Node} := children_accepts t false [] { ops := [], next := 1 } (a := true) (b := false) (ns := ns)
  unfold hydrateRoot takeOver
  by_cases number : t = .number .nan
  · subst number; exact ⟨(nomatch ·), fun h => absurd rfl h.1⟩
  simp only [Bool.false_eq_true, ite_false]
  cases h : hydrateAll true false ⟨1, items⟩ (children false [] t { ops := [], next := 1 }).1 with
  | ok x =>
    obtain ⟨ns, e, takes⟩ := fibers_take _ sound h
    exact ⟨fun _ => ⟨number, ns, _, e, accepts.1 takes⟩, fun _ => rfl⟩
  | error =>
    refine ⟨(nomatch ·), fun ⟨_, ns, rest, e, takes⟩ => ?_⟩
    obtain ⟨fs', r', found, -⟩ := takes_fibers _ (r := ⟨1, items⟩) (accepts.2 takes) e
    rw [h] at found; cases found

/-- spec 031 FR9: the same for two trees. **A server renders `u`, a browser reads that, and `hydrateRoot` gets `t`: React reports no difference exactly where `t` takes the nodes of `u`**, or those at
the beginning. -/
theorem server_none {u t : Tree} (described : u.isDescribed = true) (fits : u.fits ["div"] = true) (proper : t.Proper) :
    ∃ items, parse (html u) = some items ∧ ((hydrateRoot items t).2.2 = none ↔ t ≠ .number .nan ∧ ∃ ns rest, nodes u = ns ++ rest ∧ t.Accepts true false ns) := by
  obtain ⟨ms, e, outline, -⟩ := parse_outline described fits
  refine ⟨_, e, (hydrate_none proper).trans (and_congr_right fun _ => ?_)⟩
  rw [bareOf_withComments]
  constructor
  · rintro ⟨ns, rest, rfl, h⟩
    obtain ⟨ns', rest', e, e', -, -⟩ := outline_split outline.symm
    exact ⟨ns', rest', e, h.like e'⟩
  · rintro ⟨ns, rest, e, h⟩
    rw [e] at outline
    obtain ⟨ns', rest', rfl, e', -, -⟩ := outline_split outline
    exact ⟨ns', rest', rfl, h.like e'⟩

end ReactDom.Page
