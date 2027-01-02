import ReactDom.Renumber

/-!
# A page with nodes that React doesn't know

On a page that a server has sent there are nodes that React has no fiber for, such as the comment between two texts. `Dom.view` is such a page as React sees it. Operations that don't speak of these
nodes do to the page what they do to that view, and the DOM throws no error there either (`theorem Runs.of_view`). So what is proved of React's renders on its own pages holds for these, too.
-/

namespace ReactDom.Page

variable {known : Nat → Bool} {shown : Nat → List Node}

/-- What a node is for React, which knows some of its children. The others count as nodes without a number, and `shown` says as which. -/
def What.view (known : Nat → Bool) (shown : Nat → List Node) : What → What
  | .element tag attributes own children => .element tag attributes (own ++ (children.filter (!known ·)).flatMap shown) (children.filter known)
  | w => w

/-- The page as React sees it. -/
def Dom.view (known : Nat → Bool) (shown : Nat → List Node) (d : Dom) : Dom := fun n => if known n then (d n).map fun c => ⟨c.parent, c.what.view known shown⟩ else none

/-- What a node that React knows is in, it knows, too. -/
def Closed (known : Nat → Bool) (d : Dom) : Prop := ∀ {n p w}, known n = true → d n = some ⟨some p, w⟩ → known p = true

theorem view_known {d : Dom} {n : Nat} (k : known n = true) : d.view known shown n = (d n).map fun c => ⟨c.parent, c.what.view known shown⟩ := by unfold Dom.view; rw [ite_eq_left k]
theorem view_unknown {d : Dom} {n : Nat} (k : known n = false) : d.view known shown n = none := by unfold Dom.view; rw [k]; rfl

theorem view_set {d : Dom} {n : Nat} (k : known n = true) (c : Cell) : (d.set n c).view known shown = (d.view known shown).set n ⟨c.parent, c.what.view known shown⟩ := by
  funext m
  by_cases e : m = n
  · subst e; rw [view_known k, Dom.set_same, Dom.set_same]; rfl
  · cases km : known m with
    | true => rw [view_known km, Dom.set_other _ _ e, Dom.set_other _ _ e, view_known km]
    | false => rw [view_unknown km, Dom.set_other _ _ e, view_unknown km]

theorem view_loose {d : Dom} (ns : List Nat) : (d.loose ns).view known shown = (d.view known shown).loose (ns.filter known) := by
  funext m
  cases km : known m with
  | false =>
    rw [view_unknown km]
    unfold Dom.loose; rw [view_unknown km]; split <;> rfl
  | true =>
    rw [view_known km]
    unfold Dom.loose
    simp only [List.mem_filter, km, and_true, view_known km]
    split
    · cases d m <;> rfl
    · rfl

/-- What an operation leaves as it was: what React knows is in what it knows, and the other nodes are what they were. -/
structure Leaves (known : Nat → Bool) (d d' : Dom) : Prop where
  closed : Closed known d'
  others : ∀ m, known m = false → (d' m).map Cell.what = (d m).map Cell.what

theorem Leaves.refl {d : Dom} (closed : Closed known d) : Leaves known d d := ⟨closed, fun _ _ => rfl⟩
theorem Leaves.trans {d d' d'' : Dom} (h : Leaves known d d') (h' : Leaves known d' d'') : Leaves known d d'' := ⟨h'.closed, fun m k => (h'.others m k).trans (h.others m k)⟩

/-- A node that React knows is another one, or in another one that it knows. -/
theorem Leaves.set {d : Dom} (closed : Closed known d) {n : Nat} (k : known n = true) {c : Cell} (up : ∀ p, c.parent = some p → known p = true) : Leaves known d (d.set n c) := by
  refine ⟨fun {m p w} km h => ?_, fun m km => ?_⟩
  · by_cases e : m = n
    · subst e; rw [Dom.set_same] at h; cases h; exact up p rfl
    · rw [Dom.set_other _ _ e] at h; exact closed km h
  · rw [Dom.set_other]; rintro rfl; rw [k] at km; cases km

theorem Leaves.loose {d : Dom} (closed : Closed known d) (ns : List Nat) : Leaves known d (d.loose ns) := by
  refine ⟨fun {m p w} km h => ?_, fun m _ => ?_⟩
  · unfold Dom.loose at h
    split at h
    · cases e : d m with
      | none => rw [e] at h; cases h
      | some c => rw [e] at h; cases h
    · exact closed km h
  · unfold Dom.loose; split
    · cases d m <;> rfl
    · rfl

/-! ## Each operation -/

theorem view_detach {d e : Dom} {n : Nat} (k : known n = true) (closed : Closed known d) (h : (d.view known shown).detach n = some e) :
    ∃ d', d.detach n = some d' ∧ d'.view known shown = e ∧ Leaves known d d' := by
  unfold Dom.detach at h ⊢
  rw [view_known k] at h
  cases hn : d n with
  | none => rw [hn] at h; cases h
  | some c =>
    obtain ⟨parent, what⟩ := c
    rw [hn] at h
    cases parent with
    | none => cases h; exact ⟨d, rfl, rfl, .refl closed⟩
    | some p =>
      have kp := closed k hn
      simp only [Option.map_some, view_known kp] at h
      cases hp : d p with
      | none => rw [hp] at h; cases h
      | some c =>
        obtain ⟨above, what'⟩ := c
        rw [hp] at h
        cases what' with
        | text | comment => cases h
        | element tag as own cs =>
          simp only [Option.map_some, What.view, List.mem_filter, k, and_true] at h
          split at h
          · next mem =>
            cases h
            have up : ∀ q, above = some q → known q = true := fun q e => by cases e; exact closed kp hp
            have first : Leaves known d (d.set p ⟨above, .element tag as own (cs.erase n)⟩) := .set closed kp up
            refine ⟨_, by simp only [hp, mem, ite_true]; rfl, ?_, first.trans (.set first.closed k fun p (e : (none : Option Nat) = some p) => nomatch e)⟩
            have out : n ∉ cs.filter (!known ·) := by simp [k]
            rw [view_set k, view_set kp]
            simp only [What.view]
            rw [← List.erase_filter, ← List.erase_filter, List.erase_of_not_mem out]
          · cases h

/-- The place of a node among the children is the same one when those that React doesn't know are left out. -/
theorem view_insertAt {n : Nat} {before : Option Nat} {cs ds : List Nat} (k : known n = true) (h : insertAt before n (cs.filter known) = some ds) :
    ∃ cs', insertAt before n cs = some cs' ∧ cs'.filter known = ds ∧ cs'.filter (!known ·) = cs.filter (!known ·) := by
  unfold insertAt at h ⊢
  cases before with
  | none => cases h; exact ⟨_, rfl, by simp [k], by simp [k]⟩
  | some b =>
    simp only [List.mem_filter] at h ⊢
    split at h
    · next mem =>
      cases h
      have whole := List.takeWhile_append_dropWhile (p := (· != b)) (l := cs)
      have both : ∀ cs : List Nat, (cs.takeWhile (· != b)).filter known = (cs.filter known).takeWhile (· != b) ∧ (cs.dropWhile (· != b)).filter known = (cs.filter known).dropWhile (· != b) := by
        intro cs
        induction cs with
        | nil => exact ⟨rfl, rfl⟩
        | cons c cs ih =>
          by_cases e : c = b
          · subst e; simp [mem.2]
          · cases kc : known c <;> simp [e, kc, ih.1, ih.2]
      refine ⟨_, by rw [ite_eq_left mem.1], ?_, ?_⟩
      · rw [List.filter_append, List.filter_cons_of_pos k, (both cs).1, (both cs).2]
      · rw [List.filter_append, List.filter_cons_of_neg (by simp [k]), ← List.filter_append, whole]
    · cases h

theorem view_insert {d e : Dom} {p n : Nat} {before : Option Nat} (kp : known p = true) (k : known n = true) (closed : Closed known d) (h : (d.view known shown).insert p n before = some e) :
    ∃ d', d.insert p n before = some d' ∧ d'.view known shown = e ∧ Leaves known d d' := by
  unfold Dom.insert at h ⊢
  cases hd : (d.view known shown).detach n with
  | none => rw [hd] at h; cases h
  | some e₁ =>
    obtain ⟨d₁, hd₁, rfl, leaves⟩ := view_detach k closed hd
    rw [hd] at h
    rw [hd₁]
    simp only [view_known k, view_known kp] at h ⊢
    cases hn : d₁ n with
    | none => rw [hn] at h; cases h
    | some c =>
      obtain ⟨above, what⟩ := c
      cases hp : d₁ p with
      | none => rw [hn, hp] at h; cases h
      | some c =>
        obtain ⟨above', what'⟩ := c
        rw [hn, hp] at h
        cases what' with
        | text | comment => cases h
        | element tag as own cs =>
          simp only [Option.map_some, What.view] at h ⊢
          cases hi : insertAt before n (cs.filter known) with
          | none => rw [hi] at h; cases h
          | some ds =>
            obtain ⟨cs', hi', e, e'⟩ := view_insertAt k hi
            rw [hi] at h
            cases h
            have up : ∀ q, above' = some q → known q = true := fun q e => by cases e; exact leaves.closed kp hp
            have first : Leaves known d₁ (d₁.set p ⟨above', .element tag as own cs'⟩) := .set leaves.closed kp up
            refine ⟨_, by rw [hi'], ?_, leaves.trans (first.trans (.set first.closed k fun q e => by cases e; exact kp))⟩
            rw [view_set k, view_set kp]
            simp only [What.view, e, e']

/-- What React sees above a node is what is there. -/
theorem view_above {d : Dom} {a n : Nat} (h : Above d a n) (closed : Closed known d) : known n = true → Above (d.view known shown) a n := by
  induction h with
  | self => exact fun _ => .self
  | @up n p w hn _ ih => exact fun k => .up (by rw [view_known k, hn]; rfl) (ih (closed k hn))

/-- An operation that speaks only of nodes that React knows does to the page what it does to React's view of it. -/
theorem view_op {d e : Dom} {op : Op} (k : ∀ n ∈ op.nodes, known n = true) (closed : Closed known d) (allowed : op.isAllowed (d.view known shown)) (h : op.on (d.view known shown) = some e) :
    ∃ d', op.isAllowed d ∧ op.on d = some d' ∧ d'.view known shown = e ∧ Leaves known d d' := by
  have apart {n p : Nat} (kp : known p = true) (h : ¬ Above (d.view known shown) n p) : ¬ Above d n p := fun a => h (view_above a closed kp)
  cases op with
  | createElement n tag =>
    have kn := k n (by simp [Op.nodes])
    simp only [Op.on, view_known kn, Option.isNone_map] at h ⊢
    split at h
    · next new => cases h; exact ⟨_, trivial, by rw [ite_eq_left new], by rw [view_set kn]; rfl, .set closed kn fun p (e : (none : Option Nat) = some p) => nomatch e⟩
    · cases h
  | createText n s =>
    have kn := k n (by simp [Op.nodes])
    simp only [Op.on, view_known kn, Option.isNone_map] at h ⊢
    split at h
    · next new => cases h; exact ⟨_, trivial, by rw [ite_eq_left new], by rw [view_set kn]; rfl, .set closed kn fun p (e : (none : Option Nat) = some p) => nomatch e⟩
    · cases h
  | append p n =>
    have kp := k p (by simp [Op.nodes])
    obtain ⟨d', e, v, l⟩ := view_insert (before := none) kp (k n (by simp [Op.nodes])) closed h
    exact ⟨d', apart kp allowed, e, v, l⟩
  | insertBefore p n b =>
    have kp := k p (by simp [Op.nodes])
    obtain ⟨d', e, v, l⟩ := view_insert (before := some b) kp (k n (by simp [Op.nodes])) closed h
    exact ⟨d', apart kp allowed, e, v, l⟩
  | remove p n =>
    have kn := k n (by simp [Op.nodes])
    simp only [Op.on, view_known kn] at h ⊢
    cases hn : d n with
    | none => rw [hn] at h; cases h
    | some c =>
      rw [hn] at h
      simp only [Option.map_some] at h ⊢
      split at h
      · next up =>
        obtain ⟨d', e, v, l⟩ := view_detach kn closed h
        exact ⟨d', trivial, by rw [ite_eq_left up]; exact e, v, l⟩
      · cases h
  | change n c =>
    have kn := k n (by simp [Op.nodes])
    simp only [Op.on, view_known kn] at h ⊢
    cases hn : d n with
    | none => rw [hn] at h; cases h
    | some cell =>
      obtain ⟨above, what⟩ := cell
      rw [hn] at h
      cases what with
      | text | comment => cases h
      | element tag as own cs => cases h; exact ⟨_, trivial, rfl, by rw [view_set kn]; rfl, .set closed kn fun p e => by cases e; exact closed kn hn⟩
  | content n s =>
    have kn := k n (by simp [Op.nodes])
    simp only [Op.on, view_known kn] at h ⊢
    cases hn : d n with
    | none => rw [hn] at h; cases h
    | some cell =>
      obtain ⟨above, what⟩ := cell
      rw [hn] at h
      cases what with
      | text | comment => cases h
      | element tag as own cs =>
        cases h
        have first := Leaves.loose closed cs
        exact ⟨_, trivial, rfl, by rw [view_set kn, view_loose]; simp [What.view], first.trans (.set first.closed kn fun p e => by cases e; exact closed kn hn)⟩
  | data n s =>
    have kn := k n (by simp [Op.nodes])
    simp only [Op.on, view_known kn] at h ⊢
    cases hn : d n with
    | none => rw [hn] at h; cases h
    | some cell =>
      obtain ⟨above, what⟩ := cell
      rw [hn] at h
      cases what with
      | element | comment => cases h
      | text => cases h; exact ⟨_, trivial, rfl, by rw [view_set kn]; rfl, .set closed kn fun p e => by cases e; exact closed kn hn⟩

/-- spec 031 FR9: what runs on the page as React sees it runs on the real one, too, and leads to the same. The nodes that React doesn't know are what they were. -/
theorem Runs.of_view : ∀ {ops : List Op} {d e : Dom}, Runs ops (d.view known shown) e → (∀ op ∈ ops, ∀ n ∈ op.nodes, known n = true) → Closed known d →
    ∃ d', Runs ops d d' ∧ d'.view known shown = e ∧ Leaves known d d'
  | [], d, _, h, _, closed => ⟨d, rfl, h, .refl closed⟩
  | op :: ops, d, e, ⟨allowed, e₁, h, rest⟩, k, closed => by
    obtain ⟨d₁, allowed', h', rfl, leaves⟩ := view_op (k op List.mem_cons_self) closed allowed h
    obtain ⟨d₂, rest', v, leaves'⟩ := Runs.of_view rest (fun op h => k op (List.mem_cons_of_mem _ h)) leaves.closed
    exact ⟨d₂, ⟨allowed', d₁, h', rest'⟩, v, leaves.trans leaves'⟩

end ReactDom.Page
