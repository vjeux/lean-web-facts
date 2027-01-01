import Facts.Follow
import Facts.JsonStore

/-!
# The small store gets the cells of an answer

Between two steps the real store got the cells of a JSON value, and maybe others. Then the store with unknowns gets the cells that stand for a form of it, and the filling
says where these are, what the new unknowns are, and of which names nothing is said. Nothing that was known changes (`Filling.more`, spec 027 FR5).
-/

namespace Facts.Json

open Ecma Ecma.Machine EcmaEngine Facts.Exact

/-! ## More cells -/

/-- The store with some more cells. -/
def grown (σ : Store) (cs : List Cell) : Store := cs.foldl (fun σ c => (σ.add c).2) σ

theorem grown_size : ∀ (cs : List Cell) (σ : Store), (grown σ cs).size = σ.size + cs.length
  | [], _ => rfl
  | c :: cs, σ => by
    show (grown (σ.add c).2 cs).size = _
    rw [grown_size cs (σ.add c).2, List.length_cons]
    show σ.size + 1 + cs.length = _
    omega

theorem grown_cell : ∀ (cs : List Cell) (σ : Store) (r : Nat), (grown σ cs).cell? r = if r < σ.size then σ.cell? r else cs[r - σ.size]?
  | [], σ, r => by
    show σ.cell? r = _
    split
    · rfl
    · exact Memory.get?_none _ (by omega)
  | c :: cs, σ, r => by
    show (grown (σ.add c).2 cs).cell? r = _
    rw [grown_cell cs (σ.add c).2 r, Store.cell?_add]
    show (if r < σ.size + 1 then (if r = σ.size then some c else σ.cell? r) else cs[r - (σ.size + 1)]?) = _
    by_cases h : r < σ.size
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]
    · rw [ite_eq_right h]
      by_cases e : r = σ.size
      · rw [ite_eq_left (by omega), ite_eq_left e, e, Nat.sub_self]; rfl
      · rw [ite_eq_right (by omega), show r - σ.size = r - (σ.size + 1) + 1 by omega]; rfl

/-! ## The filling that says where they are -/

/-- The new cells are in the real store, each at an address of its own where nothing was before. -/
structure Fresh (F : Filling sorts) (n size size' : Nat) (to : List Ref) : Prop where
  grows : size ≤ size'
  old : ∀ r : Nat, r < n → (F.addr r : Nat) < size
  new : ∀ r ∈ to, size ≤ r ∧ r < size'
  apart : to.Nodup
  alone : ∀ r, F.shared r = false

/-- What is at a place of a list that begins at `k`. -/
def atFrom {α : Type} (k : Nat) (xs : List α) (r : Nat) : Option α := if k ≤ r then xs[r - k]? else none

theorem atFrom_add {α : Type} (k : Nat) (xs : List α) (i : Nat) : atFrom k xs (k + i) = xs[i]? := by
  unfold atFrom; rw [ite_eq_left (Nat.le_add_right k i), Nat.add_sub_cancel_left]

theorem atFrom_some {α : Type} {k : Nat} {xs : List α} {r : Nat} {a : α} (h : atFrom k xs r = some a) : ∃ i, r = k + i ∧ xs[i]? = some a := by
  unfold atFrom at h
  split at h
  · next hk => exact ⟨r - k, by omega, h⟩
  · cases h

theorem atFrom_below {α : Type} {k : Nat} {xs : List α} {r : Nat} (h : r < k) : atFrom k xs r = none := ite_eq_right (by omega)

/-- Where each cell is, when those from `n` on are at the addresses `to`, and all that come later at `size` and after. -/
def moreAddr (f : Nat → Nat) (n size : Nat) (to : List Nat) (r : Nat) : Nat :=
  if r < n then f r else match to[r - n]? with
    | some t => t
    | none => size + (r - n - to.length)

theorem Fresh.inj {F : Filling sorts} {n size size' : Nat} {to : List Ref} (h : Fresh F n size size' to) {a b : Nat} (e : moreAddr F.addr n size' to a = moreAddr F.addr n size' to b) : a = b := by
  have place (r : Nat) (hr : ¬ r < n) : (∃ t, to[r - n]? = some t ∧ moreAddr F.addr n size' to r = t ∧ size ≤ t ∧ t < size') ∨
      (to.length ≤ r - n ∧ moreAddr F.addr n size' to r = size' + (r - n - to.length)) := by
    unfold moreAddr
    rw [ite_eq_right hr]
    cases ht : to[r - n]? with
    | some t => exact .inl ⟨t, rfl, rfl, h.new t (List.mem_of_getElem? ht)⟩
    | none => exact .inr ⟨List.getElem?_eq_none_iff.1 ht, rfl⟩
  have below (r : Nat) (hr : r < n) : moreAddr F.addr n size' to r = F.addr r := ite_eq_left hr
  have hs := h.grows
  have late (r : Nat) (hr : ¬ r < n) : size ≤ moreAddr F.addr n size' to r := by
    rcases place r hr with ⟨t, _, e', ht, _⟩ | ⟨_, e'⟩
    · rw [e']; exact ht
    · rw [e']; exact Nat.le_trans hs (Nat.le_add_right _ _)
  by_cases ha : a < n <;> by_cases hb : b < n
  · rw [below a ha, below b hb] at e; exact F.addr_alone (h.alone b) e
  · have lt := h.old a ha
    rw [← below a ha, e] at lt
    exact absurd lt (Nat.not_lt.2 (late b hb))
  · have lt := h.old b hb
    rw [← below b hb, ← e] at lt
    exact absurd lt (Nat.not_lt.2 (late a ha))
  · rcases place a ha with ⟨t, hta, e₁, _, lt⟩ | ⟨la, e₁⟩ <;> rcases place b hb with ⟨u, hub, e₂, _, lt'⟩ | ⟨lb, e₂⟩
    · have same : t = u := e₁.symm.trans (e.trans e₂)
      subst same
      obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.1 hta
      obtain ⟨hj, hj'⟩ := List.getElem?_eq_some_iff.1 hub
      have pair := List.pairwise_iff_getElem.1 h.apart
      rcases Nat.lt_trichotomy (a - n) (b - n) with less | same | less
      · exact absurd (hi'.trans hj'.symm) (pair _ _ hi hj less)
      · omega
      · exact absurd (hj'.trans hi'.symm) (pair _ _ hj hi less)
    · exact absurd lt (Nat.not_lt.2 (Nat.le_trans (Nat.le_add_right size' _) (Nat.le_of_eq (e₁.symm.trans (e.trans e₂)).symm)))
    · exact absurd lt' (Nat.not_lt.2 (Nat.le_trans (Nat.le_add_right size' _) (Nat.le_of_eq (e₁.symm.trans (e.trans e₂)))))
    · have same : size' + (a - n - to.length) = size' + (b - n - to.length) := e₁.symm.trans (e.trans e₂)
      omega

/-- What is under a mark of its own number, if anything is. -/
abbrev Marked := Option (Nat × Thing sorts)

/-- The filling with the cells of an answer: they are at `to`, the unknowns from `k` on are `us`, and the cells say nothing of some names. -/
def _root_.Facts.Filling.more (F : Filling sorts) {n size size' : Nat} {to : List Ref} (h : Fresh F n size size' to) (k : Nat) (us : List Lang) (cells : List Open) (m : Marked) :
    Filling sorts where
  addr := moreAddr F.addr n size' to
  addr_inj e := .inl (h.inj e)
  unknown r := (atFrom k us r).or (F.unknown r)
  marks r := match m with
    | some (i, t) => if r = i then some t else F.marks r
    | none => F.marks r
  unsaid r s := F.unsaid r s || match atFrom n cells r with
    | some o => o.isUnsaid s
    | none => false

/-- What is known then. -/
def _root_.Facts.Knowledge.more (K : Knowledge sorts) (n k : Nat) (cells : List Open) (shapes : List Shape) : Knowledge sorts := { K with
  shape := fun r => (atFrom k shapes r).or (K.shape r)
  unsaid := fun r => match atFrom n cells r with
    | some o => o.unsaid
    | none => K.unsaid r }

/-- On this page each cell is alone, and may change, and says everything of itself but what is unsaid of some of those that are there. -/
structure Plain (F : Filling sorts) (n : Nat) : Prop where
  both : F.both = false
  shared : ∀ r, F.shared r = false
  stays : ∀ r, F.stays r = false
  secret : ∀ r, F.secret r = false
  unsaid : ∀ r : Nat, n ≤ r → ∀ s, F.unsaid r s = false

theorem Plain.fixed {F : Filling sorts} {n : Nat} (h : Plain F n) (r : Ref) : F.fixed r = false := by unfold Filling.fixed; rw [h.shared, h.stays]; rfl

theorem Plain.moved {F G : Filling sorts} {n n' : Nat} (h : Plain F n) (hG : F.Moved G) (hn : n ≤ n') : Plain G n' where
  both := hG.both.trans h.both
  shared r := by rw [hG.shared]; exact h.shared r
  stays r := by rw [hG.stays]; exact h.stays r
  secret r := by rw [hG.secret]; exact h.secret r
  unsaid r hr s := by rw [hG.unsaid]; exact h.unsaid r (by omega) s


section
variable {F : Filling sorts} {K : Knowledge sorts} {σ τ τ' : Store} {n k size size' : Nat} {to : List Ref} {us : List Lang} {cells : List Open} {shapes : List Shape} {m : Marked}

theorem more_old (h : Fresh F n size size' to) {r : Nat} (hr : r < n) : (F.more h k us cells m).addr r = F.addr r := ite_eq_left hr

theorem more_later (h : Fresh F n size size' to) (i : Nat) : (F.more h k us cells m).addr (n + to.length + i) = size' + i := by
  show moreAddr F.addr n size' to (n + to.length + i) = _
  unfold moreAddr
  rw [ite_eq_right (by omega), show n + to.length + i - n = to.length + i by omega, List.getElem?_eq_none (by omega)]
  show size' + (to.length + i - to.length) = _
  omega

theorem more_unknown (h : Fresh F n size size' to) {i : Nat} {u : Lang} (hu : us[i]? = some u) : (F.more h k us cells m).unknown (k + i) = some u := by
  show (atFrom k us (k + i)).or _ = _
  rw [atFrom_add, hu]; rfl

/-- It says of the new cells and unknowns what `Places` asks for, when each unknown has its own number or one of a value that was there. -/
theorem more_places {sym : Nat → Nat} (h : Fresh F n size size' to) (hp : Plain F n)
    (hs : ∀ (i : Nat) (u : Lang), us[i]? = some u → sym (k + i) = k + i ∨ (F.more h k us cells m).val (.sym (sym (k + i))) = u.val) : Places sym (F.more h k us cells m) n k cells to us where
  addr i r hr := by
    show moreAddr F.addr n size' to (n + i) = r
    unfold moreAddr
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hr]
  unknown i u hu := (hs i u hu).elim (fun e => by rw [e]; exact (F.more h k us cells m).val_sym_unknown (more_unknown h hu)) id
  unsaid i o ho s := by
    show (F.unsaid (n + i) s || _) = _
    rw [hp.unsaid _ (Nat.le_add_right n i), atFrom_add, ho]; rfl
  secret _ _ := rfl

/-- Nothing else is another thing now: no unknown of `K` is one of the new ones, and the mark is none that anything is known of. -/
theorem more_agree (h : Fresh F n size size' to) (hp : Plain F n) (hk : ∀ r : Nat, (K.shape r).isSome = true ∨ r < n → r < k) (hm : ∀ i t, m = some (i, t) → (K.marks i).isIn n i = false)
    (hs : ∀ r : Nat, (K.shape r).isSome = true → F.unknown r ≠ none) : Agree K n F (F.more h k us cells m) where
  addr r hr := (more_old h hr).symm
  sym r hr := by
    have hu : (F.more h k us cells m).unknown r = F.unknown r := by
      show (atFrom k us r).or _ = _
      rw [atFrom_below (hk r hr)]; rfl
    cases hv : F.unknown r with
    | some w => rw [F.val_sym_unknown hv, (F.more h k us cells m).val_sym_unknown (hu.trans hv)]
    | none =>
      rcases hr with hr | hr
      · exact absurd hv (hs r hr)
      · rw [F.val_sym hv, (F.more h k us cells m).val_sym (hu.trans hv), more_old h hr]
  marks r hr := by
    cases m with
    | none => rfl
    | some x =>
      obtain ⟨i, t⟩ := x
      show _ = if r = i then some t else F.marks r
      rw [ite_eq_right]
      rintro rfl
      rw [hm _ t rfl] at hr; cases hr
  unsaid r s hr := by show (F.unsaid r s || _) = true; rw [hr]; rfl
  secret r hr := by rw [hp.secret] at hr; cases hr

/-- What the values of a shape are doesn't depend on what the implementation answers. -/
theorem shape_any {p : Profile} {answers : Answers} {s : Shape} {v : Val sorts} (h : Shape.Has (M := EcmaEngine.model .v8) s v) : Shape.Has (M := withAnswers p answers) s v :=
  Shape.Has.rec (M := EcmaEngine.model .v8) (motive := fun s v _ => Shape.Has (M := withAnswers p answers) s v) (fun x => .number (M := withAnswers p answers) x)
    (fun x n h hx => .whole (M := withAnswers p answers) x n h hx) (fun s h => .string (M := withAnswers p answers) s h) (fun n h => .integer (M := withAnswers p answers) n h)
    (fun v h => .any (M := withAnswers p answers) v h) (fun v h => .hidden (M := withAnswers p answers) v h) h

/-- What is known of the new unknowns is so, and what was known is still so. -/
theorem more_knows (h : Fresh F n size size' to) (hp : Plain F n) {p : Profile} {answers : Answers} (hF : Filling.Knows (M := withAnswers p answers) F K)
    (hK : Knowledge.Closed (M := withAnswers p answers) K) (hk : ∀ r : Nat, (K.shape r).isSome = true → r < k) (hm : ∀ i t, m = some (i, t) → K.marks i = .anything)
    (size_ : us.length = shapes.length) (has : ∀ (i : Nat) (s : Shape) (u : Lang), shapes[i]? = some s → us[i]? = some u → s.Has (M := EcmaEngine.model .v8) u.val)
    (names : ∀ (i : Nat) (o : Open), cells[i]? = some o → ∀ s, o.isUnsaid s = true → (o.unsaid.map fun f => f s) = some true := by
      intro _ o _ s h; unfold Open.isUnsaid at h; split at h <;> first | (rename_i e; rw [e]; exact congrArg some h) | cases h) :
    Filling.Knows (M := withAnswers p answers) (F.more h k us cells m) (K.more n k cells shapes) ∧ Knowledge.Closed (M := withAnswers p answers) (K.more n k cells shapes) := by
  let G := F.more h k us cells m
  let L := K.more n k cells shapes
  have shape_old {r : Nat} (hr : (K.shape r).isSome = true) : L.shape r = K.shape r := by
    show (atFrom k shapes r).or _ = _
    rw [atFrom_below (hk r hr)]; rfl
  have unknown_old {r : Nat} (hr : (K.shape r).isSome = true) : F.unknown r = G.unknown r := by
    show _ = (atFrom k us r).or _
    rw [atFrom_below (hk r hr)]; rfl
  have marks_old (r : Nat) (hr : (K.marks r).isKnown = true) : F.marks r = G.marks r := by
    cases m with
    | none => rfl
    | some x =>
      obtain ⟨i, t⟩ := x
      show _ = if r = i then some t else F.marks r
      rw [ite_eq_right]
      rintro rfl
      rw [hm _ t rfl] at hr; cases hr
  -- a shape that was known is the same
  have shapeOf {v : Val sorts} (hv : (Knowledge.shapeOf (M := withAnswers p answers) K v).isSome = true) :
      Knowledge.shapeOf (M := withAnswers p answers) L v = Knowledge.shapeOf (M := withAnswers p answers) K v := by
    cases v <;> first | rfl | exact shape_old hv | (rename_i m; cases m <;> rfl)
  have shapesOf : ∀ {vs : List (Val sorts)}, (Knowledge.shapesOf (M := withAnswers p answers) K vs).isSome = true →
      Knowledge.shapesOf (M := withAnswers p answers) L vs = Knowledge.shapesOf (M := withAnswers p answers) K vs := by
    intro vs
    induction vs with
    | nil => exact fun _ => rfl
    | cons v vs ih =>
      intro hv
      simp only [Knowledge.shapesOf] at hv ⊢
      split at hv
      · next s ts hs hts => rw [shapeOf (by rw [hs]; rfl), ih (by rw [hts]; rfl), hs, hts]
      · cases hv
  have settled {v : Val sorts} (hv : Knowledge.settled (M := withAnswers p answers) K v = true) : Knowledge.settled (M := withAnswers p answers) L v = true := by
    rcases settled_iff.1 hv with ⟨b, rfl⟩ | h
    · rfl
    · exact settled_iff.2 (.inr (by rw [shapeOf h]; exact h))
  have hne := hF.unknown_ne
  refine ⟨⟨fun r hr => ?_, fun r s hr => ?_, fun op vs v w hv' hv => ?_, fun r => ?_, fun r s hs => ?_, ?_, ?_, ?_, ?_⟩, fun op vs v hv => ?_⟩
  · have hr : (atFrom k shapes r).or (K.shape r) = none := hr
    show (atFrom k us r).or (F.unknown r) = none
    cases hs : atFrom k shapes r with
    | some s => rw [hs] at hr; cases hr
    | none =>
      rw [hs] at hr
      have : atFrom k us r = none := by
        unfold atFrom at hs ⊢
        split at hs
        · next le => rw [ite_eq_left le]; rw [List.getElem?_eq_none_iff] at hs ⊢; omega
        · next nl => rw [ite_eq_right nl]
      rw [this]; exact hF.known r hr
  · have hr : (atFrom k shapes r).or (K.shape r) = some s := hr
    show ∃ w, (atFrom k us r).or (F.unknown r) = some w ∧ _
    cases hs : atFrom k shapes r with
    | some s' =>
      rw [hs] at hr; cases hr
      obtain ⟨i, rfl, hi⟩ := atFrom_some hs
      obtain ⟨u, hu⟩ : ∃ u, us[i]? = some u := ⟨_, List.getElem?_eq_getElem (by rw [size_]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
      refine ⟨u, by rw [atFrom_add, hu]; rfl, ?_⟩
      exact shape_any (has i s u hi hu)
    | none =>
      rw [hs] at hr
      have hr : K.shape r = some s := hr
      obtain ⟨w, hw, hh⟩ := hF.has r s hr
      refine ⟨w, ?_, hh⟩
      rw [atFrom_below (hk r (by rw [hr]; rfl))]; exact hw
  · have hc := hK op vs v hv'
    rw [← shapesOf_map (F := F) (G := G) (fun r hr => unknown_old hr) hne marks_old hc.1] at hv
    rw [← shapeOf_val (F := F) (G := G) (fun r hr => unknown_old hr) hne marks_old hc.2]
    exact hF.made op vs v w hv' hv
  · show (K.marks r).Says (G.marks r)
    cases hm' : m with
    | none => have : G.marks r = F.marks r := by show (match m with | some (i, t) => _ | none => _) = _; rw [hm']
              rw [this]; exact hF.marks r
    | some x =>
      obtain ⟨i, t⟩ := x
      have e : G.marks r = if r = i then some t else F.marks r := by show (match m with | some (i, t) => _ | none => _) = _; rw [hm']
      rw [e]
      split
      · next e => subst e; rw [hm _ t hm']; trivial
      · exact hF.marks r
  · have hs : (F.unsaid r s || match atFrom n cells r with | some o => o.isUnsaid s | none => false) = true := hs
    have says : (K.more n k cells shapes).unsaid r = match atFrom n cells r with | some o => o.unsaid | none => K.unsaid r := rfl
    unfold Knowledge.saysOf
    rw [says]
    cases ho : atFrom n cells r with
    | none =>
      rw [ho, Bool.or_false] at hs
      exact hF.unsaid r s hs
    | some o =>
      obtain ⟨i, rfl, hi⟩ := atFrom_some ho
      rw [ho, show F.unsaid (n + i) s = false from hp.unsaid _ (Nat.le_add_right n i) s, Bool.false_or] at hs
      have := names i o hi s hs
      cases hn : o.unsaid with
      | none => rw [hn] at this; cases this
      | some f => rw [hn] at this; simp only [hn, show f s = true from Option.some.inj this, Bool.not_true]
  · exact fun r hr => by cases hr
  · exact fun r hr => by cases hr
  · exact fun r hr => by cases hr
  · exact fun both => by cases both
  · have hc := hK op vs v hv
    exact ⟨by rw [shapesOf hc.1]; exact hc.1, settled hc.2⟩

/-- spec 027 FR5: the small store gets the cells that stand for a form. What the real store has there and elsewhere is that, with the unknowns filled in. -/
theorem more_filled (h : Filled F σ τ) (hg : Grows τ τ') (hw : withinStore K σ.size σ = true) (fresh : Fresh F σ.size τ.size τ'.size to)
    (agree : Agree K σ.size F (F.more fresh k us cells m)) (size_ : to.length = cells.length) (all : AllFilled (F.more fresh k us cells m) τ' σ.size cells) :
    Filled (F.more fresh k us cells m) (grown σ (cells.map (·.cell))) τ' where
  next i := by rw [grown_size, List.length_map, ← size_]; exact more_later fresh i
  alone _ := rfl
  cells (r : Nat) := by
    rw [grown_cell]
    by_cases hr : r < σ.size
    · rw [ite_eq_left hr, more_old fresh hr, hg.same _ (h.addr_lt hr)]
      have hc := h.cells r
      revert hc
      cases hσ : σ.cell? r with
      | none => intro hc; cases hd : τ.cell? (F.addr r) <;> rw [hd] at hc <;> cases hc; exact .none
      | some c =>
        intro hc
        cases hd : τ.cell? (F.addr r) <;> rw [hd] at hc <;> cases hc
        next hc => exact .some (hc.agree agree (fun p _ => by cases p.1 <;> rfl) (withinStore_spec hw hσ))
    · rw [ite_eq_right hr]
      obtain ⟨i, rfl⟩ : ∃ i, r = σ.size + i := ⟨r - σ.size, (Nat.add_sub_cancel' (Nat.le_of_not_lt hr)).symm⟩
      rw [Nat.add_sub_cancel_left, List.getElem?_map]
      cases hi : cells[i]? with
      | some o => exact all i o hi
      | none =>
        have le : to.length ≤ i := by rw [size_]; exact List.getElem?_eq_none_iff.1 hi
        obtain ⟨j, rfl⟩ : ∃ j, i = to.length + j := ⟨i - to.length, (Nat.add_sub_cancel' le).symm⟩
        rw [← Nat.add_assoc, more_later fresh j, show τ'.cell? (τ'.size + j) = none from Memory.get?_none _ (Nat.le_add_right _ _)]
        exact .none

end

end Facts.Json
