import Facts.PiecesMade

/-!
# Into a piece

Where the run with unknowns calls a piece, the real run is at the place where the piece begins: with the caller's cells in the place of its own, and the caller's values in the place of its unknowns
(`At.entered`). What the caller hands to it is data from then on.
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

/-! ## The store where a piece begins -/

theorem put_size (σ : Store) : ∀ cs : List (Nat × Cell), (put σ cs).size = σ.size
  | [] => rfl
  | (_, _) :: cs => put_size σ cs

theorem put_cell (σ : Store) (r : Nat) : ∀ cs : List (Nat × Cell), (put σ cs).cell? r = match cs.find? (fun c => Nat.beq c.1 r) with
    | some c => (σ.cell? r).map fun _ => c.2
    | none => σ.cell? r
  | [] => rfl
  | (t, c) :: cs => by
    have ih := put_cell σ r cs
    show ((put σ cs).change (fun _ => c) t).cell? r = _
    rw [Store.cell?_change, List.find?_cons]
    by_cases e : r = t
    · subst e
      rw [ite_eq_left rfl, show Nat.beq (r, c).1 r = true from Nat.beq_refl r, ih]
      dsimp only
      split
      · rw [Option.map_map]; rfl
      · rfl
    · have ne : Nat.beq (t, c).1 r = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact fun h => e h.symm
      rw [ite_eq_right e, ne]; exact ih

/-- At no other address is another cell. -/
theorem put_other {σ : Store} {cs : List (Nat × Cell)} {r : Nat} (h : ∀ c ∈ cs, c.1 ≠ r) : (put σ cs).cell? r = σ.cell? r := by
  rw [put_cell, List.find?_eq_none.2 fun c hc => by rw [Nat.beq_eq]; exact h c hc]

/-- Where each address is there once, its cell is there, if the store had one. -/
theorem put_here {σ : Store} {cs : List (Nat × Cell)} (once : (cs.map (·.1)).Nodup) {r : Nat} {c : Cell} (h : (r, c) ∈ cs) (there : (σ.cell? r).isSome = true) : (put σ cs).cell? r = some c := by
  rw [put_cell]
  have found : cs.find? (fun c => Nat.beq c.1 r) = some (r, c) := by
    induction cs with
    | nil => cases h
    | cons d cs ih =>
      rw [List.map_cons, List.nodup_cons] at once
      rw [List.find?_cons]
      rcases List.mem_cons.1 h with rfl | h
      · rw [show Nat.beq (r, c).1 r = true from Nat.beq_refl r]
      · have ne : Nat.beq d.1 r = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]
          intro e; exact once.1 (List.mem_map.2 ⟨(r, c), h, e.symm⟩)
        rw [ne]; exact ih once.2 h
  rw [found]
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 there
  rw [he]; rfl

section
variable {p : Profile} {answers : Answers} {W : World p answers}

theorem storeOf_size (q : Piece) : (storeOf W q).size = W.ground.store.size + q.cells.length := by unfold storeOf; rw [grown_size, put_size]

theorem storeOf_cell (q : Piece) (r : Nat) : (storeOf W q).cell? r = if r < W.ground.store.size then (put W.ground.store q.state).cell? r else q.cells[r - W.ground.store.size]? := by
  unfold storeOf; rw [grown_cell, put_size]

end

/-! ## Values in their places -/

theorem valueAt_add (vs passes : List Lang) (i : Nat) : valueAt vs passes (unknownsFrom + i) = vs[i]? := by
  unfold valueAt; rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem opaque_add {i n : Nat} (hi : i < n) (hn : n ≤ opaqueFrom) : opaqueFrom + i < unknownsFrom := by
  rw [← opaque_twice]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hi hn) _

theorem valueAt_passes (vs passes : List Lang) {i : Nat} (hi : i < opaqueFrom) : valueAt vs passes (opaqueFrom + i) = passes[i]? := by
  unfold valueAt
  rw [ite_eq_right (Nat.not_le.2 (opaque_add hi (Nat.le_refl _))), ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem valueAt_less (vs passes : List Lang) {r : Nat} (hr : r < opaqueFrom) : valueAt vs passes r = none := by
  unfold valueAt
  rw [ite_eq_right (Nat.not_le.2 (Nat.lt_of_lt_of_le hr opaque_less)), ite_eq_right (Nat.not_le.2 hr)]

theorem shapeAt_add (shapes : List Shape) (passes i : Nat) : shapeAt shapes passes (unknownsFrom + i) = shapes[i]? := by
  unfold shapeAt; rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem shapeAt_passes (shapes : List Shape) {passes i : Nat} (hi : i < passes) (hp : passes ≤ opaqueFrom) : shapeAt shapes passes (opaqueFrom + i) = some .any := by
  unfold shapeAt
  rw [ite_eq_right (Nat.not_le.2 (opaque_add hi hp)), ite_eq_left ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact hi⟩]

theorem shapeAt_less (shapes : List Shape) (passes : Nat) {r : Nat} (hr : r < opaqueFrom) : shapeAt shapes passes r = none := by
  unfold shapeAt
  rw [ite_eq_right (Nat.not_le.2 (Nat.lt_of_lt_of_le hr opaque_less)), ite_eq_right fun h => Nat.not_le.2 hr h.1]

/-- Nothing is known where there is no value, and the other way round. -/
theorem shapeAt_none {vs passes : List Lang} {shapes : List Shape} {n r : Nat} (e : vs.length = shapes.length) (e' : passes.length = n) : valueAt vs passes r = none ↔ shapeAt shapes n r = none := by
  unfold valueAt shapeAt
  by_cases h₁ : unknownsFrom ≤ r
  · rw [ite_eq_left h₁, ite_eq_left h₁, List.getElem?_eq_none_iff, List.getElem?_eq_none_iff, e]
  · rw [ite_eq_right h₁, ite_eq_right h₁]
    by_cases h₂ : opaqueFrom ≤ r
    · rw [ite_eq_left h₂, List.getElem?_eq_none_iff, e']
      by_cases h₃ : r - opaqueFrom < n
      · rw [ite_eq_left ⟨h₂, h₃⟩]; exact ⟨fun h => absurd h₃ (Nat.not_lt.2 h), fun h => by cases h⟩
      · rw [ite_eq_right fun h => h₃ h.2]; exact ⟨fun _ => rfl, fun _ => Nat.not_lt.1 h₃⟩
    · rw [ite_eq_right h₂, ite_eq_right fun h => h₂ h.1]; exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem shapeAt_known {shapes : List Shape} {n r : Nat} {sh : Shape} (h : shapeAt shapes n r = some sh) :
    (∃ i, r = unknownsFrom + i ∧ shapes[i]? = some sh) ∨ (∃ i, r = opaqueFrom + i ∧ i < n ∧ sh = .any) := by
  unfold shapeAt at h
  split at h
  · next le => exact .inl ⟨r - unknownsFrom, (Nat.add_sub_cancel' le).symm, h⟩
  · split at h
    · next c => cases h; exact .inr ⟨r - opaqueFrom, (Nat.add_sub_cancel' c.1).symm, c.2, rfl⟩
    · cases h

theorem shapeAt_where {shapes : List Shape} {n r : Nat} (h : (shapeAt shapes n r).isSome = true) :
    (unknownsFrom ≤ r ∧ r < unknownsFrom + shapes.length) ∨ (opaqueFrom ≤ r ∧ r < opaqueFrom + n) := by
  obtain ⟨sh, h⟩ := Option.isSome_iff_exists.1 h
  rcases shapeAt_known h with ⟨i, rfl, hi⟩ | ⟨i, rfl, hi, _⟩
  · exact .inl ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 hi).1 _⟩
  · exact .inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩

theorem shapeAt_values {shapes : List Shape} {n : Nat} (hn : n ≤ opaqueFrom) {r : Nat} (h₁ : opaqueFrom ≤ r) (h₂ : r < opaqueFrom + n) : (shapeAt shapes n r).isSome = true := by
  obtain ⟨i, rfl⟩ : ∃ i, r = opaqueFrom + i := ⟨r - opaqueFrom, (Nat.add_sub_cancel' h₁).symm⟩
  rw [shapeAt_passes shapes (Nat.lt_of_add_lt_add_left h₂) hn]; rfl

/-- Values have the shapes that are known of them, when nothing is known but that they are values. -/
theorem valueAt_any {vs passes : List Lang} {k n : Nat} (e : vs.length = k) (e' : passes.length = n) {r : Nat} {sh : Shape} (hn : n ≤ opaqueFrom) (h : shapeAt (List.replicate k .any) n r = some sh) :
    ∃ v, valueAt vs passes r = some v ∧ sh = .any := by
  rcases shapeAt_known h with ⟨i, rfl, hi⟩ | ⟨i, rfl, hi, rfl⟩
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    rw [List.length_replicate] at lt
    exact ⟨vs[i]'(by omega), by rw [valueAt_add]; exact List.getElem?_eq_getElem _, List.getElem_replicate _⟩
  · exact ⟨passes[i]'(by omega), by rw [valueAt_passes _ _ (Nat.lt_of_lt_of_le hi hn)]; exact List.getElem?_eq_getElem _, rfl⟩

/-! ## From its place to the one of its caller -/

section
variable {p : Profile} {answers : Answers}

section
variable {m size : Nat} {cells : List Nat} (ap : areApart m size cells = true) (args passes : List Lang) (hidden : List (Val sorts))

theorem enters_ground {r : Nat} (hr : r < m) : (enters ap args passes hidden).addr r = r := ite_eq_left hr

theorem enters_own {j t : Nat} (ht : cells[j]? = some t) : (enters ap args passes hidden).addr (m + j) = t := by
  show moreAddr (fun r => r) m size cells (m + j) = t
  unfold moreAddr
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ht]

theorem enters_later (k : Nat) : (enters ap args passes hidden).addr (m + cells.length + k) = size + k := by
  show moreAddr (fun r => r) m size cells (m + cells.length + k) = size + k
  unfold moreAddr
  rw [ite_eq_right (by omega), show m + cells.length + k - m = cells.length + k by omega, List.getElem?_eq_none (by omega)]
  show size + (cells.length + k - cells.length) = _
  omega

theorem enters_unknown (i : Nat) : (enters ap args passes hidden).unknown (unknownsFrom + i) = args[i]? := valueAt_add _ _ _

theorem enters_low {r : Nat} (hr : r < opaqueFrom) : (enters ap args passes hidden).unknown r = none := valueAt_less _ _ hr

/-- On the ground nothing is elsewhere. -/
theorem enters_same (le : m ≤ opaqueFrom) : Agree (Knowledge.nothing (S := sorts)) m .same (enters ap args passes hidden) := by
  refine ⟨fun r hr => (enters_ground ap args passes hidden hr).symm, fun r hr => ?_, fun r hr => (by cases hr), fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  have lt : r < m := hr.resolve_left (by exact Bool.noConfusion)
  rw [Filling.same.val_sym rfl, (enters ap args passes hidden).val_sym (r := r) (enters_low ap args passes hidden (Nat.lt_of_lt_of_le lt le)), enters_ground ap args passes hidden lt]; rfl

end

section
variable {W : World p answers} {B : Filling sorts} {q : Piece} {Own : Nat → Prop} {Φ : Heap} {first : Store} {n : Nat} {s : Sit} {env : List Data} {F : Filling sorts} {d : Config (withAnswers p answers) nobody}

/-- The store where a piece begins is that of its caller, with the caller's values in the place of the unknowns, and more beside it. -/
theorem enters_filled {σ : Store} {cells : List Nat} (ap : areApart W.ground.store.size σ.size cells = true) {args passes : List Lang} {hidden : List (Val sorts)} (le : W.ground.store.size ≤ opaqueFrom)
    (h : cellsFit W q (enters ap args passes hidden) cells σ = true) : Filled (enters ap args passes hidden) (storeOf W q) σ ∧ ∀ r : Nat, r < W.ground.store.size → (∀ c ∈ q.state, c.1 ≠ r) → σ.cell? r = W.ground.store.cell? r := by
  simp only [cellsFit, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨hc, len⟩, each⟩, states⟩ := h
  obtain ⟨-, old, -⟩ := changed_spec hc
  have later (k : Nat) : (enters ap args passes hidden).addr ((storeOf W q).size + k) = σ.size + k := by rw [storeOf_size, ← len]; exact enters_later ap args passes hidden k
  have same (r : Nat) (hr : r < W.ground.store.size) (no : ∀ c ∈ q.state, c.1 ≠ r) : σ.cell? r = W.ground.store.cell? r :=
    (old r hr).resolve_right fun good => by
      rcases Bool.or_eq_true_iff.1 good with le | st
      · exact absurd hr (Nat.not_lt.2 (Nat.ble_eq.mp le))
      · obtain ⟨c, hc, e⟩ := List.any_eq_true.1 st; exact no c hc (Nat.beq_eq.mp e)
  refine ⟨⟨later, fun _ => rfl, fun (r : Nat) => ?_⟩, same⟩
  by_cases hr : r < W.ground.store.size
  · by_cases st : ∃ c ∈ q.state, c.1 = r
    · obtain ⟨c, hc, rfl⟩ := st
      have := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 states c hc)).2
      rw [enters_ground ap args passes hidden hr]
      exact atFits_spec (fun _ => rfl) this
    · have no : ∀ c ∈ q.state, c.1 ≠ r := fun c hc e => st ⟨c, hc, e⟩
      rw [storeOf_cell, ite_eq_left hr, put_other no, enters_ground ap args passes hidden hr, same r hr no]
      cases hg : W.ground.store.cell? r with
      | none => exact .none
      | some c =>
        refine .some ((CellFilled.same r c).agree (enters_same ap args passes hidden le) (fun p _ => by cases p.1 <;> rfl) ?_)
        exact withinStore_spec W.ground.closed hg
  · obtain ⟨j, rfl⟩ : ∃ j, r = W.ground.store.size + j := ⟨r - W.ground.store.size, by omega⟩
    rw [storeOf_cell, ite_eq_right hr, Nat.add_sub_cancel_left]
    cases hq : q.cells[j]? with
    | some c =>
      have lt := (List.getElem?_eq_some_iff.1 hq).1
      have := List.all_eq_true.1 each j (List.mem_range.2 lt)
      rw [hq] at this
      cases ht : cells[j]? with
      | none => rw [ht] at this; cases this
      | some t =>
        rw [ht] at this
        rw [enters_own ap args passes hidden ht]
        exact atFits_spec (fun _ => rfl) this
    | none =>
      have le := List.getElem?_eq_none_iff.1 hq
      obtain ⟨k, rfl⟩ : ∃ k, j = cells.length + k := ⟨j - cells.length, by omega⟩
      rw [← Nat.add_assoc, enters_later, show σ.cell? (σ.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _)]
      exact .none

theorem onto_map {M : Model} (F : Filling M.toSorts) (to : Nat) (below : List (Frame M.toSorts)) : ∀ fs : List (Frame M.toSorts), (onto to below fs).map F.frame = onto to (below.map F.frame) (fs.map F.frame)
  | [] => rfl
  | .alg a pc L d :: fs | .resumed c d :: fs => by
    have ih := onto_map F to below fs
    cases fs with
    | nil => rfl
    | cons f fs => simp only [onto, List.map_cons] at ih ⊢; rw [ih]; rfl

/-- The filling for a piece that is called: from its place to the one of the caller, and from there to the real run. Of the cells that are there when it begins only those of `mine` can change. -/
def inner (F S : Filling sorts) (size : Nat) (mine : List Nat) : Filling sorts where
  addr := (F.comp S).addr
  shared := (F.comp S).shared
  addr_inj := (F.comp S).addr_inj
  stays r := Nat.blt r size && !mine.contains r
  unknown r := (S.unknown r).map F.lang
  marks := (F.comp S).marks

theorem knownAt_closed (shapes : List Shape) (passes : Nat) (mine : List Nat) (n size : Nat) : Knowledge.Closed (M := withAnswers p answers) (knownAt shapes passes mine n size) := fun _ _ _ h => by cases h

theorem atFrom_none {α β : Type} {k r : Nat} {xs : List α} {ys : List β} (e : xs.length = ys.length) (h : atFrom k xs r = none) : atFrom k ys r = none := by
  unfold atFrom at h ⊢
  split at h
  · next le => rw [ite_eq_left le]; rw [List.getElem?_eq_none_iff] at h ⊢; omega
  · next nl => rw [ite_eq_right nl]

/-- What it means that the piece `e` begins at a place of its caller `q`. -/
structure Begins (W : World p answers) (q e : Piece) (c : Call) (s : Sit) (S : Filling sorts) (rest : List (Frame sorts)) : Prop where
  apart : areApart W.ground.store.size s.store.size c.cells = true
  is : S = enters apart (c.args.map Made.value) c.passes c.hidden
  frames : s.frames.take e.frames.length = onto (M := withAnswers p answers) (returnsTo (M := withAnswers p answers) (s.frames.take e.frames.length) 0) [] (e.frames.map S.frame)
  context : s.context.take e.context.length = e.context.map S.addr
  deep : s.context.length = e.context.length + c.depth
  size : c.args.length = e.vars
  fits : cellsFit W e S c.cells s.store = true
  alone : ∀ r ∈ c.cells, s.K.shares r = false
  kept : ∀ r ∈ c.cells, r ∉ madeCells c.args
  free : ∀ r ∈ e.mine, s.K.fixes (S.addr r) = false
  passes : c.passes.length = e.passes
  closed : ∀ v ∈ c.passes, s.K.within s.store.size v.val = true
  things : thingsFit q e c s.things = true
  rest : rest = s.frames.drop e.frames.length

theorem begins_spec {e : Piece} {c : Call} {S : Filling sorts} {rest : List (Frame sorts)} (h : beginsAt W q e c s = some (S, rest)) : Begins W q e c s S rest := by
  unfold beginsAt at h
  split at h
  case isFalse => cases h
  next ap =>
  dsimp only at h
  split at h
  case h_2 => cases h
  next good =>
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, List.all_eq_true, Bool.not_eq_true'] at good
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨frames, context⟩, deep⟩, len⟩, fits⟩, alone⟩, free⟩, passes⟩, closed⟩, things⟩ := good
  exact ⟨ap, rfl, frames, context, deep, len, fits, fun r hr => (alone r hr).1, fun r hr hg => by
    have := (alone r hr).2; rw [← Bool.not_eq_true] at this; exact this (List.contains_iff_mem.2 hg), free, passes, closed, things, rfl⟩

/-- What it means that the things of a piece are those of its caller. -/
theorem Begins.thing {e : Piece} {c : Call} {S : Filling sorts} {rest : List (Frame sorts)} (h : Begins W q e c s S rest) {i : Nat} {t : Thing} (ht : e.things[i]? = some t) :
    ∃ (j : Nat) (t' : Thing) (v w : Lang) (k : Nat), c.things[i]? = some j ∧ s.things[j]? = some t' ∧ c.passes[t.value]? = some v ∧ v.val = .sym (opaqueFrom + t'.value) ∧ t.kind = t'.kind ∧
      t.content = .sym (unknownsFrom + k) ∧ c.args[k]? = some (.val w) ∧ w.val = t'.content ∧ ((∃ l ∈ e.leaves, l.1 = i) → q.mayChange j = true) := by
  have hi := (List.getElem?_eq_some_iff.1 ht).1
  have fits := h.things
  simp only [thingsFit, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range] at fits
  have one := fits.2 i hi
  rw [ht] at one
  cases hj : c.things[i]? with
  | none => rw [hj] at one; cases one
  | some j =>
    rw [hj] at one
    dsimp only at one
    cases ht' : s.things[j]? with
    | none => rw [ht'] at one; cases one
    | some t' =>
      rw [ht'] at one
      simp only [sameThing, Bool.and_eq_true] at one
      obtain ⟨⟨⟨hv, hk⟩, hc⟩, hm⟩ := one
      split at hv
      case h_2 => cases hv
      next v hv' =>
      split at hc
      case h_2 => cases hc
      next r hr =>
      obtain ⟨le, hc⟩ := Bool.and_eq_true_iff.1 hc
      split at hc
      case h_2 => cases hc
      next w hw =>
      refine ⟨j, t', v, w, r - unknownsFrom, rfl, ht', hv', of_decide_eq_true hv, Nat.beq_eq.mp hk, ?_, hw, of_decide_eq_true hc, fun ⟨l, hl, el⟩ => ?_⟩
      · rw [hr, Nat.add_sub_cancel' (Nat.ble_eq.mp le)]
      · rcases Bool.or_eq_true_iff.1 hm with no | yes
        · have any : (e.leaves.any fun l => Nat.beq l.1 i) = true := List.any_eq_true.2 ⟨l, hl, Nat.beq_eq.mpr el⟩
          rw [any] at no; cases no
        · exact yes

theorem Begins.nodup {e : Piece} {c : Call} {S : Filling sorts} {rest : List (Frame sorts)} (h : Begins W q e c s S rest) : c.things.Nodup ∧ c.things.length = e.things.length := by
  have fits := h.things
  simp only [thingsFit, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at fits
  exact ⟨fits.1.2, fits.1.1⟩

/-- The cells of a piece are alone where its caller has them, and aren't among the things that it gets. -/
theorem Begins.lone (h : At W B q Own first n Φ s env F d) {e : Piece} {c : Call} {S : Filling sorts} {below : List (Frame sorts)} (hb : Begins W q e c s S below)
    (above_ : ∀ r ∈ madeCells c.args, n ≤ r ∧ r < s.store.size) (le : W.ground.store.size ≤ opaqueFrom) :
    Filled S (storeOf W e) s.store ∧ ∀ r : Nat, F.shared (S.addr r) = false ∧ (S.addr r : Nat) ∉ madeCells c.args := by
  obtain ⟨ap, is, -, -, -, -, fits, alone, kept, -, -, -, -, -⟩ := hb
  subst is
  have hS := (enters_filled ap le fits).1
  have cellsLen : c.cells.length = e.cells.length := by
    simp only [cellsFit, Bool.and_eq_true, Nat.beq_eq] at fits; exact fits.1.1.2
  refine ⟨hS, fun (r : Nat) => ?_⟩
  rcases Nat.lt_or_ge r (storeOf W e).size with lt | ge
  · by_cases hg : r < W.ground.store.size
    · rw [enters_ground ap _ _ _ hg]
      exact ⟨h.solid r hg, fun hm => by have := (above_ r hm).1; have := h.above; omega⟩
    · obtain ⟨j, rfl⟩ : ∃ j, r = W.ground.store.size + j := ⟨r - W.ground.store.size, by omega⟩
      have lt : j < c.cells.length := by rw [cellsLen]; rw [storeOf_size] at lt; omega
      rw [enters_own ap _ _ _ (List.getElem?_eq_getElem lt)]
      exact ⟨h.knows.alone (alone _ (List.getElem_mem lt)), kept _ (List.getElem_mem lt)⟩
  · obtain ⟨k, rfl⟩ : ∃ k, r = (storeOf W e).size + k := ⟨r - (storeOf W e).size, by omega⟩
    rw [show (enters ap _ c.passes c.hidden).addr ((storeOf W e).size + k) = s.store.size + k from hS.next k]
    exact ⟨F.shared_of_fixed (h.under.store.alone k), fun hm => by have := (above_ _ hm).2; omega⟩

theorem nodup_inj {α : Type} {xs : List α} (h : xs.Nodup) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (e : xs[i] = xs[j]) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact absurd e (List.pairwise_iff_getElem.1 h i j hi hj lt)
  · exact eq
  · exact absurd e.symm (List.pairwise_iff_getElem.1 h j i hj hi gt)

theorem madeData_get {env : List Data} : ∀ {xs : List Made} {ds : List Data}, madeData env xs = some ds → ∀ {i : Nat} {x : Made}, xs[i]? = some x → ∃ e, ds[i]? = some e ∧ x.data env = some e
  | [], _, _, _, _, hx => by cases hx
  | x :: xs, ds, h, i, y, hy => by
    unfold madeData at h
    split at h
    case h_2 => cases h
    next e es he hes =>
    cases h
    cases i with
    | zero => cases hy; exact ⟨e, rfl, he⟩
    | succ i => exact madeData_get hes hy

/-- The cells that a piece may change because they are those of the things that it gets, where its caller has thing `k` in the cells `A k`. -/
def ownOf (e : Piece) (c : Call) (A : Nat → List Nat) (t : Nat) : Prop := ∃ l ∈ e.leaves, ∃ k, c.things[l.1]? = some k ∧ t ∈ A k

/-- spec 031 DEC-4: where the run with unknowns calls a piece, the real run is at the place where that one begins. The things that the piece gets are data from then on. -/
theorem At.entered (h : At W B q Own first n Φ s env F d) (hw : Whole W.agent s) (agent : W.agent < W.ground.store.size) (proto : W.protos.isIn W.ground.store.size = true) {e : Piece} {c : Call}
    {S : Filling sorts} {below : List (Frame sorts)} (hb : Begins W q e c s S below) (there : madeThere W s.K s.store n c.args = true) {ds : List Data} (hd : madeData env c.args = some ds)
    (he : Whole W.agent (e.sit W)) (within : ∀ r ∈ e.mine, r < (storeOf W e).size) {A : Nat → List Nat} (placed : Placed W B F Φ d.store env s.store.size s.things A) :
    At W B e (ownOf e c A) d.store (storeOf W e).size (heapWith F (madeCells c.args) d.store Φ) (e.sit W) ds (inner F S (storeOf W e).size e.mine)
        ⟨e.frames.map (inner F S (storeOf W e).size e.mine).frame, e.context.map fun r => F.addr (S.addr r), d.agent, d.store, (), 0⟩ ∧
      (s.frames.take e.frames.length).map F.frame =
        onto (M := withAnswers p answers) (returnsTo (M := withAnswers p answers) (s.frames.take e.frames.length) 0) [] (e.frames.map (inner F S (storeOf W e).size e.mine).frame) ∧
      (s.context.take e.context.length).map F.addr = e.context.map fun r => F.addr (S.addr r) := by
  have size : W.ground.store.size ≤ s.store.size := Nat.le_trans h.above h.size
  have le : W.ground.store.size ≤ opaqueFrom := Nat.le_trans size hw.size
  have above_ := all_above there
  obtain ⟨hS, lone⟩ := hb.lone h (fun r hr => ⟨(above_ r hr).1, (above_ r hr).2.1⟩) le
  have thing := @Begins.thing _ _ _ _ _ _ _ _ _ hb
  obtain ⟨nodup, thingsLen⟩ := hb.nodup
  obtain ⟨ap, is, frames, context, deep, len, fits, alone, kept, free, passes, closed, -, -⟩ := hb
  subst is
  let gone := madeCells c.args
  let args := c.args.map Made.value
  let S := enters ap args c.passes c.hidden
  let n' := (storeOf W e).size
  have inside_ (r : Nat) (hr : r < n') : (S.addr r : Nat) < s.store.size := hS.addr_lt hr
  have unknown_low (r : Nat) (hr : r < opaqueFrom) : F.unknown r = none := h.unknown_less hr
  let F' := inner F S n' e.mine
  have sh (r : Nat) : F'.shared r = false := by
    show (S.shared r || F.shared (S.addr r)) = false
    rw [(lone r).1]; rfl
  have argsLen : args.length = e.vars := by rw [List.length_map]; exact len
  have most : e.passes ≤ opaqueFrom := he.passes
  have shapes (r : Nat) : (e.sit W).K.shape r = shapeAt (List.replicate e.vars Shape.any) e.passes r := rfl
  have unk (r : Nat) : F'.unknown r = (valueAt args c.passes r).map F.lang := rfl
  have none_iff (r : Nat) : valueAt args c.passes r = none ↔ shapeAt (List.replicate e.vars Shape.any) e.passes r = none := shapeAt_none (by rw [List.length_replicate]; exact argsLen) passes
  have hA : Agree (e.sit W).K n' (F.comp S) F' := by
    refine ⟨fun _ _ => rfl, fun r hr => ?_, fun _ _ => rfl, fun r t ht => ?_, fun r hr => ?_⟩
    · have same : (F.comp S).unknown r = F'.unknown r := by
        cases hu : S.unknown r with
        | some w => simp only [Filling.comp, F', inner, hu]; rfl
        | none =>
          simp only [Filling.comp, F', inner, hu]
          refine unknown_low _ ?_
          rcases hr with hr | hr
          · rw [shapes, (none_iff r).1 hu] at hr; cases hr
          · exact Nat.lt_of_lt_of_le (inside_ r hr) hw.size
      cases hv : F'.unknown r with
      | some w => rw [(F.comp S).val_sym_unknown (same.trans hv), F'.val_sym_unknown hv]
      | none => rw [(F.comp S).val_sym (same.trans hv), F'.val_sym hv]; rfl
    · have : (false || F.unsaid (S.addr r) t) = true := ht
      rw [h.unsaid] at this; cases this
    · have : (false || F.secret (S.addr r)) = true := hr
      rw [h.secret] at this; cases this
  have fixed (r : Nat) : F'.fixed r = (Nat.blt r n' && !e.mine.contains r) := by
    show (F'.shared r || _) = _
    rw [sh r]; rfl
  have stays_later (k : Nat) : F'.fixed (n' + k) = false := by
    rw [fixed, show Nat.blt (n' + k) n' = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega]; rfl
  have filled : Filled F' (storeOf W e) d.store := (hS.comp h.under.store).agree hA rfl (fun r hr => by rw [sh r] at hr; cases hr) stays_later he.store
  have addr (r : Nat) (hr : r < W.ground.store.size) : F'.addr r = F.addr r := congrArg F.addr (enters_ground ap _ _ _ hr)
  obtain ⟨dsSize, each⟩ := h.all_made proto there hd (gone := gone) fun _ hr => hr
  have dsLen : ds.length = e.vars := by rw [dsSize, ← argsLen, List.length_map]
  refine ⟨?_, ?_, ?_⟩
  · exact {
      knows := {
        known := fun r hr => by rw [unk, (none_iff r).2 hr]; rfl
        has := fun r sh' hr => by
          obtain ⟨v, hv, rfl⟩ := valueAt_any argsLen passes most hr
          exact ⟨_, by rw [unk, hv]; rfl, .any _ (LanguageValue.isLanguageValue _)⟩
        made := fun _ _ _ _ hm => by cases hm
        shared := fun r hr => by rw [sh r] at hr; cases hr
        stays := fun (r : Nat) hr => by
          have hr : (Nat.blt r n' && !e.mine.contains r) = true := hr
          show (_ || (Nat.blt r n' && !e.mine.contains r)) = true
          rw [hr, Bool.or_true] }
      closed := knownAt_closed _ _ _ _ _
      both := rfl
      unsaid := fun _ _ => rfl
      secret := fun _ => rfl
      under := ⟨rfl, rfl, h.under.agent.trans (addr _ agent).symm, filled, trivial⟩
      bigger := Nat.le_refl _
      rest := fun _ _ _ _ => rfl
      within
      low := fun r hr => filled.low.low r hr
      stays := fun r hr hm => by rw [fixed, Nat.blt_eq.mpr hr, show e.mine.contains r = false by rw [← Bool.not_eq_true]; exact fun hc => hm (List.contains_iff_mem.1 hc)]; rfl
      high := fun r hr _ => filled.low.high r hr
      owned := fun r hr fixed_ => by
        obtain ⟨k, rfl⟩ : ∃ k, r = n' + k := ⟨r - n', by omega⟩
        rw [stays_later k] at fixed_; cases fixed_
      size := Nat.le_refl _
      above := by rw [storeOf_size]; exact Nat.le_add_right _ _
      ground := by
        refine ⟨fun r hr => (h.ground.addr r hr).trans (addr r hr).symm, fun r hr => ?_, fun r hr => (by cases hr), fun r t ht => (by have := h.ground.unsaid r t ht; rw [h.unsaid] at this; cases this),
          fun r hr => (by have := h.ground.secret r hr; rw [h.secret] at this; cases this)⟩
        have lt : r < W.ground.store.size := hr.resolve_left (by exact Bool.noConfusion)
        have small : r < opaqueFrom := Nat.lt_of_lt_of_le lt le
        rw [h.ground.sym r (.inr lt), F.val_sym (unknown_low r small), F'.val_sym (r := r) (by rw [unk, valueAt_less _ _ small]; rfl), addr r lt]
      stands := fun i e' he' => by
        refine ⟨fun _ => ?_, fun hk => by cases hk⟩
        have lt := (List.getElem?_eq_some_iff.1 he').1
        have ha := List.getElem?_eq_getElem (l := c.args) (show i < c.args.length by omega)
        have := each i e' _ he' ha
        rw [F'.val_sym_unknown (w := F.lang (c.args[i]'(by omega)).value) (by rw [unk, valueAt_add, List.getElem?_map, ha]; rfl)]
        exact this
      next := by show unknownsFrom + e.vars = _; rw [dsLen]
      known := fun r hr => by
        have := shapeAt_where hr
        rw [List.length_replicate] at this; exact this
      marks := fun r hr => by cases hr
      solid := fun r _ => sh r
      heap := h.heapWith_there gone
      apart := fun r _ => by
        show heapWith F gone d.store Φ (F.addr (S.addr r)) = none
        have no : gone.any (fun x => Nat.beq (F.addr x) (F.addr (S.addr r))) = false := by
          rw [← Bool.not_eq_true, List.any_eq_true]
          rintro ⟨x, hx, e⟩
          exact (lone r).2 (by rw [← show (x : Nat) = S.addr r from F.addr_alone (lone r).1 (Nat.beq_eq.mp e)]; exact hx)
        unfold heapWith
        rw [no]
        exact h.apart _ (lone r).1
      bare := h.bare
      passes := Nat.le_refl _
      most
      count := Nat.le_refl _
      values := fun r h₁ h₂ => shapeAt_values most h₁ h₂
      known_thing := fun {i t} ht => by
        obtain ⟨j, t', v, w, k, _, _, hv, _⟩ := thing ht
        have := (List.getElem?_eq_some_iff.1 hv).1
        rw [passes] at this; exact this
      things := by
        -- each thing is one of the caller
        have from_ {i : Nat} (hi : i < e.things.length) : ∃ j, c.things[i]? = some j ∧ j < s.things.length := by
          obtain ⟨j, t', _, _, _, hj, ht', _⟩ := thing (List.getElem?_eq_getElem hi)
          exact ⟨j, hj, (List.getElem?_eq_some_iff.1 ht').1⟩
        let A' (i : Nat) : List Nat := match c.things[i]? with | some j => A j | none => []
        have at_ {i j : Nat} (hj : c.things[i]? = some j) : A' i = A j := by show (match c.things[i]? with | some j => A j | none => []) = _; rw [hj]
        refine ⟨A', ⟨fun i t ht => ?_, fun i hi a ha => ?_, fun i hi a ha => ?_, fun i hi a ha r hr => ?_, fun i j hi hj ne a ha hb => ?_⟩, fun i hi may a ha => ?_⟩
        · obtain ⟨j, t', v, w, k, hj, ht', hv, hv', hkind, hc, hw', hw'', -⟩ := thing ht
          obtain ⟨kd, es, hk, hd', holds⟩ := placed.holds j t' ht'
          have small : t.value < opaqueFrom := Nat.lt_of_lt_of_le (by have := (List.getElem?_eq_some_iff.1 hv).1; rw [passes] at this; exact this) most
          obtain ⟨x, hx, hx'⟩ := madeData_get hd hw'
          refine ⟨kd, es, by rw [hkind]; exact hk, ⟨k, hc, ?_⟩, ?_⟩
          · obtain ⟨m, hc', hm⟩ := hd'
            rw [hx, ← hx']
            show dataOf env w.val = _
            rw [hw'', hc', dataOf_unknown]; exact hm
          · have value : F'.val (.sym (opaqueFrom + t.value)) = F.val (.sym (opaqueFrom + t'.value)) := by
              rw [F'.val_sym_unknown (r := opaqueFrom + t.value) (w := F.lang v) (by rw [unk, valueAt_passes _ _ small, hv]; rfl)]
              show F.val v.val = _
              rw [hv']
            rw [value, at_ hj]
            exact kd.same (h.heapWith_more gone) (fun _ _ => rfl) holds
        · obtain ⟨j, hj, lt⟩ := from_ hi
          rw [at_ hj] at ha; exact placed.there j lt a ha
        · obtain ⟨j, hj, lt⟩ := from_ hi
          rw [at_ hj] at ha
          unfold heapWith
          split
          · next hg =>
            obtain ⟨x, hx, e⟩ := List.any_eq_true.1 hg
            exact absurd (Nat.beq_eq.mp e) (placed.small j lt a ha x (above_ x hx).2.1)
          · exact placed.data j lt a ha
        · obtain ⟨j, hj, lt⟩ := from_ hi
          rw [at_ hj] at ha; exact placed.small j lt a ha _ (inside_ r hr)
        · obtain ⟨k, hk, lt⟩ := from_ hi
          obtain ⟨l, hl, lt'⟩ := from_ hj
          rw [at_ hk] at ha; rw [at_ hl] at hb
          refine placed.once k l lt lt' (fun e => ne ?_) a ha hb
          obtain ⟨h₁, h₂⟩ := List.getElem?_eq_some_iff.1 hk
          obtain ⟨h₃, h₄⟩ := List.getElem?_eq_some_iff.1 hl
          exact nodup_inj nodup h₁ h₃ (h₂.trans (e.trans h₄.symm))
        · refine .inl ?_
          obtain ⟨j, hj, lt⟩ := from_ hi
          rcases Bool.or_eq_true_iff.1 may with no | yes
          · exact absurd hi (Nat.not_lt.2 (Nat.ble_eq.mp no))
          · obtain ⟨l, hl, el⟩ := List.any_eq_true.1 yes
            exact ⟨l, hl, j, by rw [Nat.beq_eq.mp el]; exact hj, by rw [← at_ hj]; exact ha⟩ }
  · have own : s.frames.take e.frames.length = onto (M := withAnswers p answers) (returnsTo (M := withAnswers p answers) (s.frames.take e.frames.length) 0) [] (e.frames.map S.frame) := frames
    refine (congrArg (List.map F.frame) own).trans ?_
    refine (onto_map (M := withAnswers p answers) F _ [] (e.frames.map S.frame)).trans ?_
    have both : (e.frames.map S.frame).map F.frame = e.frames.map F'.frame := by
      have step : e.frames.map (F.comp S).frame = e.frames.map F'.frame := hA.frames he.frames
      rw [List.map_map]
      exact (List.map_congr_left fun f _ => (Filling.comp_frame F S f).symm).trans step
    exact congrArg (onto (M := withAnswers p answers) _ []) both
  · rw [context, List.map_map]; rfl

end

end

end Facts.Pieces
