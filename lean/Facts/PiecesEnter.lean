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

/-! ## From its place to the one of its caller -/

section
variable {p : Profile} {answers : Answers}

section
variable {m size : Nat} {cells : List Nat} (ap : areApart m size cells = true) (args : List Lang) (hidden : List (Val sorts))

theorem enters_ground {r : Nat} (hr : r < m) : (enters ap args hidden).addr r = r := ite_eq_left hr

theorem enters_own {j t : Nat} (ht : cells[j]? = some t) : (enters ap args hidden).addr (m + j) = t := by
  show moreAddr (fun r => r) m size cells (m + j) = t
  unfold moreAddr
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ht]

theorem enters_later (k : Nat) : (enters ap args hidden).addr (m + cells.length + k) = size + k := by
  show moreAddr (fun r => r) m size cells (m + cells.length + k) = size + k
  unfold moreAddr
  rw [ite_eq_right (by omega), show m + cells.length + k - m = cells.length + k by omega, List.getElem?_eq_none (by omega)]
  show size + (cells.length + k - cells.length) = _
  omega

theorem enters_unknown (i : Nat) : (enters ap args hidden).unknown (unknownsFrom + i) = args[i]? := atFrom_add _ _ _

theorem enters_low {r : Nat} (hr : r < unknownsFrom) : (enters ap args hidden).unknown r = none := atFrom_below hr

/-- On the ground nothing is elsewhere. -/
theorem enters_same (le : m ≤ unknownsFrom) : Agree (Knowledge.nothing (S := sorts)) m .same (enters ap args hidden) := by
  refine ⟨fun r hr => (enters_ground ap args hidden hr).symm, fun r hr => ?_, fun r hr => (by cases hr), fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  have lt : r < m := hr.resolve_left (by exact Bool.noConfusion)
  rw [Filling.same.val_sym rfl, (enters ap args hidden).val_sym (r := r) (enters_low ap args hidden (Nat.lt_of_lt_of_le lt le)), enters_ground ap args hidden lt]; rfl

end

section
variable {W : World p answers} {B : Filling sorts} {mine : List Nat} {Φ : Heap} {first : Store} {n : Nat} {s : Sit} {env : List Data} {F : Filling sorts} {d : Config (withAnswers p answers) nobody}

/-- The store where a piece begins is that of its caller, with the caller's values in the place of the unknowns, and more beside it. -/
theorem enters_filled {q : Piece} {σ : Store} {cells : List Nat} (ap : areApart W.ground.store.size σ.size cells = true) {args : List Lang} {hidden : List (Val sorts)} (le : W.ground.store.size ≤ unknownsFrom)
    (h : cellsFit W q (enters ap args hidden) cells σ = true) : Filled (enters ap args hidden) (storeOf W q) σ ∧ ∀ r : Nat, r < W.ground.store.size → (∀ c ∈ q.state, c.1 ≠ r) → σ.cell? r = W.ground.store.cell? r := by
  simp only [cellsFit, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨hc, len⟩, each⟩, states⟩ := h
  obtain ⟨-, old, -⟩ := changed_spec hc
  have later (k : Nat) : (enters ap args hidden).addr ((storeOf W q).size + k) = σ.size + k := by rw [storeOf_size, ← len]; exact enters_later ap args hidden k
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
      rw [enters_ground ap args hidden hr]
      exact atFits_spec (fun _ => rfl) this
    · have no : ∀ c ∈ q.state, c.1 ≠ r := fun c hc e => st ⟨c, hc, e⟩
      rw [storeOf_cell, ite_eq_left hr, put_other no, enters_ground ap args hidden hr, same r hr no]
      cases hg : W.ground.store.cell? r with
      | none => exact .none
      | some c =>
        refine .some ((CellFilled.same r c).agree (enters_same ap args hidden le) (fun p _ => by cases p.1 <;> rfl) ?_)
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
        rw [enters_own ap args hidden ht]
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

theorem knownAt_closed (shapes : List Shape) (mine : List Nat) (n size : Nat) : Knowledge.Closed (M := withAnswers p answers) (knownAt shapes mine n size) := fun _ _ _ h => by cases h

theorem atFrom_none {α β : Type} {k r : Nat} {xs : List α} {ys : List β} (e : xs.length = ys.length) (h : atFrom k xs r = none) : atFrom k ys r = none := by
  unfold atFrom at h ⊢
  split at h
  · next le => rw [ite_eq_left le]; rw [List.getElem?_eq_none_iff] at h ⊢; omega
  · next nl => rw [ite_eq_right nl]

/-- What it means that a piece begins at a place of its caller. -/
structure Begins (W : World p answers) (q : Piece) (args : List Lang) (depth : Nat) (cells : List Nat) (hidden : List (Val sorts)) (gone : List Nat) (s : Sit) (S : Filling sorts) (rest : List (Frame sorts)) : Prop where
  apart : areApart W.ground.store.size s.store.size cells = true
  is : S = enters apart args hidden
  frames : s.frames.take q.frames.length = onto (M := withAnswers p answers) (returnsTo (M := withAnswers p answers) (s.frames.take q.frames.length) 0) [] (q.frames.map S.frame)
  context : s.context.take q.context.length = q.context.map S.addr
  deep : s.context.length = q.context.length + depth
  size : args.length = q.vars
  fits : cellsFit W q S cells s.store = true
  alone : ∀ r ∈ cells, s.K.shares r = false
  kept : ∀ r ∈ cells, r ∉ gone
  free : ∀ r ∈ q.mine, s.K.fixes (S.addr r) = false
  rest : rest = s.frames.drop q.frames.length

theorem begins_spec {q : Piece} {args : List Lang} {depth : Nat} {cells : List Nat} {hidden : List (Val sorts)} {gone : List Nat} {S : Filling sorts} {rest : List (Frame sorts)}
    (h : beginsAt W q args depth cells hidden gone s = some (S, rest)) : Begins W q args depth cells hidden gone s S rest := by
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
  obtain ⟨⟨⟨⟨⟨⟨frames, context⟩, deep⟩, len⟩, fits⟩, alone⟩, free⟩ := good
  exact ⟨ap, rfl, frames, context, deep, len, fits, fun r hr => (alone r hr).1, fun r hr hg => by
    have := (alone r hr).2; rw [← Bool.not_eq_true] at this; exact this (List.contains_iff_mem.2 hg), free, rfl⟩

/-- The cells of a piece are alone where its caller has them, and aren't among the things that it gets. -/
theorem Begins.lone (h : At W B mine first n Φ s env F d) {q : Piece} {args : List Lang} {depth : Nat} {cells : List Nat} {hidden : List (Val sorts)} {gone : List Nat} {S : Filling sorts}
    {below : List (Frame sorts)} (hb : Begins W q args depth cells hidden gone s S below) (above_ : ∀ r ∈ gone, n ≤ r ∧ r < s.store.size) (le : W.ground.store.size ≤ unknownsFrom) :
    Filled S (storeOf W q) s.store ∧ ∀ r : Nat, F.shared (S.addr r) = false ∧ (S.addr r : Nat) ∉ gone := by
  obtain ⟨ap, is, -, -, -, -, fits, alone, kept, -, -⟩ := hb
  subst is
  have hS := (enters_filled ap le fits).1
  have cellsLen : cells.length = q.cells.length := by
    simp only [cellsFit, Bool.and_eq_true, Nat.beq_eq] at fits; exact fits.1.1.2
  refine ⟨hS, fun (r : Nat) => ?_⟩
  rcases Nat.lt_or_ge r (storeOf W q).size with lt | ge
  · by_cases hg : r < W.ground.store.size
    · rw [enters_ground ap _ hidden hg]
      exact ⟨h.solid r hg, fun hm => by have := (above_ r hm).1; have := h.above; omega⟩
    · obtain ⟨j, rfl⟩ : ∃ j, r = W.ground.store.size + j := ⟨r - W.ground.store.size, by omega⟩
      have lt : j < cells.length := by rw [cellsLen]; rw [storeOf_size] at lt; omega
      rw [enters_own ap _ hidden (List.getElem?_eq_getElem lt)]
      exact ⟨h.knows.alone (alone _ (List.getElem_mem lt)), kept _ (List.getElem_mem lt)⟩
  · obtain ⟨k, rfl⟩ : ∃ k, r = (storeOf W q).size + k := ⟨r - (storeOf W q).size, by omega⟩
    rw [show (enters ap args hidden).addr ((storeOf W q).size + k) = s.store.size + k from hS.next k]
    exact ⟨F.shared_of_fixed (h.under.store.alone k), fun hm => by have := (above_ _ hm).2; omega⟩

/-- spec 031 DEC-4: where the run with unknowns calls a piece, the real run is at the place where that one begins. The things that the piece gets are data from then on. -/
theorem At.entered (h : At W B mine first n Φ s env F d) (hw : Whole W.agent s) (agent : W.agent < W.ground.store.size) (proto : W.protos.isIn W.ground.store.size = true) {q : Piece} {args : List Made}
    {depth : Nat} {cells : List Nat} {hidden : List (Val sorts)} {S : Filling sorts} {below : List (Frame sorts)} (hb : Begins W q (args.map Made.value) depth cells hidden (madeCells args) s S below)
    (there : madeThere W s.K s.store n args = true) {ds : List Data} (hd : madeData env args = some ds) (he : Whole W.agent (q.sit W)) (within : ∀ r ∈ q.mine, r < (storeOf W q).size) :
    At W B q.mine d.store (storeOf W q).size (heapWith F (madeCells args) d.store Φ) (q.sit W) ds (inner F S (storeOf W q).size q.mine)
        ⟨q.frames.map (inner F S (storeOf W q).size q.mine).frame, q.context.map fun r => F.addr (S.addr r), d.agent, d.store, (), 0⟩ ∧
      (s.frames.take q.frames.length).map F.frame =
        onto (M := withAnswers p answers) (returnsTo (M := withAnswers p answers) (s.frames.take q.frames.length) 0) [] (q.frames.map (inner F S (storeOf W q).size q.mine).frame) ∧
      (s.context.take q.context.length).map F.addr = q.context.map fun r => F.addr (S.addr r) := by
  have size : W.ground.store.size ≤ s.store.size := Nat.le_trans h.above h.size
  have le : W.ground.store.size ≤ unknownsFrom := Nat.le_trans size hw.size
  have above_ := all_above there
  obtain ⟨hS, lone⟩ := hb.lone h (fun r hr => ⟨(above_ r hr).1, (above_ r hr).2.1⟩) le
  obtain ⟨ap, is, frames, context, deep, len, fits, alone, kept, free, -⟩ := hb
  subst is
  let gone := madeCells args
  let S := enters ap (args.map Made.value) hidden
  have cellsLen : cells.length = q.cells.length := by
    simp only [cellsFit, Bool.and_eq_true, Nat.beq_eq] at fits; exact fits.1.1.2
  let n' := (storeOf W q).size
  have nEq : n' = W.ground.store.size + q.cells.length := storeOf_size q
  -- where a cell of the piece is in the run of the caller
  have inside_ (r : Nat) (hr : r < n') : (S.addr r : Nat) < s.store.size := hS.addr_lt hr
  have later (k : Nat) : S.addr (n' + k) = s.store.size + k := hS.next k
  have unknown_low (r : Nat) (hr : r < unknownsFrom) : F.unknown r = none := h.knows.known r (by
    cases hs : s.K.shape r with
    | none => rfl
    | some => have := (h.known r (by rw [hs]; rfl)).1; omega)
  let F' := inner F S n' q.mine
  have sh (r : Nat) : F'.shared r = false := by
    show (S.shared r || F.shared (S.addr r)) = false
    rw [(lone r).1]; rfl
  have argsLen : (args.map Made.value).length = q.vars := len
  have shapes (r : Nat) : (q.sit W).K.shape r = atFrom unknownsFrom (List.replicate q.vars Shape.any) r := rfl
  have unk (r : Nat) : F'.unknown r = (atFrom unknownsFrom (args.map Made.value) r).map F.lang := rfl
  have hA : Agree (q.sit W).K n' (F.comp S) F' := by
    refine ⟨fun _ _ => rfl, fun r hr => ?_, fun _ _ => rfl, fun r t ht => ?_, fun r hr => ?_⟩
    · have same : (F.comp S).unknown r = F'.unknown r := by
        cases hu : S.unknown r with
        | some w => simp only [Filling.comp, F', inner, hu]; rfl
        | none =>
          simp only [Filling.comp, F', inner, hu]
          refine unknown_low _ ?_
          rcases hr with hr | hr
          · rw [shapes, atFrom_none (ys := List.replicate q.vars Shape.any) (by rw [List.length_replicate]; exact argsLen) hu] at hr; cases hr
          · exact Nat.lt_of_lt_of_le (inside_ r hr) hw.size
      cases hv : F'.unknown r with
      | some w => rw [(F.comp S).val_sym_unknown (same.trans hv), F'.val_sym_unknown hv]
      | none => rw [(F.comp S).val_sym (same.trans hv), F'.val_sym hv]; rfl
    · have : (false || F.unsaid (S.addr r) t) = true := ht
      rw [h.unsaid] at this; cases this
    · have : (false || F.secret (S.addr r)) = true := hr
      rw [h.secret] at this; cases this
  have fixed (r : Nat) : F'.fixed r = (Nat.blt r n' && !q.mine.contains r) := by
    show (F'.shared r || _) = _
    rw [sh r]; rfl
  have stays_later (k : Nat) : F'.fixed (n' + k) = false := by
    rw [fixed, show Nat.blt (n' + k) n' = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega]; rfl
  have filled : Filled F' (storeOf W q) d.store := (hS.comp h.under.store).agree hA rfl (fun r hr => by rw [sh r] at hr; cases hr) stays_later he.store
  have addr (r : Nat) (hr : r < W.ground.store.size) : F'.addr r = F.addr r := congrArg F.addr (enters_ground ap _ hidden hr)
  obtain ⟨dsSize, each⟩ := h.all_made proto there hd (gone := gone) fun _ hr => hr
  have dsLen : ds.length = q.vars := by rw [dsSize, ← argsLen, List.length_map]
  refine ⟨?_, ?_, ?_⟩
  · exact {
      knows := {
        known := fun r hr => by rw [unk, atFrom_none (by rw [List.length_replicate]; exact argsLen.symm) hr]; rfl
        has := fun r sh' hr => by
          rw [shapes] at hr
          obtain ⟨i, rfl, hi⟩ := atFrom_some hr
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
          rw [List.length_replicate] at hlt
          have ha := List.getElem?_eq_getElem (l := args.map Made.value) (show i < _ by rw [argsLen]; exact hlt)
          exact ⟨_, by rw [unk, atFrom_add, ha]; rfl, by rw [List.getElem_replicate]; exact .any _ (LanguageValue.isLanguageValue _)⟩
        made := fun _ _ _ _ hm => by cases hm
        shared := fun r hr => by rw [sh r] at hr; cases hr
        stays := fun (r : Nat) hr => by
          have hr : (Nat.blt r n' && !q.mine.contains r) = true := hr
          show (_ || (Nat.blt r n' && !q.mine.contains r)) = true
          rw [hr, Bool.or_true] }
      closed := knownAt_closed _ _ _ _
      both := rfl
      unsaid := fun _ _ => rfl
      secret := fun _ => rfl
      under := ⟨rfl, rfl, h.under.agent.trans (addr _ agent).symm, filled, trivial⟩
      bigger := Nat.le_refl _
      rest := fun _ _ _ => rfl
      within
      low := fun r hr => filled.low.low r hr
      stays := fun r hr hm => by rw [fixed, Nat.blt_eq.mpr hr, show q.mine.contains r = false by rw [← Bool.not_eq_true]; exact fun hc => hm (List.contains_iff_mem.1 hc)]; rfl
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
        rw [h.ground.sym r (.inr lt), F.val_sym (unknown_low r (Nat.lt_of_lt_of_le lt le)), F'.val_sym (r := r) (by rw [unk, atFrom_below (Nat.lt_of_lt_of_le lt le)]; rfl), addr r lt]
      stands := fun i e' he' => by
        refine ⟨fun _ => ?_, fun hk => by cases hk⟩
        have lt := (List.getElem?_eq_some_iff.1 he').1
        have ha := List.getElem?_eq_getElem (l := args) (show i < args.length by omega)
        have := each i e' _ he' ha
        rw [F'.val_sym_unknown (w := F.lang (args[i]'(by omega)).value) (by rw [unk, atFrom_add, List.getElem?_map, ha]; rfl)]
        exact this
      next := by show unknownsFrom + q.vars = _; rw [dsLen]
      known := fun r hr => by
        rw [shapes] at hr
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hr
        obtain ⟨i, rfl, hi⟩ := atFrom_some hx
        have := (List.getElem?_eq_some_iff.1 hi).1
        rw [List.length_replicate] at this
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left this _⟩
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
      bare := h.bare }
  · have own : s.frames.take q.frames.length = onto (M := withAnswers p answers) (returnsTo (M := withAnswers p answers) (s.frames.take q.frames.length) 0) [] (q.frames.map S.frame) := frames
    refine (congrArg (List.map F.frame) own).trans ?_
    refine (onto_map (M := withAnswers p answers) F _ [] (q.frames.map S.frame)).trans ?_
    have both : (q.frames.map S.frame).map F.frame = q.frames.map F'.frame := by
      have step : q.frames.map (F.comp S).frame = q.frames.map F'.frame := hA.frames he.frames
      rw [List.map_map]
      exact (List.map_congr_left fun f _ => (Filling.comp_frame F S f).symm).trans step
    exact congrArg (onto (M := withAnswers p answers) _ []) both
  · rw [context, List.map_map]; rfl

end

end

end Facts.Pieces
