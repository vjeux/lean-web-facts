import Facts.PiecesBack

/-!
# The forms of what a piece gets

Where a piece begins with things that have some forms, the run with unknowns for these forms is at the same place (`At.split`, spec 031 DEC-5).
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

section
variable {p : Profile} {answers : Answers}

theorem put_with (σ : Store) {T : Filling sorts} (hT : ∀ r, T.addr r = r) (cs : List (Nat × Cell)) (r : Nat) : (put σ (cellsWith T cs)).cell? r = match cs.find? (fun c => Nat.beq c.1 r) with
    | some c => (σ.cell? r).map fun _ => cellWith T c.2
    | none => σ.cell? r := by
  have found : (cellsWith T cs).find? (fun c => Nat.beq c.1 r) = (cs.find? fun c => Nat.beq c.1 r).map fun c => (c.1, cellWith T c.2) := by
    have same : cellsWith T cs = cs.map fun c => (c.1, cellWith T c.2) := List.map_congr_left fun c _ => by rw [hT]
    rw [same, List.find?_map]; rfl
  rw [put_cell, found]
  cases cs.find? fun c => Nat.beq c.1 r <;> rfl

variable {W : World p answers} {B : Filling sorts} {Φ : Heap} {F : Filling sorts} {d : Config (withAnswers p answers) nobody}

/-- spec 031 DEC-5: where a piece begins with things that have some forms, the run with unknowns for these forms is at the same place. -/
theorem At.split {q : Piece} {Own : Nat → Prop} {ds parts : List Data} (h : At W B q Own d.store (storeOf W q).size Φ (q.sit W) ds F d) (hw : Whole W.agent (q.sit W)) (proto : W.protos.isIn W.ground.store.size = true)
    {fs : List Form} (closed : allClosed W.ground.store.size fs = true) (hp : allParts fs ds = some parts) :
    ∃ G : Filling sorts, At W B q Own d.store (storeOf W q).size Φ (q.sitWith W fs) parts G d ∧ Since d.store (storeOf W q).size q.passes F G Φ Φ := by
  let m := W.ground.store.size
  let n := (storeOf W q).size
  let size := Store.size d.store
  have nEq : n = m + q.cells.length := storeOf_size q
  have le : m ≤ n := by rw [nEq]; exact Nat.le_add_right _ _
  have nU : n ≤ opaqueFrom := hw.size
  have most : q.passes ≤ opaqueFrom := hw.passes
  have lone (r : Ref) : F.shared r = false := h.knows.alone (by
    show (Nat.ble n r && Nat.blt r n) = false
    cases h₁ : Nat.ble n r with
    | false => rfl
    | true => rw [Nat.ble_eq] at h₁; rw [Bool.true_and, ← Bool.not_eq_true, Nat.blt_eq]; omega)
  have shapes (r : Nat) : (q.sit W).K.shape r = shapeAt (List.replicate q.vars Shape.any) q.passes r := rfl
  have unknown_low (r : Nat) (hr : r < opaqueFrom) : F.unknown r = none := h.unknown_less hr
  have dsLen : ds.length = q.vars := by
    have : unknownsFrom + q.vars = unknownsFrom + ds.length := h.next
    omega
  -- the values that the piece gets
  have valued (i : Nat) (hi : i < ds.length) : ∃ w : Lang, F.unknown (unknownsFrom + i) = some w ∧ Stands B W.protos Φ w.val ds[i] := by
    have known : ((q.sit W).K.shape (unknownsFrom + i)).isSome = true := by
      rw [shapes, shapeAt_add, List.getElem?_replicate, ite_eq_left (by omega)]; rfl
    obtain ⟨w, hw'⟩ := Option.ne_none_iff_exists'.1 (h.knows.unknown_ne _ known)
    have := (h.stands i ds[i] (List.getElem?_eq_getElem hi)).1 known
    rw [F.val_sym_unknown hw'] at this
    exact ⟨w, hw', this⟩
  let ws : List Lang := (List.range ds.length).map fun i => (F.unknown (unknownsFrom + i)).getD ⟨.undefined, rfl⟩
  have wsLen : ws.length = ds.length := by rw [List.length_map, List.length_range]
  have wsAt (i : Nat) (hi : i < ds.length) : ∃ w, ws[i]? = some w ∧ F.unknown (unknownsFrom + i) = some w ∧ Stands B W.protos Φ w.val ds[i] := by
    obtain ⟨w, hu, hs⟩ := valued i hi
    refine ⟨w, ?_, hu, hs⟩
    rw [List.getElem?_map, List.getElem?_range hi]
    exact congrArg some (show (F.unknown (unknownsFrom + i)).getD _ = w by rw [hu]; rfl)
  obtain ⟨to, us, toLen, usLen, partsLen, there, stands, has, puts⟩ := buildEach_stands (B := B) (Φ := Φ) (O := W.protos) proto fs (n := m + q.cells.length) (k := unknownsFrom) closed wsLen (fun i e w he hw' => by
    have hi := (List.getElem?_eq_some_iff.1 he).1
    obtain ⟨w', hw₁, _, hs⟩ := wsAt i hi
    rw [hw₁] at hw'; cases hw'
    rw [show e = ds[i] from ((List.getElem?_eq_some_iff.1 he).2).symm]; exact hs) hp
  have inStore {t : Ref} (ht : t ∈ to) : (t : Nat) < size := by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (there t ht)
    refine Nat.lt_of_not_le fun le => ?_
    have := h.heap t c hc; rw [show Store.cell? d.store t = none from Memory.get?_none _ le] at this; cases this
  have apart : ∀ t ∈ to, (t : Nat) < size ∧ ∀ r : Nat, r < n → F.shared r = false → r ∉ ([] : List Nat) → F.addr r ≠ t := fun t ht => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (there t ht)
    refine ⟨inStore ht, fun r _ lone _ e => ?_⟩
    have := h.apart r lone; rw [e, hc] at this; cases this
  let bs := buildEach W.protos (m + q.cells.length) unknownsFrom fs
  let T := given (bs.map (·.val))
  let G : Filling sorts := { withData F n size to unknownsFrom unknownsFrom us [] [] h.low apart with unknown := fun r => if unknownsFrom ≤ r then us[r - unknownsFrom]? else F.unknown r, pure := nofun }
  have addr (r : Nat) (hr : r < n) : G.addr r = F.addr r := ite_eq_left hr
  have addr_new {j : Nat} {t : Ref} (ht : to[j]? = some t) : G.addr (n + j) = t := by
    show moreAddr F.addr n size to (n + j) = t
    unfold moreAddr
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ht]
  have unk (r : Nat) : G.unknown r = if unknownsFrom ≤ r then us[r - unknownsFrom]? else F.unknown r := rfl
  have unk_add (i : Nat) : G.unknown (unknownsFrom + i) = us[i]? := by rw [unk, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have unk_old (r : Nat) (hr : r < unknownsFrom) : G.unknown r = F.unknown r := by rw [unk, ite_eq_right (Nat.not_le.2 hr)]
  have ground : Agree (Knowledge.nothing (S := sorts)) m B G := by
    refine ⟨fun r hr => (h.ground.addr r hr).trans (addr r (Nat.lt_of_lt_of_le hr le)).symm, fun r hr => ?_, fun r hr => (by cases hr),
      fun r t ht => (by have := h.ground.unsaid r t ht; rw [h.unsaid] at this; cases this), fun r hr => (by have := h.ground.secret r hr; rw [h.secret] at this; cases this)⟩
    have lt : r < m := hr.resolve_left (by exact Bool.noConfusion)
    have low : r < opaqueFrom := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le lt le) nU
    rw [h.ground.sym r (.inr lt), F.val_sym (unknown_low r low), G.val_sym (r := r) (by rw [unk_old r (Nat.lt_of_lt_of_le low opaque_less)]; exact unknown_low r low), addr r (Nat.lt_of_lt_of_le lt le)]
  obtain ⟨vals, cells⟩ := puts G ⟨ground, fun i r hr => by rw [← nEq]; exact addr_new hr, fun i u hu => by rw [unk_add, hu], fun _ _ => rfl, fun _ => rfl⟩
  have given_ (r : Nat) : T.unknown r = atFrom unknownsFrom (bs.map (·.val)) r := rfl
  have bsLen : bs.length = ds.length := by
    have := congrArg List.length vals
    rw [wsLen, List.length_map, List.length_map] at this; exact this.symm
  have hA : Agree (q.sit W).K n F (G.comp T) := by
    refine ⟨fun r hr => (addr r hr).symm, fun r hr => ?_, fun _ _ => rfl, fun r t ht => (by rw [h.unsaid] at ht; cases ht), fun r hr => (by rw [h.secret] at hr; cases hr)⟩
    rw [Filling.comp_sym]
    cases hT : T.unknown r with
    | some v =>
      obtain ⟨i, rfl, hi⟩ := atFrom_some hT
      have lt : i < ds.length := by have := (List.getElem?_eq_some_iff.1 hi).1; rw [List.length_map, bsLen] at this; exact this
      obtain ⟨w, hw₁, hu, _⟩ := wsAt i lt
      rw [T.val_sym_unknown hT, F.val_sym_unknown hu]
      rw [vals, List.getElem?_map, hi] at hw₁
      exact (congrArg (·.val) (Option.some.inj hw₁)).symm
    | none =>
      rw [T.val_sym hT]
      show _ = G.val (.sym r)
      -- it's a cell, or a value that is only passed on
      have lt : r < n ∨ ∃ w, r < unknownsFrom ∧ F.unknown r = some w := by
        rcases hr with hr | hr
        · refine .inr ?_
          obtain ⟨w, hw'⟩ := Option.ne_none_iff_exists'.1 (h.knows.unknown_ne _ hr)
          rw [shapes] at hr
          rcases shapeAt_where hr with ⟨h₁, h₂⟩ | ⟨_, h₂⟩
          · have := atFrom_none (ys := List.replicate q.vars Shape.any) (by rw [List.length_replicate, List.length_map, bsLen, dsLen]) hT
            unfold atFrom at this
            rw [ite_eq_left h₁, List.getElem?_eq_none_iff, List.length_replicate] at this
            rw [List.length_replicate] at h₂
            omega
          · exact ⟨w, Nat.lt_of_lt_of_le h₂ (by rw [← opaque_twice]; exact Nat.add_le_add_left most _), hw'⟩
        · exact .inl hr
      rcases lt with lt | ⟨w, lt, hw'⟩
      · have low : r < opaqueFrom := Nat.lt_of_lt_of_le lt nU
        rw [F.val_sym (unknown_low r low), G.val_sym (r := r) (by rw [unk_old r (Nat.lt_of_lt_of_le low opaque_less)]; exact unknown_low r low), addr r lt]
      · rw [F.val_sym_unknown hw', G.val_sym_unknown (w := w) (by rw [unk_old r lt]; exact hw')]
  let data := bs.flatMap (·.cells)
  have size_ : (q.sitWith W fs).store.size = n + to.length := by
    show (grown (grown (put W.ground.store (cellsWith T q.state)) (q.cells.map (cellWith T))) data).size = _
    rw [grown_size, grown_size, put_size, List.length_map, nEq, toLen]
  have next (k : Nat) : G.addr ((q.sitWith W fs).store.size + k) = size + k := by
    rw [size_]
    show moreAddr F.addr n size to (n + to.length + k) = _
    unfold moreAddr
    rw [ite_eq_right (by omega), show n + to.length + k - n = to.length + k by omega, List.getElem?_eq_none (by omega)]
    show size + (to.length + k - to.length) = _
    omega
  have sh (r : Nat) : G.shared r = (atFrom n to r).isSome := by
    show (if r < n then F.shared r || ([] : List Nat).contains r else (atFrom n to r).isSome) = _
    split
    · next hr => rw [lone r, atFrom_below hr]; rfl
    · rfl
  have shLow {r : Nat} (hr : r < n) : G.shared r = false := by rw [sh, atFrom_below hr]; rfl
  have fixedLow (r : Nat) (hr : r < n) : F.fixed r = !q.mine.contains r := by
    cases hm : q.mine.contains r with
    | false => exact h.stays r hr fun hc => by rw [List.contains_iff_mem.2 hc] at hm; cases hm
    | true =>
      refine h.knows.may ?_
      show (!((Nat.ble n r && Nat.blt r n) || (Nat.blt r n && !q.mine.contains r))) = true
      rw [hm, show Nat.ble n r = false by rw [← Bool.not_eq_true, Nat.ble_eq]; omega]; simp
  have fixed (r : Nat) : G.fixed r = (Nat.blt r (n + to.length) && !q.mine.contains r) := by
    show (G.shared r || (if r < n then F.fixed r else Nat.blt r (n + to.length))) = _
    by_cases hr : r < n
    · rw [shLow hr, ite_eq_left hr, fixedLow r hr, Nat.blt_eq.mpr (show r < n + to.length by omega)]; simp
    · have no : q.mine.contains r = false := by rw [← Bool.not_eq_true]; exact fun hc => hr (h.within r (List.contains_iff_mem.1 hc))
      rw [ite_eq_right hr, sh, no]
      cases ha : atFrom n to r with
      | none => simp
      | some t =>
        obtain ⟨i, rfl, hi⟩ := atFrom_some ha
        have := (List.getElem?_eq_some_iff.1 hi).1
        rw [Nat.blt_eq.mpr (Nat.add_lt_add_left this _)]; rfl
  have filled : Filled G (q.sitWith W fs).store d.store := by
    refine ⟨next, fun k => ?_, fun (r : Nat) => ?_⟩
    · rw [fixed, size_, show Nat.blt (n + to.length + k) (n + to.length) = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega]; rfl
    have cell : (q.sitWith W fs).store.cell? r = if r < m + q.cells.length then (if r < m then (put W.ground.store (cellsWith T q.state)).cell? r else (q.cells.map (cellWith T))[r - m]?) else
        data[r - (m + q.cells.length)]? := by
      show (grown (grown (put W.ground.store (cellsWith T q.state)) (q.cells.map (cellWith T))) data).cell? r = _
      rw [grown_cell, grown_cell, grown_size, put_size, List.length_map]
    have old : (storeOf W q).cell? r = if r < m then (put W.ground.store q.state).cell? r else q.cells[r - m]? := storeOf_cell q r
    have there := h.under.store.cells r
    have there : AtFilled F r ((storeOf W q).cell? r) (Store.cell? d.store (F.addr r)) := there
    rw [cell]
    -- a cell with values in the place of its unknowns
    have with_ {c : Cell} (hr : r < n) (hc : (storeOf W q).cell? r = some c) : AtFilled G r (some (cellWith T c)) (Store.cell? d.store (G.addr r)) := by
      rw [hc] at there
      rw [addr r hr]
      cases hd : Store.cell? d.store (F.addr r) <;> rw [hd] at there <;> cases there
      next there =>
      have inside_ : withinCell (q.sit W).K n c = true := withinStore_spec hw.store (r := r) hc
      refine .some (cellWith_filled there hA inside_ h.unsaid h.secret (fun _ _ => rfl) (fun _ => rfl) fun p hp => ?_)
      obtain ⟨k, v⟩ := p
      cases k with
      | str => rfl
      | sym t =>
        simp only [withinCell, Bool.and_eq_true] at inside_
        exact shLow (Nat.blt_eq.mp (Bool.and_eq_true_iff.1 (List.all_eq_true.1 inside_.1.1.2 _ hp)).1)
    by_cases hr : r < n
    · rw [ite_eq_left (by omega)]
      by_cases hg : r < m
      · rw [ite_eq_left hg, put_with _ (fun _ => rfl)]
        rw [ite_eq_left hg, put_cell] at old
        cases hf : q.state.find? (fun c => Nat.beq c.1 r) with
        | some c =>
          rw [hf] at old
          dsimp only at old ⊢
          cases hσ : W.ground.store.cell? r with
          | some c₀ => rw [hσ] at old; exact with_ hr old
          | none =>
            rw [hσ] at old
            rw [old] at there
            rw [addr r hr]
            cases hd : Store.cell? d.store (F.addr r) <;> rw [hd] at there <;> cases there
            exact .none
        | none =>
          rw [hf] at old
          dsimp only at old ⊢
          rw [old] at there
          rw [addr r hr]
          revert there
          cases hσ : W.ground.store.cell? r with
          | none => intro there; cases hd : Store.cell? d.store (F.addr r) <;> rw [hd] at there <;> cases there; exact .none
          | some c =>
            intro there
            cases hd : Store.cell? d.store (F.addr r) <;> rw [hd] at there <;> cases there
            next there =>
            have both : Agree (Knowledge.nothing (S := sorts)) m F G := ⟨fun r hr => (addr r (Nat.lt_of_lt_of_le hr le)).symm,
              fun r hr => (h.ground.sym r hr).symm.trans (ground.sym r hr), fun r hr => (by cases hr), fun r t ht => (by rw [h.unsaid] at ht; cases ht), fun r hr => (by rw [h.secret] at hr; cases hr)⟩
            have inside_ := withinStore_spec W.ground.closed hσ
            refine .some (there.agree both (fun p hp => ?_) inside_)
            obtain ⟨k, v⟩ := p
            cases k with
            | str => rfl
            | sym t =>
              simp only [withinCell, Bool.and_eq_true] at inside_
              have lt : (t : Nat) < m := Nat.blt_eq.mp (Bool.and_eq_true_iff.1 (List.all_eq_true.1 inside_.1.1.2 _ hp)).1
              exact shLow (Nat.lt_of_lt_of_le lt le)
      · rw [ite_eq_right hg, List.getElem?_map]
        rw [ite_eq_right hg] at old
        cases hσ : q.cells[r - m]? with
        | some c => exact with_ hr (old.trans hσ)
        | none =>
          rw [old, hσ] at there
          rw [addr r hr]
          cases hd : Store.cell? d.store (F.addr r) <;> rw [hd] at there <;> cases there
          exact .none
    · rw [ite_eq_right (by omega), show r - (m + q.cells.length) = r - n by rw [nEq]]
      obtain ⟨j, rfl⟩ : ∃ j, r = n + j := ⟨r - n, by omega⟩
      rw [Nat.add_sub_cancel_left]
      cases hj : data[j]? with
      | some c =>
        obtain ⟨t, e, ht, he, hf⟩ := cells j c hj
        rw [addr_new ht, h.heap t e he]
        rw [nEq]; exact .some hf
      | none =>
        have := List.getElem?_eq_none_iff.1 hj
        have dataLen : data.length = to.length := toLen.symm
        obtain ⟨k, rfl⟩ : ∃ k, j = to.length + k := ⟨j - to.length, by omega⟩
        rw [show n + (to.length + k) = (q.sitWith W fs).store.size + k by rw [size_]; omega, next, show Store.cell? d.store (size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _)]
        exact .none
  let shapes' := bs.flatMap (·.shapes)
  have K_ : (q.sitWith W fs).K = knownAt shapes' q.passes q.mine n (n + to.length) := by
    show knownAt shapes' q.passes q.mine (m + q.cells.length) (q.sitWith W fs).store.size = _
    rw [size_, nEq]
  have known_ (r : Nat) : (q.sitWith W fs).K.shape r = shapeAt shapes' q.passes r := rfl
  have passed (r : Nat) (h₁ : opaqueFrom ≤ r) (h₂ : r < opaqueFrom + q.passes) : ∃ w, G.unknown r = some w ∧ F.unknown r = some w := by
    obtain ⟨w, hw'⟩ := Option.ne_none_iff_exists'.1 (h.knows.unknown_ne r (h.values r h₁ h₂))
    have lt : r < unknownsFrom := Nat.lt_of_lt_of_le h₂ (by rw [← opaque_twice]; exact Nat.add_le_add_left most _)
    exact ⟨w, by rw [unk_old r lt]; exact hw', hw'⟩
  refine ⟨G, ?_, ⟨addr, fun _ _ => rfl, fun r hr => unk_old r (Nat.lt_of_lt_of_le hr (by rw [← opaque_twice]; exact Nat.add_le_add_left most _)), fun r _ hr => (by rw [lone r] at hr; cases hr), fun _ _ h => h,
    fun _ _ h => .inl h⟩⟩
  exact {
    knows := {
      known := fun r hr => by
        rw [known_] at hr
        rw [unk]
        split
        · next le' =>
          unfold shapeAt at hr
          rw [ite_eq_left le', List.getElem?_eq_none_iff] at hr
          exact List.getElem?_eq_none (by rw [usLen]; exact hr)
        · next nl =>
          refine h.knows.known r ?_
          rw [shapes]
          unfold shapeAt at hr ⊢
          rw [ite_eq_right nl] at hr ⊢; exact hr
      has := fun r s' hr => by
        rw [known_] at hr
        rcases shapeAt_known hr with ⟨i, rfl, hi⟩ | ⟨i, rfl, hi, rfl⟩
        · have lt := (List.getElem?_eq_some_iff.1 hi).1
          have lt : i < us.length := by rw [usLen]; exact lt
          have hu : us[i]? = some us[i] := List.getElem?_eq_getElem lt
          exact ⟨us[i], by rw [unk_add]; exact hu, shape_any (has i s' us[i] hi hu)⟩
        · obtain ⟨w, hw', _⟩ := passed (opaqueFrom + i) (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)
          exact ⟨w, hw', .any _ (LanguageValue.isLanguageValue _)⟩
      made := fun _ _ _ _ hm => by cases hm
      shared := fun r hr => by
        rw [sh] at hr
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hr
        obtain ⟨i, rfl, hi⟩ := atFrom_some ht
        have := (List.getElem?_eq_some_iff.1 hi).1
        rw [K_]
        show (Nat.ble n (n + i) && Nat.blt (n + i) (n + to.length)) = true
        rw [Nat.ble_eq.mpr (Nat.le_add_right _ _), Nat.blt_eq.mpr (Nat.add_lt_add_left this _)]; rfl
      stays := fun r hr => by
        have all : G.fixed r = true := Bool.or_eq_true_iff.2 (.inr hr)
        rw [fixed] at all
        rw [K_]
        show (_ || (Nat.blt r (n + to.length) && !q.mine.contains r)) = true
        rw [all, Bool.or_true] }
    closed := knownAt_closed _ _ _ _ _
    both := rfl
    unsaid := fun _ _ => rfl
    secret := fun _ => rfl
    under := by
      refine ⟨?_, ?_, ?_, filled, trivial⟩
      · refine (h.under.frames.trans (hA.frames hw.frames)).trans ?_
        show q.frames.map (G.comp T).frame = (q.frames.map T.frame).map G.frame
        rw [List.map_map]; exact List.map_congr_left fun f _ => Filling.comp_frame G T f
      · exact h.under.context.trans (context_agree hA hw.context)
      · exact h.under.agent.trans (hA.addr _ hw.agent)
    bigger := Nat.le_refl _
    rest := fun _ _ _ _ => rfl
    within := h.within
    low := fun r hr => by rw [addr r hr]; exact h.low r hr
    stays := fun r hr hm => by
      rw [fixed, Nat.blt_eq.mpr (Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _)), show q.mine.contains r = false by rw [← Bool.not_eq_true]; exact fun hc => hm (List.contains_iff_mem.1 hc)]; rfl
    high := fun r hr free => by
      refine filled.low.high r ?_
      rw [size_]
      refine Nat.le_of_not_lt fun lt => ?_
      rw [fixed, Nat.blt_eq.mpr lt, show q.mine.contains r = false by rw [← Bool.not_eq_true]; exact fun hc => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h.within r (List.contains_iff_mem.1 hc)) hr)] at free
      cases free
    owned := fun r hr fixed_ => by
      rw [fixed] at fixed_
      have lt := Nat.blt_eq.mp (Bool.and_eq_true_iff.1 fixed_).1
      obtain ⟨j, rfl⟩ : ∃ j, r = n + j := ⟨r - n, by omega⟩
      have hj : to[j]? = some (to[j]'(by omega)) := List.getElem?_eq_getElem _
      rw [addr_new hj]; exact there _ (List.mem_of_getElem? hj)
    size := by rw [size_]; exact Nat.le_add_right _ _
    above := le
    ground := ground
    stands := fun i e he => by
      have lt := (List.getElem?_eq_some_iff.1 he).1
      have lt : i < us.length := by rw [usLen, ← partsLen]; exact lt
      have hu : us[i]? = some us[i] := List.getElem?_eq_getElem lt
      refine ⟨fun _ => ?_, fun hk => by cases hk⟩
      rw [G.val_sym_unknown (w := us[i]) (by rw [unk_add]; exact hu)]
      exact stands i us[i] e hu he
    next := by show unknownsFrom + shapes'.length = _; rw [partsLen]
    known := fun r hr => by rw [known_] at hr; exact shapeAt_where hr
    marks := fun r hr => by cases hr
    heap := h.heap
    bare := h.bare
    passes := Nat.le_refl _
    most
    count := by show q.things.length ≤ (q.things.map _).length; rw [List.length_map]; exact Nat.le_refl _
    values := fun r h₁ h₂ => shapeAt_values most h₁ h₂
    known_thing := fun {i t} ht => by
      have ht : (q.things.map fun t => { t with content := T.val t.content })[i]? = some t := ht
      rw [List.getElem?_map] at ht
      obtain ⟨t₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 ht
      exact h.known_thing (t := t₀) h₀
    things := by
      obtain ⟨A, placed, own⟩ := h.things
      have len : (q.sitWith W fs).things.length = q.things.length := List.length_map _
      refine ⟨A, ⟨fun i t ht => ?_, fun i hi => placed.there i (len ▸ hi :), fun i hi => placed.data i (len ▸ hi :), fun i hi a ha r hr e => ?_,
        fun i j hi hj => placed.once i j (len ▸ hi :) (len ▸ hj :)⟩, fun i hi => own i (len ▸ hi :)⟩
      · have ht : (q.things.map fun t => { t with content := T.val t.content })[i]? = some t := ht
        rw [List.getElem?_map] at ht
        obtain ⟨t₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 ht
        obtain ⟨k, es, hk, ⟨j, hc, hj⟩, holds⟩ := placed.holds i t₀ h₀
        obtain ⟨b, j', hb, hv, hj'⟩ := content_built W.protos fs hp (m + q.cells.length) unknownsFrom hj
        refine ⟨k, es, hk, ⟨j', ?_, hj'⟩, ?_⟩
        · show T.val t₀.content = _
          have hb : bs[j]? = some b := hb
          rw [hc, T.val_sym_unknown (r := unknownsFrom + j) (w := b.val) (by rw [given_, atFrom_add, List.getElem?_map, hb]; rfl)]; exact hv
        · show k.holds B W.protos Φ d.store.cell? (G.val (.sym (opaqueFrom + t₀.value))) (A i) es
          obtain ⟨w, h₁, h₂⟩ := passed (opaqueFrom + t₀.value) (Nat.le_add_right _ _) (Nat.add_lt_add_left (h.known_thing (t := t₀) h₀) _)
          rw [G.val_sym_unknown h₁, ← F.val_sym_unknown h₂]; exact holds
      · rw [len] at hi
        by_cases lt : r < n
        · rw [addr r lt] at e; exact placed.small i hi a ha r lt e
        · rw [size_] at hr
          obtain ⟨j, rfl⟩ : ∃ j, r = n + j := ⟨r - n, by omega⟩
          have hj : to[j]? = some (to[j]'(by omega)) := List.getElem?_eq_getElem _
          have some_ := there _ (List.mem_of_getElem? hj)
          rw [addr_new hj] at e
          rw [show (to[j]'(by omega) : Ref) = a from e, placed.data i hi a ha] at some_; cases some_
    solid := fun r hr => shLow (Nat.lt_of_lt_of_le hr le)
    apart := fun r hr => by
      rcases Nat.lt_or_ge r n with lt | ge
      · rw [addr r lt]; exact h.apart r (lone r)
      · have beyond : n + to.length ≤ r := by
          refine Nat.le_of_not_lt fun lt => ?_
          rw [sh] at hr
          unfold atFrom at hr
          rw [ite_eq_left ge, List.getElem?_eq_getElem (by omega)] at hr
          cases hr
        cases hΦ : Φ (G.addr r) with
        | none => rfl
        | some c =>
          have := h.heap _ c hΦ
          rw [show Store.cell? d.store (G.addr r) = none from Memory.get?_none _ (filled.low.high r (by rw [size_]; exact beyond))] at this; cases this }

end

end Facts.Pieces
