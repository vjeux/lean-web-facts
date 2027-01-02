import Facts.Changed

/-!
# What many stores have in common

The states of a page are stores that have nearly all their cells in common: those of its realm, which were there before the first script. They are the *ground*. Each state has them
at the same addresses, its own cells come after them, and hardly any cell of the ground is ever changed. So what is right of the ground is found once, and of a state only what is
different has to be looked at: whether it leads out of its store (`withinSince_sound`), and whether it is another store with its unknowns filled in and its cells elsewhere
(`Ground.Place.fits_sound`). Who says what is different doesn't matter (spec 020 FR2).
-/

namespace Facts

open Ecma Ecma.Machine

/-! ## More is known, and there are more cells -/

/-- Of whatever something is known with `K`, something is known with `K'`, too. -/
structure Knowledge.Less {S : Sorts} (K K' : Knowledge S) : Prop where
  shape : ∀ r, (K.shape r).isSome = true → (K'.shape r).isSome = true
  marks : ∀ n r, (K.marks r).isIn n r = true → (K'.marks r).isIn n r = true

theorem Knowledge.Less.refl {S : Sorts} (K : Knowledge S) : K.Less K := ⟨fun _ h => h, fun _ _ h => h⟩

theorem Knowledge.Less.trans {S : Sorts} {K K' K'' : Knowledge S} (h : K.Less K') (h' : K'.Less K'') : K.Less K'' :=
  ⟨fun r hr => h'.shape r (h.shape r hr), fun n r hr => h'.marks n r (h.marks n r hr)⟩

theorem Knowledge.nothing_less {S : Sorts} (K : Knowledge S) : Knowledge.nothing.Less K := ⟨fun _ h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h⟩

section
variable {S : Sorts} {K K' : Knowledge S} {n m : Nat} (hK : K.Less K') (hn : n ≤ m)
include hK hn

mutual
theorem Knowledge.within_mono : ∀ {v : Val S}, K.within n v = true → K'.within m v = true
  | .sym r, h => by
    simp only [Knowledge.within, Bool.or_eq_true, Nat.blt_eq] at h ⊢
    exact h.imp (hK.shape r) fun h => Nat.lt_of_lt_of_le h hn
  | .real x, h => by
    simp only [Knowledge.within] at h ⊢
    split at h
    · exact OfMark.isIn_mono hn (hK.marks _ _ h)
    · rfl
  | .obj r, h | .list r, h | .record r, h | .node r _, h => by
    simp only [Knowledge.within, Nat.blt_eq] at h ⊢
    exact Nat.lt_of_lt_of_le h hn
  | .completion _ v w, h => by
    simp only [Knowledge.within, Bool.and_eq_true] at h ⊢
    exact ⟨Knowledge.within_mono h.1, Knowledge.within_mono h.2⟩
  | .closure _ vs, h | .rest vs, h => by simp only [Knowledge.within] at h ⊢; exact Knowledge.withins_mono h
  | .prop o k, h => by
    simp only [Knowledge.within, Bool.and_eq_true, Nat.blt_eq] at h ⊢
    exact ⟨Nat.lt_of_lt_of_le h.1 hn, Knowledge.within_mono h.2⟩
  | .undefined, _ | .null, _ | .bool _, _ | .str _, _ | .num _, _ | .big _, _ | .math _, _ | .enum _, _ | .alg _, _ | .text _, _ | .charSet _, _
  | .interval _ _ _, _ | .absent, _ => rfl
theorem Knowledge.withins_mono : ∀ {vs : List (Val S)}, K.withins n vs = true → K'.withins m vs = true
  | [], _ => rfl
  | v :: vs, h => by
    simp only [Knowledge.withins, Bool.and_eq_true] at h ⊢
    exact ⟨Knowledge.within_mono h.1, Knowledge.withins_mono h.2⟩
end

omit hK in
theorem Knowledge.withinKey_mono {k : Key S} (h : Knowledge.withinKey n k = true) : Knowledge.withinKey m k = true := by
  cases k with
  | str => rfl
  | sym r => simp only [Knowledge.withinKey, Nat.blt_eq] at h ⊢; exact Nat.lt_of_lt_of_le h hn

theorem Knowledge.withinProperty_mono {p : Property S} (h : K.withinProperty n p = true) : K'.withinProperty m p = true := by
  cases p with
  | data => exact Knowledge.within_mono hK hn h
  | accessor =>
    simp only [Knowledge.withinProperty, Bool.and_eq_true] at h ⊢
    exact ⟨Knowledge.within_mono hK hn h.1, Knowledge.within_mono hK hn h.2⟩

theorem Knowledge.withinBinding_mono {b : Binding S} (h : K.withinBinding n b = true) : K'.withinBinding m b = true := by
  cases b with
  | direct => exact Knowledge.within_mono hK hn h
  | uninitialized => rfl
  | indirect => exact Knowledge.within_mono hK hn h

theorem Knowledge.withinFrame_mono {f : Frame S} (h : K.withinFrame n f = true) : K'.withinFrame m f = true := by
  cases f with
  | alg => exact Knowledge.withins_mono hK hn h
  | resumed => simp only [Knowledge.withinFrame, Nat.blt_eq] at h ⊢; exact Nat.lt_of_lt_of_le h hn

end

/-! ## The filling that changes nothing -/

namespace Exact

open EcmaEngine

theorem CellFilled.same (r : Ref) (c : Cell) : CellFilled .same r c c where
  keys p _ := by cases p.1 <;> rfl
  kind := rfl
  fields := ((List.map_congr_left fun p _ => by rw [Filling.same_val]; rfl).trans (List.map_id _)).symm
  elems := (Filling.same_map _).symm
  props := .itself Filling.same_key Filling.same_property
  bindings := ((List.map_congr_left fun p _ => by rw [Filling.same_binding]; rfl).trans (List.map_id _)).symm
  suspended := ((List.map_congr_left fun f _ => Filling.same_frame f).trans (List.map_id _)).symm

theorem Filled.same (σ : Store) : Filled .same σ σ where
  next _ := rfl
  alone _ := rfl
  cells r := by
    show AtFilled _ r (σ.cell? r) (σ.cell? r)
    cases σ.cell? r with
    | none => exact .none
    | some c => exact .some (.same r c)

/-! ## Nothing is unknown but what is under some names -/

/-- What is known where the store says everything but what is under these names, for the cell at each address that has any. -/
def _root_.Facts.Knowledge.allBut {S : Sorts} (names : Ref → Option (S.Str → Bool)) : Knowledge S := { Knowledge.nothing with unsaid := names }

/-- Whether a name is one of these, for the cell at an address. -/
def _root_.Facts.isAmongNames {S : Sorts} (names : Ref → Option (S.Str → Bool)) (r : Ref) (s : S.Str) : Bool :=
  match names r with
  | some names => names s
  | none => false

/-- Every cell is where it is, and nothing is said of these names. -/
def _root_.Facts.Filling.allBut {S : Sorts} (names : Ref → Option (S.Str → Bool)) : Filling S := Filling.same.silent (isAmongNames names)

theorem allBut_knows {M : Model} (names : Ref → Option (M.Str → Bool)) : (Filling.allBut names).Knows (Knowledge.allBut (S := M.toSorts) names) where
  known _ _ := rfl
  has _ _ h := by cases h
  made _ _ _ _ h := by cases h
  marks _ := rfl
  shared r h := by cases h
  unsaid r s h := by
    have h : isAmongNames names r s = true := h
    unfold isAmongNames at h
    unfold Knowledge.saysOf Knowledge.allBut
    cases hn : names r with
    | none => rw [hn] at h; cases h
    | some names => rw [hn] at h; simp only [hn, show names s = true from h, Bool.not_true]

/-- spec 025 FR2: each store is itself but for these names, and with `Filled.setPropRight` and the like it is every store that has something else there. So from two stores that differ
in such names alone the machine goes on alike, as long as the step with unknowns goes on from one of them (`step_goes`, for each of the two). -/
theorem Filled.allBut (names : Ref → Option (Text → Bool)) (σ : Store) : Filled (Filling.allBut names) σ σ := (Filled.same σ).silent _

/-! ## Addresses -/

variable {K K' : Knowledge sorts}

theorem withinCell_mono {n m : Nat} (hK : K.Less K') (hn : n ≤ m) {c : Cell} (h : withinCell K n c = true) : withinCell K' m c = true := by
  simp only [withinCell, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  exact ⟨⟨⟨⟨fun p hp => Knowledge.within_mono hK hn (h₁ p hp), Knowledge.withins_mono hK hn h₂⟩,
    fun p hp => ⟨Knowledge.withinKey_mono hn (h₃ p hp).1, Knowledge.withinProperty_mono hK hn (h₃ p hp).2⟩⟩,
    fun p hp => Knowledge.withinBinding_mono hK hn (h₄ p hp)⟩, fun f hf => Knowledge.withinFrame_mono hK hn (h₅ f hf)⟩

/-- Whether no cell of a store leads out of it, when that is known of the cells of another store. -/
def withinSince (K : Knowledge sorts) (σ τ : Store) : Bool := changed σ τ fun r => match τ.cell? r with | some c => withinCell K τ.size c | none => true

/-- spec 020 FR2: then it is so of all cells, if no less is known now. -/
theorem withinSince_sound {σ τ : Store} (hσ : withinStore K σ.size σ = true) (hK : K.Less K') (h : withinSince K' σ τ = true) : withinStore K' τ.size τ = true := by
  obtain ⟨hs, old, new⟩ := changed_spec h
  refine List.all_eq_true.2 fun r hr => ?_
  rw [List.mem_range] at hr
  by_cases hσr : r < σ.size
  · rcases old r hσr with e | h
    · rw [e]
      have := List.all_eq_true.1 hσ r (List.mem_range.2 hσr)
      revert this
      cases σ.cell? r with
      | none => exact fun _ => rfl
      | some c => exact withinCell_mono hK hs
    · exact h
  · exact new r (Nat.le_of_not_lt hσr) hr

/-! ## The ground -/

theorem withinSince_size {σ τ : Store} (h : withinSince K σ τ = true) : σ.size ≤ τ.size := (changed_spec h).1

/-- Cells that many stores have in common, with the same addresses in each. They lead to each other only, and no unknown is in them. -/
structure Ground where
  store : Store
  closed : withinStore (Knowledge.nothing (S := sorts)) store.size store = true

/-- The cells of a store as a ground, if they can be one. -/
def Ground.of (σ : Store) : Option Ground := if h : withinStore Knowledge.nothing σ.size σ = true then some ⟨σ, h⟩ else none

/-- A store in which the ground is, maybe at other addresses. -/
structure Ground.Place (G : Ground) where
  store : Store
  filling : Filling sorts
  pure : filling.Pure
  filled : Filled filling G.store store
  /-- The cell of the ground that is at an address, if one is. -/
  number : Nat → Nat
  number_addr : ∀ r : Nat, r < G.store.size → number (filling.addr r) = r

namespace Ground
variable {G : Ground}

/-- Whatever is known, no cell of the ground leads out of it. -/
theorem within (G : Ground) (K : Knowledge sorts) : withinStore K G.store.size G.store = true := by
  refine List.all_eq_true.2 fun r hr => ?_
  have := List.all_eq_true.1 G.closed r hr
  revert this
  cases G.store.cell? r with
  | none => exact fun _ => rfl
  | some c => exact withinCell_mono K.nothing_less (Nat.le_refl _)

/-- The ground is in itself. -/
def itself (G : Ground) : G.Place where
  store := G.store
  filling := .same
  pure := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  filled := .same G.store
  number r := r
  number_addr _ _ := rfl

/-- The ground in a store where a table says, if that is so. -/
def placed (G : Ground) (t : Table) (τ : Store) : Option G.Place :=
  if h : t.goesBack τ.size = true then
    if h' : t.to.size = G.store.size ∧ storeFits (t.filling τ.size h fun _ => none) G.store τ = true then
      some {
        store := τ
        filling := t.filling τ.size h fun _ => none
        pure := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        filled := storeFits_spec h'.1 h h'.2
        number := fun s => t.back[s]?.getD G.store.size
        number_addr := fun r hr => by
          have hr : t.to[r]? = some t.to[r] := Array.getElem?_eq_getElem (h'.1 ▸ hr)
          show (t.back[t.addr τ.size r]?).getD _ = r
          rw [Table.addr_of hr, (Table.goesBack_spec h hr).2]; rfl }
    else none
  else none

namespace Place
variable (P : G.Place)

/-- Where the cells of a state are. Those of the ground are where the place has them. Of the others the table says it: it counts from the end of the ground, and of its place. -/
def addr (t : Table) (size : Nat) (r : Nat) : Nat := if r < G.store.size then P.filling.addr r else P.store.size + t.addr (size - P.store.size) (r - G.store.size)

theorem addr_ground (t : Table) (size : Nat) {r : Nat} (h : r < G.store.size) : P.addr t size r = P.filling.addr r := ite_eq_left h

theorem addr_own (t : Table) (size k : Nat) : P.addr t size (G.store.size + k) = P.store.size + t.addr (size - P.store.size) k := by
  unfold addr
  rw [ite_eq_right (by omega), show G.store.size + k - G.store.size = k by omega]

theorem addr_inj {t : Table} {size : Nat} (h : t.goesBack (size - P.store.size) = true) {a b : Nat} (e : P.addr t size a = P.addr t size b) : a = b := by
  have apart {r k : Nat} (hr : r < G.store.size) (e : P.filling.addr r = P.store.size + k) : False := by
    have h := P.filled.addr_lt hr
    rw [e] at h
    exact Nat.not_lt.2 (Nat.le_add_right P.store.size k) h
  by_cases ha : a < G.store.size <;> by_cases hb : b < G.store.size
  · rw [P.addr_ground t size ha, P.addr_ground t size hb] at e; exact P.filling.addr_alone (P.pure.shared b) e
  · obtain ⟨k, rfl⟩ : ∃ k, b = G.store.size + k := ⟨b - G.store.size, by omega⟩
    rw [P.addr_ground t size ha, P.addr_own] at e
    exact (apart ha e).elim
  · obtain ⟨k, rfl⟩ : ∃ k, a = G.store.size + k := ⟨a - G.store.size, by omega⟩
    rw [P.addr_ground t size hb, P.addr_own] at e
    exact (apart hb e.symm).elim
  · obtain ⟨j, rfl⟩ : ∃ k, a = G.store.size + k := ⟨a - G.store.size, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, b = G.store.size + k := ⟨b - G.store.size, by omega⟩
    rw [P.addr_own, P.addr_own] at e
    rw [Table.addr_inj h (Nat.add_left_cancel e)]

/-- The filling with these addresses, with what the unknowns are, what the marks hide, and the names of which nothing is said. -/
def fill (t : Table) (size : Nat) (h : t.goesBack (size - P.store.size) = true) (unknown : Ref → Option (LanguageValue sorts))
    (marks : Nat → Option (Thing sorts) := fun _ => none) (unsaid : Ref → Text → Bool := fun _ _ => false) : Filling sorts where
  addr := P.addr t size
  addr_inj e := .inl (P.addr_inj h e)
  unknown := unknown
  marks := marks
  unsaid := unsaid

/-- Whether each cell of a state is in `τ` where the filling says. It looks at a cell of the ground only where the state or `τ` has another one. -/
def fits (F : Filling sorts) (b τ : Store) : Bool :=
  let here := fun r => atFits F r (b.cell? r) (τ.cell? (F.addr r))
  changed G.store b here && changed P.store τ fun s => !Nat.blt (P.number s) G.store.size || here (P.number s)

/-- spec 020 FR2: then the store is the state with its unknowns filled in and its cells elsewhere, and garbage beside them. -/
theorem fits_sound {P : G.Place} {t : Table} {b τ : Store} {u : Ref → Option (LanguageValue sorts)} {m : Nat → Option (Thing sorts)} {n : Ref → Text → Bool}
    (hu : ∀ r : Nat, r < G.store.size → u r = none) (hs : b.size = G.store.size + t.to.size) (h : t.goesBack (τ.size - P.store.size) = true)
    (hf : P.fits (P.fill t τ.size h u m n) b τ = true) : Filled (P.fill t τ.size h u m n) b τ := by
  simp only [fits, Bool.and_eq_true] at hf
  obtain ⟨-, old, new⟩ := changed_spec hf.1
  obtain ⟨hle, there, -⟩ := changed_spec hf.2
  have next (k : Nat) : (P.fill t τ.size h u m n).addr (b.size + k) = τ.size + k := by
    show P.addr t τ.size (b.size + k) = τ.size + k
    have e := (Table.addr_after (t := t) (size := τ.size - P.store.size) (r := t.to.size + k) (Array.getElem?_eq_none_iff.2 (by omega))).2
    rw [hs, Nat.add_assoc, P.addr_own, e]; omega
  have alone : ∀ r, (P.fill t τ.size h u m n).shared r = false := fun _ => rfl
  have same : Agree (Knowledge.nothing (S := sorts)) G.store.size P.filling (P.fill t τ.size h u m n) := by
    have at_ (r : Nat) (hr : r < G.store.size) : P.filling.addr r = (P.fill t τ.size h u m n).addr r := (P.addr_ground t τ.size hr).symm
    refine ⟨at_, fun r hr => ?_, fun r h => (by cases h), fun r s h => (by rw [P.pure.unsaid] at h; cases h), fun r h => (by rw [P.pure.secret] at h; cases h)⟩
    have hr : r < G.store.size := hr.resolve_left Bool.noConfusion
    rw [P.filling.val_sym (P.pure.unknown r), (P.fill t τ.size h u m n).val_sym (r := r) (hu r hr), at_ r hr]
  refine ⟨next, fun _ => rfl, fun (r : Nat) => ?_⟩
  by_cases hr : r < b.size
  · by_cases hg : r < G.store.size
    · rcases old r hg with e | h'
      · have addr : (P.fill t τ.size h u m n).addr r = P.filling.addr r := P.addr_ground t τ.size hg
        rcases there _ (P.filled.addr_lt hg) with e' | h'
        · rw [e, addr, e']
          have hc := P.filled.cells r
          revert hc
          cases hσ : G.store.cell? r with
          | none => intro hc; cases hd : P.store.cell? (P.filling.addr r) <;> rw [hd] at hc <;> cases hc; exact .none
          | some c =>
            intro hc
            cases hd : P.store.cell? (P.filling.addr r) <;> rw [hd] at hc <;> cases hc
            next hc => exact .some (hc.agree same (fun p _ => by cases p.1 <;> rfl) (withinStore_spec G.closed hσ))
        · rw [P.number_addr r hg] at h'
          simp only [show Nat.blt r G.store.size = true from Nat.blt_eq ▸ hg, Bool.not_true, Bool.false_or] at h'
          exact atFits_spec alone h'
      · exact atFits_spec alone h'
    · exact atFits_spec alone (new r (Nat.le_of_not_lt hg) hr)
  · obtain ⟨k, rfl⟩ : ∃ k, r = b.size + k := ⟨r - b.size, by omega⟩
    rw [next, show b.cell? (b.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _),
      show τ.cell? (τ.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _)]
    exact .none

end Place

end Ground

end Exact

end Facts
