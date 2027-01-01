import Facts.Within

/-!
# Whether a store is another one with its unknowns filled in

A table says for each cell of a small store where that cell is in another store. `Table.fits` checks it, cell by cell, and then the second store is the
first with its unknowns filled in and its cells elsewhere, and garbage beside them (spec 020 FR1, FR2). Whoever made the table is not trusted.
-/

namespace Facts.Exact

open Ecma Ecma.Machine EcmaEngine

/-- Where each cell is, and the way back. -/
structure Table where
  to : Array Nat
  back : Array Nat

namespace Table

/-- Where a cell is that a table names, and where one is that comes after them. -/
def addr (t : Table) (size : Nat) (r : Nat) : Nat :=
  match t.to[r]? with
  | some s => s
  | none => size + (r - t.to.size)

/-- Each address of the table is below `size`, and leads back. -/
def goesBack (t : Table) (size : Nat) : Bool :=
  (List.range t.to.size).all fun r => match t.to[r]? with
    | some s => Nat.blt s size && decide (t.back[s]? = some r)
    | none => false

theorem goesBack_spec {t : Table} {size : Nat} (h : t.goesBack size = true) {r s : Nat} (hr : t.to[r]? = some s) : s < size ∧ t.back[s]? = some r := by
  have hlt : r < t.to.size := (Array.getElem?_eq_some_iff.1 hr).1
  have := List.all_eq_true.1 h r (List.mem_range.2 hlt)
  rw [hr] at this
  simpa only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] using this

theorem addr_of {t : Table} {size r s : Nat} (hr : t.to[r]? = some s) : t.addr size r = s := by unfold addr; rw [hr]

theorem addr_after {t : Table} {size r : Nat} (hr : t.to[r]? = none) : t.to.size ≤ r ∧ t.addr size r = size + (r - t.to.size) :=
  ⟨Array.getElem?_eq_none_iff.1 hr, by unfold addr; rw [hr]⟩

theorem addr_inj {t : Table} {size : Nat} (h : t.goesBack size = true) {a b : Nat} (e : t.addr size a = t.addr size b) : a = b := by
  cases ha : t.to[a]? with
  | some s =>
    obtain ⟨hs, back⟩ := goesBack_spec h ha
    rw [addr_of ha] at e
    cases hb : t.to[b]? with
    | some s' =>
      rw [addr_of hb] at e
      rw [e, (goesBack_spec h hb).2] at back
      exact (Option.some.inj back).symm
    | none => rw [(addr_after hb).2] at e; omega
  | none =>
    obtain ⟨hs, ea⟩ := addr_after (size := size) ha
    rw [ea] at e
    cases hb : t.to[b]? with
    | some s' => have hs' := (goesBack_spec h hb).1; rw [addr_of hb] at e; omega
    | none => obtain ⟨hb', eb⟩ := addr_after (size := size) hb; rw [eb] at e; omega

/-- The filling of a table, with what the unknowns are, what the marks hide, and the names of which nothing is said. -/
def filling (t : Table) (size : Nat) (h : t.goesBack size = true) (unknown : Ref → Option (LanguageValue sorts)) (marks : Nat → Option (Thing sorts) := fun _ => none)
    (unsaid : Ref → Text → Bool := fun _ _ => false) : Filling sorts where
  addr := t.addr size
  addr_inj e := .inl (addr_inj h e)
  unknown := unknown
  marks := marks
  unsaid := unsaid

end Table

/-- Whether a cell is the one at `r` with its unknowns filled in. No key may be a Symbol that can be at one address with others (`Filling.shared`), and that isn't looked at here. -/
def cellFits (F : Filling sorts) (r : Ref) (c d : Cell) : Bool :=
  decide (d.kind = c.kind) && decide (others (F.hidden r) d.fields = F.fields (others (F.hidden r) c.fields)) && decide (d.elems.toList = c.elems.toList.map F.val) &&
    decide (others (isNamed (F.unsaid r)) d.props.toList = (others (isNamed (F.unsaid r)) c.props.toList).map fun p => (F.key p.1, F.property p.2)) &&
    decide (others (F.unsaid r) d.bindings.toList = (others (F.unsaid r) c.bindings.toList).map fun p => (p.1, F.binding p.2)) && decide (d.suspended = c.suspended.map F.frame)

theorem cellFits_spec {F : Filling sorts} {r : Ref} {c d : Cell} (keys : ∀ p ∈ c.props.toList, F.sharesKey p.1 = false) (h : cellFits F r c d = true) : CellFilled F r c d := by
  simp only [cellFits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hk, hf⟩, he⟩, hp⟩, hb⟩, hs⟩ := h
  exact ⟨hk, hf, he, .of_others keys hp, hb, hs, keys⟩

/-- Whether what is at an address fits. -/
def atFits (F : Filling sorts) (r : Ref) : Option Cell → Option Cell → Bool
  | none, none => true
  | some c, some d => cellFits F r c d
  | _, _ => false

theorem atFits_spec {F : Filling sorts} (alone : ∀ r, F.shared r = false) {r : Ref} : ∀ {c d : Option Cell}, atFits F r c d = true → AtFilled F r c d
  | none, none, _ => .none
  | some _, some _, h => .some (cellFits_spec (fun p _ => by cases p.1 <;> first | rfl | exact alone _) h)
  | none, some _, h => by cases h
  | some _, none, h => by cases h

/-- Whether each cell of `σ` is in `τ` where `F` says. -/
def storeFits (F : Filling sorts) (σ τ : Store) : Bool := (List.range σ.size).all fun r => atFits F r (σ.cell? r) (τ.cell? (F.addr r))

theorem storeFits_spec {t : Table} {σ τ : Store} (hs : t.to.size = σ.size) (h : t.goesBack τ.size = true) {u : Ref → Option (LanguageValue sorts)}
    {m : Nat → Option (Thing sorts)} {n : Ref → Text → Bool} (hf : storeFits (t.filling τ.size h u m n) σ τ = true) : Filled (t.filling τ.size h u m n) σ τ := by
  have next (k : Nat) : (t.filling τ.size h u m n).addr (σ.size + k) = τ.size + k := by
    have e := (Table.addr_after (t := t) (size := τ.size) (r := σ.size + k) (Array.getElem?_eq_none_iff.2 (by omega))).2
    show t.addr τ.size (σ.size + k) = τ.size + k
    rw [e]; omega
  refine ⟨next, fun _ => rfl, fun (r : Nat) => ?_⟩
  by_cases hr : r < σ.size
  · exact atFits_spec (fun _ => rfl) (List.all_eq_true.1 hf r (List.mem_range.2 hr))
  · obtain ⟨k, rfl⟩ : ∃ k, r = σ.size + k := ⟨r - σ.size, by omega⟩
    rw [next, show σ.cell? (σ.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _),
      show τ.cell? (τ.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _)]
    exact .none

end Facts.Exact
