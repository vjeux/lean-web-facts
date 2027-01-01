import Facts.Follow

/-!
# Two objects that are one in the other run

One run can make an object where the other one takes an earlier one with the same contents, as a program does that remembers what it has made. From then on two cells here are one there.
Whoever only reads them doesn't see that. Whoever changes one of them, or asks whether they are the same, would, so such a step is refused (`Filling.shared`, spec 025 FR2).

`Filled.sharing` says when that can begin. Between two steps, the store here gets some more cells, and each of them is what the other store has somewhere already. From there on `step_goes`
holds with `Filling.sharing`, and with the same knowledge, if it also says which cells are shared (`Filling.Knows.sharing`). What was known of older cells and of unknowns stays as it is
(`sharing_agree`), and what is made after that is at an address of its own, as always.
-/

namespace Facts

open Ecma Ecma.Machine

/-- Where each cell is, when those from `n` up to `m` are at the addresses `to`, and all that come later at `size` and after. -/
def sharedAddr (f to : Nat → Nat) (n m size r : Nat) : Nat := if r < n then f r else if r < m then to r else size + (r - m)

section
variable {f to : Nat → Nat} {n m size : Nat}

theorem sharedAddr_old {r : Nat} (h : r < n) : sharedAddr f to n m size r = f r := ite_eq_left h

theorem sharedAddr_new {r : Nat} (h : n ≤ r) (h' : r < m) : sharedAddr f to n m size r = to r := by
  unfold sharedAddr; rw [ite_eq_right (Nat.not_lt.2 h), ite_eq_left h']

theorem sharedAddr_later (h : n ≤ m) (k : Nat) : sharedAddr f to n m size (m + k) = size + k := by
  unfold sharedAddr; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega

/-- Of two cells at one address, both can be shared. -/
theorem sharedAddr_lt {s shared : Nat → Bool} (hf : ∀ a b, f a = f b → a = b ∨ (s a = true ∧ s b = true)) (more : n ≤ m) (old : ∀ r, r < n → f r < size)
    (new : ∀ r, n ≤ r → r < m → to r < size) (stays : ∀ r, s r = true → shared r = true)
    (apart : ∀ a b, a < b → n ≤ b → b < m → sharedAddr f to n m size a = to b → shared a = true ∧ shared b = true) {a b : Nat} (lt : a < b)
    (e : sharedAddr f to n m size a = sharedAddr f to n m size b) : b < m ∧ shared a = true ∧ shared b = true := by
  by_cases hb : b < n
  · rw [sharedAddr_old hb, sharedAddr_old (Nat.lt_trans lt hb)] at e
    rcases hf a b e with h | ⟨ha, hb'⟩
    · omega
    · exact ⟨by omega, stays a ha, stays b hb'⟩
  · by_cases hb' : b < m
    · rw [sharedAddr_new (Nat.le_of_not_lt hb) hb'] at e
      exact ⟨hb', apart a b lt (Nat.le_of_not_lt hb) hb' e⟩
    · have ho := old a
      have hn := new a
      unfold sharedAddr at e
      split at e <;> (repeat' split at e) <;> omega

end

section
variable {S : Sorts}

/-- The cells from `n` up to `m` can be at the addresses `to`, where there are cells already: two are at one address only if both are `shared`, and so is what was at one address with
others before. -/
structure Filling.CanShare (F : Filling S) (n m size : Nat) (to : Nat → Nat) (shared : Nat → Bool) : Prop where
  more : n ≤ m
  old : ∀ r : Nat, r < n → (F.addr r : Nat) < size
  new : ∀ r, n ≤ r → r < m → to r < size
  stays : ∀ r : Nat, F.shared r = true → shared r = true
  apart : ∀ a b, a < b → n ≤ b → b < m → sharedAddr F.addr to n m size a = to b → shared a = true ∧ shared b = true

/-- The filling that has them there. -/
def Filling.sharing (F : Filling S) {n m size : Nat} {to : Nat → Nat} {shared : Nat → Bool} (can : F.CanShare n m size to shared) : Filling S where
  addr := sharedAddr F.addr to n m size
  shared := fun r : Nat => decide (r < m) && shared r
  addr_inj := by
    intro a b e
    have hf : ∀ a b : Nat, F.addr a = F.addr b → a = b ∨ (F.shared a = true ∧ F.shared b = true) := fun _ _ => F.addr_inj
    rcases Nat.lt_trichotomy a b with lt | h | lt
    · obtain ⟨h, ha, hb⟩ := sharedAddr_lt hf can.more can.old can.new can.stays can.apart lt e
      exact .inr ⟨by rw [decide_eq_true (Nat.lt_trans lt h), ha]; rfl, by rw [decide_eq_true h, hb]; rfl⟩
    · exact .inl h
    · obtain ⟨h, hb, ha⟩ := sharedAddr_lt hf can.more can.old can.new can.stays can.apart lt e.symm
      exact .inr ⟨by rw [decide_eq_true h, ha]; rfl, by rw [decide_eq_true (Nat.lt_trans lt h), hb]; rfl⟩
  unknown := F.unknown
  marks := F.marks
  unsaid := F.unsaid
  secret := F.secret

end

/-! ## What is known -/

/-- What was known is still right, when it also says which cells are shared. -/
theorem Filling.Knows.sharing {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} (hF : F.Knows K) (hK : K.Closed) {n m size : Nat} {to : Nat → Nat} {shared : Nat → Bool}
    (can : F.CanShare n m size to shared) : (F.sharing can).Knows { K with shared := some shared } :=
  hF.of_stores (G := F.sharing can) (unsaid := K.unsaid) (shared := some shared) (stays := K.stays) hK rfl rfl (fun r s h => hF.unsaid r s h) (fun _ h => (Bool.and_eq_true_iff.1 h).2) nofun
    (fun r h => hF.secret r h) nofun

/-- From what is known nothing else is made than before. -/
theorem Knowledge.Closed.sharing {M : Model} {K : Knowledge M.toSorts} (hK : K.Closed) (shared : Option (Ref → Bool)) : ({ K with shared } : Knowledge M.toSorts).Closed := by
  intro op vs v h
  have shape (v : Value M) : ({ K with shared } : Knowledge M.toSorts).shapeOf v = K.shapeOf v := by cases v <;> rfl
  have shapes (vs : List (Value M)) : ({ K with shared } : Knowledge M.toSorts).shapesOf vs = K.shapesOf vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [Knowledge.shapesOf, shape, ih]
  have settled : ({ K with shared } : Knowledge M.toSorts).settled v = K.settled v := by cases v <;> rfl
  rw [shapes, settled]; exact hK op vs v h

/-! ## Stores -/

namespace Exact

open EcmaEngine

variable {K : Knowledge sorts} {F : Filling sorts} {σ σ' τ : Store}

/-- Nothing that was there before is another thing now. -/
theorem sharing_agree {n m size : Nat} {to : Nat → Nat} {shared : Nat → Bool} (can : F.CanShare n m size to shared) (hs : ∀ r : Nat, (K.shape r).isSome = true → F.unknown r ≠ none) :
    Agree K n F (F.sharing can) := by
  have below (r : Nat) (hr : r < n) : (F.sharing can).addr r = F.addr r := sharedAddr_old hr
  refine ⟨fun r hr => (below r hr).symm, fun r hr => ?_, fun _ _ => rfl, fun _ _ h => h, fun _ h => h⟩
  cases hu : F.unknown r with
  | some w => rw [F.val_sym_unknown hu, (F.sharing can).val_sym_unknown (r := r) hu]
  | none =>
    rcases hr with hr | hr
    · exact absurd hu (hs r hr)
    · rw [F.val_sym hu, (F.sharing can).val_sym (r := r) hu, below r hr]

/-- Each cell that this store has is where the filling says. -/
theorem Filled.of_sharing {n : Nat} {to : Nat → Nat} {shared : Nat → Bool} (can : F.CanShare n σ'.size τ.size to shared)
    (cells : ∀ r : Nat, r < σ'.size → AtFilled (F.sharing can) r (σ'.cell? r) (τ.cell? ((F.sharing can).addr r))) : Filled (F.sharing can) σ' τ := by
  have later (k : Nat) : (F.sharing can).addr (σ'.size + k) = τ.size + k := sharedAddr_later can.more k
  refine ⟨later, fun k => ?_, fun (r : Nat) => ?_⟩
  · show ((decide (σ'.size + k < σ'.size) && shared (σ'.size + k)) || false) = false
    rw [decide_eq_false (by omega)]; rfl
  by_cases hr : r < σ'.size
  · exact cells r hr
  · obtain ⟨k, rfl⟩ : ∃ k, r = σ'.size + k := ⟨r - σ'.size, by omega⟩
    rw [later, show σ'.cell? (σ'.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _), show τ.cell? (τ.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _)]
    exact .none

/-- spec 025 FR2: the store here gets more cells, and each of them is what the other store has somewhere already, at `to`. Then that is this store, too, with its unknowns filled in. No
Symbol that is the key of a property can be shared. -/
theorem Filled.sharing (h : Filled F σ τ) (hg : Grows σ σ') (hw : withinStore K σ.size σ = true) (hs : ∀ r : Nat, (K.shape r).isSome = true → F.unknown r ≠ none) {to : Nat → Nat}
    {shared : Nat → Bool} (can : F.CanShare σ.size σ'.size τ.size to shared) (keys : ∀ r c, σ.cell? r = some c → ∀ p ∈ c.props.toList, (F.sharing can).sharesKey p.1 = false)
    (cells : ∀ r : Nat, σ.size ≤ r → r < σ'.size → AtFilled (F.sharing can) r (σ'.cell? r) (τ.cell? (to r))) : Filled (F.sharing can) σ' τ := by
  refine .of_sharing can fun (r : Nat) hr' => ?_
  by_cases hr : r < σ.size
  · rw [show (F.sharing can).addr r = F.addr r from sharedAddr_old hr, hg.same r hr]
    have hc := h.cells r
    revert hc
    cases hσ : σ.cell? r with
    | none => intro hc; cases hd : τ.cell? (F.addr r) <;> rw [hd] at hc <;> cases hc; exact .none
    | some c =>
      intro hc
      cases hd : τ.cell? (F.addr r) <;> rw [hd] at hc <;> cases hc
      next hc => exact .some (hc.agree (sharing_agree can hs) (keys r c hσ) (withinStore_spec hw hσ))
  · rw [show (F.sharing can).addr r = to r from sharedAddr_new (Nat.le_of_not_lt hr) hr']
    exact cells r (Nat.le_of_not_lt hr) hr'

end Exact

end Facts
