import Facts.Compose
import Facts.Grows

/-!
# What a filling has to say

A configuration has finitely many addresses and unknowns in it, and only what a filling says of these matters. So it can be another one elsewhere: after the real run has
made something of its own (garbage, here), the cells that come next are elsewhere (`Filled.later`); and an unknown that isn't there yet can be any value (`Filled.agree`).
`Knowledge.within` checks that the addresses are below a bound (spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine

section
variable {S : Sorts}

mutual
/-- Whether each address in a value is below `n`, and the number of each mark that hides something, too. Of the other unknowns it isn't asked. -/
def Knowledge.within (K : Knowledge S) (n : Nat) : Val S → Bool
  | .sym r => (K.shape r).isSome || Nat.blt r n
  | .obj r | .list r | .record r | .node r _ => Nat.blt r n
  | .completion _ v w => K.within n v && K.within n w
  | .closure _ vs | .rest vs => K.withins n vs
  | .prop o k => Nat.blt o n && K.within n k
  | .real x => match marked x with
    | some r => (K.marks r).isIn n r
    | none => true
  | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .math _ | .enum _ | .alg _ | .text _ | .charSet _ | .interval _ _ _ | .absent => true
def Knowledge.withins (K : Knowledge S) (n : Nat) : List (Val S) → Bool
  | [] => true
  | v :: vs => K.within n v && K.withins n vs
end

def Knowledge.withinKey (n : Nat) : Key S → Bool
  | .str _ => true
  | .sym r => Nat.blt r n

variable (K : Knowledge S) (n : Nat)

def Knowledge.withinProperty : Property S → Bool
  | .data v _ _ _ => K.within n v.val
  | .accessor g s _ _ => K.within n g.val && K.within n s.val

def Knowledge.withinBinding : Binding S → Bool
  | .direct v _ _ _ => K.within n v.val
  | .uninitialized _ _ _ => true
  | .indirect m _ => K.within n m

def Knowledge.withinFrame : Frame S → Bool
  | .alg _ _ L _ => K.withins n L.toList
  | .resumed c _ => Nat.blt c n

/-- Two fillings say the same of the addresses below `n` and of the unknowns. The second one can say less of what is under which name. -/
structure Agree (F G : Filling S) : Prop where
  addr : ∀ r : Nat, r < n → F.addr r = G.addr r
  sym : ∀ r : Nat, (K.shape r).isSome = true ∨ r < n → F.val (.sym r) = G.val (.sym r)
  marks : ∀ r : Nat, (K.marks r).isIn n r = true → F.marks r = G.marks r := by intros; rfl
  unsaid : ∀ r s, F.unsaid r s = true → G.unsaid r s = true := by exact fun _ _ h => h
  secret : ∀ r, F.secret r = true → G.secret r = true := by exact fun _ h => h

variable {K n} {F G : Filling S}

namespace Agree
variable (h : Agree K n F G)
include h

mutual
theorem val : ∀ {v : Val S}, K.within n v = true → F.val v = G.val v
  | .sym r, hv => h.sym r (by simpa only [Knowledge.within, Bool.or_eq_true, Nat.blt_eq] using hv)
  | .obj r, hv | .list r, hv | .record r, hv | .node r _, hv => by
    have := h.addr r (by simpa only [Knowledge.within, Nat.blt_eq] using hv)
    simp only [Filling.val, this]
  | .completion t v w, hv => by
    simp only [Knowledge.within, Bool.and_eq_true] at hv
    simp only [Filling.val, val hv.1, val hv.2]
  | .closure a vs, hv => by simp only [Knowledge.within] at hv; simp only [Filling.val, vals hv]
  | .rest vs, hv => by simp only [Knowledge.within] at hv; simp only [Filling.val, vals hv]
  | .prop o k, hv => by
    simp only [Knowledge.within, Bool.and_eq_true, Nat.blt_eq] at hv
    simp only [Filling.val, val hv.2, h.addr o hv.1]
  | .real x, hv => by
    have same : F.behind x = G.behind x := by
      unfold Filling.behind
      unfold Knowledge.within at hv
      cases hm : marked x with
      | none => rfl
      | some r => rw [hm] at hv; exact h.marks r hv
    simp only [Filling.val, same]
  | .undefined, _ | .null, _ | .bool _, _ | .str _, _ | .num _, _ | .big _, _ | .math _, _ | .enum _, _ | .alg _, _ | .text _, _ | .charSet _, _
  | .interval _ _ _, _ | .absent, _ => rfl
theorem vals : ∀ {vs : List (Val S)}, K.withins n vs = true → F.vals vs = G.vals vs
  | [], _ => rfl
  | v :: vs, hv => by
    simp only [Knowledge.withins, Bool.and_eq_true] at hv
    simp only [Filling.vals, val hv.1, vals hv.2]
end

theorem map {vs : List (Val S)} (hv : K.withins n vs = true) : vs.map F.val = vs.map G.val := by rw [← F.vals_eq, ← G.vals_eq, h.vals hv]

theorem lang {v : LanguageValue S} (hv : K.within n v.val = true) : F.lang v = G.lang v := LanguageValue.same (h.val hv)

theorem key {k : Key S} (hk : Knowledge.withinKey n k = true) : F.key k = G.key k := by
  cases k with
  | str s => rfl
  | sym r => exact congrArg Key.sym (h.addr r (by simpa only [Knowledge.withinKey, Nat.blt_eq] using hk))

theorem property {p : Property S} (hp : K.withinProperty n p = true) : F.property p = G.property p := by
  cases p with
  | data v w e c => simp only [Filling.property, h.lang hp]
  | accessor g s e c =>
    simp only [Knowledge.withinProperty, Bool.and_eq_true] at hp
    simp only [Filling.property, h.lang hp.1, h.lang hp.2]

theorem binding {b : Binding S} (hb : K.withinBinding n b = true) : F.binding b = G.binding b := by
  cases b with
  | direct v m s d => simp only [Filling.binding, h.lang hb]
  | uninitialized m s d => rfl
  | indirect m x => simp only [Filling.binding, h.val hb]

theorem frame {f : Frame S} (hf : K.withinFrame n f = true) : F.frame f = G.frame f := by
  cases f with
  | alg id pc L d => simp only [Filling.frame, Filling.locals, h.map hf]
  | resumed c d => simp only [Filling.frame, h.addr c (by simpa only [Knowledge.withinFrame, Nat.blt_eq] using hf)]

theorem frames {fs : List (Frame S)} (hf : fs.all (K.withinFrame n) = true) : fs.map F.frame = fs.map G.frame :=
  List.map_congr_left fun f hm => h.frame (List.all_eq_true.1 hf f hm)

theorem fields {fs : List (Name × Val S)} (hf : fs.all (fun p => K.within n p.2) = true) : F.fields fs = G.fields fs :=
  List.map_congr_left fun p hm => by rw [h.val (List.all_eq_true.1 hf p hm)]

end Agree

/-- Where an address is, when the ones from `n` on are at `m` and after. -/
def laterAddr (f : Nat → Nat) (n m r : Nat) : Nat := if r < n then f r else m + (r - n)

theorem laterAddr_inj {f : Nat → Nat} {s : Nat → Bool} (hf : ∀ a b, f a = f b → a = b ∨ (s a = true ∧ s b = true)) {n m : Nat} (h : ∀ r, r < n → f r < m) {a b : Nat}
    (e : laterAddr f n m a = laterAddr f n m b) : a = b ∨ (s a = true ∧ s b = true) := by
  have ha := h a
  have hb := h b
  unfold laterAddr at e
  split at e <;> split at e
  · exact hf a b e
  · next h₁ _ => have := ha h₁; omega
  · next _ h₂ => have := hb h₂; omega
  · left; omega

theorem laterAddr_below (f : Nat → Nat) {n m r : Nat} (h : r < n) : laterAddr f n m r = f r := ite_eq_left h

theorem laterAddr_above (f : Nat → Nat) (n m k : Nat) : laterAddr f n m (n + k) = m + k := by
  unfold laterAddr
  rw [ite_eq_right (show ¬ n + k < n by omega)]; omega

/-- The second filling says the same as the first one, but for where the cells are. -/
structure Filling.Moved (F G : Filling S) : Prop where
  unknown : G.unknown = F.unknown
  marks : G.marks = F.marks
  unsaid : G.unsaid = F.unsaid
  shared : G.shared = F.shared
  stays : G.stays = F.stays
  secret : G.secret = F.secret
  both : G.both = F.both

theorem Filling.Moved.refl (F : Filling S) : F.Moved F := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Filling.Moved.trans {F G H : Filling S} (h : F.Moved G) (h' : G.Moved H) : F.Moved H :=
  ⟨h'.unknown.trans h.unknown, h'.marks.trans h.marks, h'.unsaid.trans h.unsaid, h'.shared.trans h.shared, h'.stays.trans h.stays, h'.secret.trans h.secret, h'.both.trans h.both⟩

theorem Filling.Moved.fixed {F G : Filling S} (h : F.Moved G) (r : Ref) : G.fixed r = F.fixed r := by unfold Filling.fixed; rw [h.shared, h.stays]

/-- The filling that has all addresses from `n` on elsewhere, from `m` on. -/
def Filling.later (F : Filling S) (n m : Nat) (h : ∀ r : Nat, r < n → (F.addr r : Nat) < m) : Filling S where
  addr := laterAddr F.addr n m
  shared := F.shared
  stays := F.stays
  addr_inj := laterAddr_inj (s := F.shared) (fun _ _ e => F.addr_inj e) h
  unknown := F.unknown
  marks := F.marks
  unsaid := F.unsaid
  secret := F.secret
  both := F.both
  pure := F.pure

end

/-! ## Stores -/

namespace Exact

open EcmaEngine

variable (K : Knowledge sorts) (n : Nat)

def withinCell (c : Cell) : Bool :=
  c.fields.all (fun p => K.within n p.2) && K.withins n c.elems.toList && c.props.toList.all (fun p => Knowledge.withinKey n p.1 && K.withinProperty n p.2) &&
    c.bindings.toList.all (fun p => K.withinBinding n p.2) && c.suspended.all (K.withinFrame n)

/-- Whether no cell of a store leads out of it. -/
def withinStore (σ : Store) : Bool := (List.range σ.size).all fun r => match σ.cell? r with | some c => withinCell K n c | none => true

variable {K n} {F G : Filling sorts} {σ τ τ' : Store}

theorem withinStore_spec (h : withinStore K n σ = true) {r : Ref} {c : Cell} (hc : σ.cell? r = some c) : withinCell K n c = true := by
  by_cases hr : (r : Nat) < σ.size
  · have := List.all_eq_true.1 h r (List.mem_range.2 hr)
    rw [hc] at this; exact this
  · rw [show σ.cell? r = none from Memory.get?_none _ (Nat.le_of_not_lt hr)] at hc; cases hc

theorem CellFilled.agree (hA : Agree K n F G) {r : Ref} {c d : Cell} (keys : ∀ p ∈ c.props.toList, G.sharesKey p.1 = false) (hc : withinCell K n c = true) (h : CellFilled F r c d) :
    CellFilled G r c d := by
  simp only [withinCell, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := hc
  refine ⟨h.kind, ?_, ?_, ?_, ?_, ?_, keys⟩
  · have less : ∀ f, F.hidden r f = true → G.hidden r f = true := fun f hf => by
      obtain ⟨hr, hf⟩ := Bool.and_eq_true_iff.1 hf
      exact Bool.and_eq_true_iff.2 ⟨hA.secret r hr, hf⟩
    rw [← others_of_less less, h.fields, others_fields, others_of_less less]
    exact hA.fields (List.all_eq_true.2 fun p hp => List.all_eq_true.1 h₁ p (List.mem_filter.1 hp).1)
  · rw [h.elems, hA.map h₂]
  · have said (p : Key sorts × Property sorts) (hp : p ∈ c.props.toList) := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h₃ p hp)
    exact h.props.of_less (hA.unsaid r) (fun p hp => hA.key (said p hp).1) (fun p hp => hA.property (said p hp).2) keys
  · rw [← others_of_less (hA.unsaid r), h.bindings]
    refine (others_map (g := id) (f := F.binding) (fun _ => rfl) _).trans ?_
    rw [others_of_less (hA.unsaid r)]
    exact List.map_congr_left fun p hm => by rw [hA.binding (List.all_eq_true.1 h₄ p (List.mem_filter.1 hm).1)]; rfl
  · rw [h.suspended, hA.frames h₅]

/-- A key that is alone stays so, when no more cells are shared. -/
theorem sharesKey_less (hs : ∀ r, G.shared r = true → F.shared r = true) {k : Key sorts} (alone : F.sharesKey k = false) : G.sharesKey k = false := by
  cases k with
  | str => rfl
  | sym s =>
    cases h : G.shared s with
    | false => exact h
    | true => rw [show F.sharesKey (.sym s) = F.shared s from rfl, hs s h] at alone; cases alone

/-- Every cell of the small store is in the other one. -/
theorem Filled.addr_lt (h : Filled F σ τ) {r : Nat} (hr : r < σ.size) : (F.addr r : Nat) < τ.size := by
  refine Nat.lt_of_not_le fun hle => ?_
  have e := h.next (F.addr r - τ.size)
  have : (F.addr (σ.size + (F.addr r - τ.size)) : Nat) = F.addr r := by rw [e]; show τ.size + ((F.addr r : Nat) - τ.size) = F.addr r; omega
  -- a cell that comes later is alone, so no other one is at its address
  have := (F.addr_alone (S := sorts) (F.shared_of_fixed (h.alone _)) this.symm).symm
  have h₂ : σ.size + ((F.addr r : Nat) - τ.size) = r := this
  omega

/-- spec 025 FR5: when the real store got more that nothing of ours leads to, the cells that come next are elsewhere, and nothing else changes. -/
theorem Filled.later (h : Filled F σ τ) (hg : Grows τ τ') (hw : withinStore K σ.size σ = true)
    (hs : ∀ r : Nat, (K.shape r).isSome = true → F.unknown r ≠ none) :
    ∃ G : Filling sorts, F.Moved G ∧ Agree K σ.size F G ∧ Filled G σ τ' := by
  have lt : ∀ r : Nat, r < σ.size → (F.addr r : Nat) < τ'.size := fun r hr => Nat.lt_of_lt_of_le (h.addr_lt hr) hg.size
  have below (r : Nat) (hr : r < σ.size) : (F.later σ.size τ'.size lt).addr r = F.addr r := laterAddr_below F.addr hr
  have above (k : Nat) : (F.later σ.size τ'.size lt).addr (σ.size + k) = τ'.size + k := laterAddr_above F.addr σ.size τ'.size k
  have hA : Agree K σ.size F (F.later σ.size τ'.size lt) := by
    refine ⟨fun r hr => (below r hr).symm, fun r hr => ?_, fun _ _ => rfl, fun _ _ h => h, fun _ h => h⟩
    cases hu : F.unknown r with
    | some w => rw [F.val_sym_unknown hu, (F.later σ.size τ'.size lt).val_sym_unknown (r := r) hu]
    | none =>
      rcases hr with hr | hr
      · exact absurd hu (hs r hr)
      · rw [F.val_sym hu, (F.later σ.size τ'.size lt).val_sym (r := r) hu, below r hr]
  refine ⟨F.later σ.size τ'.size lt, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hA, above, h.alone, fun (r : Nat) => ?_⟩
  by_cases hr : r < σ.size
  · rw [below r hr, hg.same _ (h.addr_lt hr)]
    have hc := h.cells r
    revert hc
    cases hσ : σ.cell? r with
    | none => intro hc; cases hd : τ.cell? (F.addr r) <;> rw [hd] at hc <;> cases hc; exact .none
    | some c =>
      intro hc
      cases hd : τ.cell? (F.addr r) <;> rw [hd] at hc <;> cases hc
      next hc => exact .some (hc.agree hA hc.keys (withinStore_spec hw hσ))
  · obtain ⟨k, rfl⟩ : ∃ k, r = σ.size + k := ⟨r - σ.size, by omega⟩
    rw [above, show σ.cell? (σ.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _),
      show τ'.cell? (τ'.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _)]
    exact .none

/-- An unknown that is not in the store can be another value. No more cells can be shared, and those that come later may change. -/
theorem Filled.agree (h : Filled F σ τ) (hA : Agree K n F G) (ha : F.addr = G.addr) (hs : ∀ r, G.shared r = true → F.shared r = true) (new : ∀ k, G.fixed (σ.size + k) = false) (hw : withinStore K n σ = true) : Filled G σ τ where
  next k := by rw [← ha]; exact h.next k
  alone := new
  cells r := by
    have hc := h.cells r
    rw [← ha]
    revert hc
    cases hσ : σ.cell? r with
    | none => intro hc; cases hd : τ.cell? (F.addr r) <;> rw [hd] at hc <;> cases hc; exact .none
    | some c =>
      intro hc
      cases hd : τ.cell? (F.addr r) <;> rw [hd] at hc <;> cases hc
      next hc => exact .some (hc.agree hA (fun p hp => sharesKey_less hs (hc.keys p hp)) (withinStore_spec hw hσ))

end Exact

end Facts
