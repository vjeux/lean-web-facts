import EcmaEngine.Answers
import Facts.Said

/-!
# The store with its unknowns filled in

`Fills F R` says what the proofs about primitives need of a model: a relation `R` between a store with unknowns and one
where they are filled in, that every operation of the model keeps, and that says what each operation reads. `Filled` is that
relation for lean-web's exact store, and `fills_of` the proof, when what the implementation answers goes along, too (`Facts.Answers`).
-/

namespace Facts

open Ecma Ecma.Machine

/-- What an implementation answers (`Ops.implementation`) beside what it answers with the unknowns filled in: the value and the store go along, where there is no answer there is
none, and where something is missing the same is. -/
inductive AnswerFilled {S : Sorts} {Store : Type} (F : Filling S) (R : Store → Store → Prop) :
    Option (Except Name (Val S × Store)) → Option (Except Name (Val S × Store)) → Prop where
  | none : AnswerFilled F R .none .none
  | ok {v : Val S} {σ τ : Store} (h : R σ τ) : AnswerFilled F R (.some (.ok (v, σ))) (.some (.ok (F.val v, τ)))
  | error {what : Name} : AnswerFilled F R (.some (.error what)) (.some (.error what))

/-- No unknown is in a Record, or in one that it has: in a date, or in a date and a time that a Record has together. An implementation reads nothing else in the store. -/
def KnownRecord {S : Sorts} (F : Filling S) (field : Ref → Name → Val S) (v : Val S) : Prop :=
  ∀ r, v = .record r → ∀ f, F.isUnknown (field r f) = false ∧ ∀ s, field r f = .record s → ∀ g, F.isUnknown (field s g) = false

/-- What the operations of a model do with unknowns: `R σ τ` when `τ` is `σ` with its unknowns filled in, each cell at the
address where it really is. Of a field, a property and a binding something is said only where the store with unknowns says it. Only a cell that may change (`Filling.fixed`), and a new one may. What the
implementation is asked goes along, too, when no argument is an unknown, and none is in the Records that it reads. -/
structure Fills (M : Model) (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) : Prop where
  kind : ∀ {σ τ} r, R σ τ → M.kind τ (F.addr r) = M.kind σ r
  field : ∀ {σ τ} r f, R σ τ → F.hidden r f = false → M.field τ (F.addr r) f = F.val (M.field σ r f)
  fields : ∀ {σ τ} r, R σ τ → F.secret r = false → M.fields τ (F.addr r) = F.fields (M.fields σ r)
  elems : ∀ {σ τ} r, R σ τ → M.elems τ (F.addr r) = (M.elems σ r).map F.val
  prop : ∀ {σ τ} r k, R σ τ → isNamed (F.unsaid r) k = false → M.prop τ (F.addr r) (F.key k) = (M.prop σ r k).map F.property
  propKeys : ∀ {σ τ} r, R σ τ → (∀ s, F.unsaid r s = false) → M.propKeys τ (F.addr r) = (M.propKeys σ r).map F.key
  props : ∀ {σ τ} r, R σ τ → (∀ s, F.unsaid r s = false) → M.props τ (F.addr r) = (M.props σ r).map fun p => (F.key p.1, F.property p.2)
  binding : ∀ {σ τ} r n, R σ τ → F.unsaid r n = false → M.binding τ (F.addr r) n = (M.binding σ r n).map F.binding
  bindings : ∀ {σ τ} r, R σ τ → (∀ s, F.unsaid r s = false) → M.bindings τ (F.addr r) = (M.bindings σ r).map fun p => (p.1, F.binding p.2)
  suspended : ∀ {σ τ} r, R σ τ → M.suspended τ (F.addr r) = (M.suspended σ r).map F.frame
  alloc_ref : ∀ {σ τ} k fs, R σ τ → (M.alloc τ k (F.fields fs)).1 = F.addr (M.alloc σ k fs).1
  alloc : ∀ {σ τ} k fs, R σ τ → R (M.alloc σ k fs).2 (M.alloc τ k (F.fields fs)).2
  alloc_alone : ∀ {σ τ} k fs, R σ τ → F.fixed (M.alloc σ k fs).1 = false
  setField : ∀ {σ τ} r f v, R σ τ → F.fixed r = false → R (M.setField σ r f v) (M.setField τ (F.addr r) f (F.val v))
  setElems : ∀ {σ τ} r vs, R σ τ → F.fixed r = false → R (M.setElems σ r vs) (M.setElems τ (F.addr r) (vs.map F.val))
  extend : ∀ {σ τ} r other vs, R σ τ → F.fixed r = false → R (M.extend σ r other vs) (M.extend τ (F.addr r) (F.addr other) (vs.map F.val))
  setElem : ∀ {σ τ} r i v, R σ τ → F.fixed r = false → R (M.setElem σ r i v) (M.setElem τ (F.addr r) i (F.val v))
  push : ∀ {σ τ} r v, R σ τ → F.fixed r = false → R (M.push σ r v) (M.push τ (F.addr r) (F.val v))
  removeFirst : ∀ {σ τ} r, R σ τ → F.fixed r = false → R (M.removeFirst σ r) (M.removeFirst τ (F.addr r))
  setProp : ∀ {σ τ} r k p, R σ τ → F.fixed r = false → F.sharesKey k = false → R (M.setProp σ r k p) (M.setProp τ (F.addr r) (F.key k) (F.property p))
  removeProp : ∀ {σ τ} r k, R σ τ → F.fixed r = false → R (M.removeProp σ r k) (M.removeProp τ (F.addr r) (F.key k))
  setBinding : ∀ {σ τ} r n b, R σ τ → F.fixed r = false → R (M.setBinding σ r n b) (M.setBinding τ (F.addr r) n (F.binding b))
  removeBinding : ∀ {σ τ} r n, R σ τ → F.fixed r = false → R (M.removeBinding σ r n) (M.removeBinding τ (F.addr r) n)
  setSuspended : ∀ {σ τ} r fs, R σ τ → F.fixed r = false → R (M.setSuspended σ r fs) (M.setSuspended τ (F.addr r) (fs.map F.frame))
  implementation : ∀ {σ τ} what args, R σ τ → (∀ v ∈ args, F.isUnknown v = false) → (∀ v ∈ args, KnownRecord F (M.field σ) v) →
    AnswerFilled F R (M.implementation what args σ) (M.implementation what (args.map F.val) τ)

theorem foldl_keeps {Store β γ : Type} {R : Store → Store → Prop} {f : Store → β → Store} {g : Store → γ → Store} {to : β → γ}
    (hf : ∀ {σ τ} b, R σ τ → R (f σ b) (g τ (to b))) : ∀ (bs : List β) {σ τ : Store}, R σ τ → R (bs.foldl f σ) ((bs.map to).foldl g τ)
  | [], _, _, hR => hR
  | b :: bs, _, _, hR => foldl_keeps hf bs (hf b hR)

/-- The same, where each step has a condition. -/
theorem foldl_keeps_of {Store β γ : Type} {R : Store → Store → Prop} {P : β → Prop} {f : Store → β → Store} {g : Store → γ → Store} {to : β → γ}
    (hf : ∀ {σ τ} b, P b → R σ τ → R (f σ b) (g τ (to b))) : ∀ (bs : List β) {σ τ : Store}, (∀ b ∈ bs, P b) → R σ τ → R (bs.foldl f σ) ((bs.map to).foldl g τ)
  | [], _, _, _, hR => hR
  | b :: bs, _, _, hb, hR => foldl_keeps_of hf bs (fun b h => hb b (List.mem_cons_of_mem _ h)) (hf b (hb b List.mem_cons_self) hR)

namespace Fills

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} (h : Fills M F R)
include h

/-- Of a field that isn't secret something is always said. -/
theorem plain {σ τ : M.Store} (r : Ref) (f : Name) (hR : R σ τ) (hf : isSecret f = false := by rfl) : M.field τ (F.addr r) f = F.val (M.field σ r f) := h.field r f hR (F.hidden_plain hf r)

/-- Of every field something is said where both runs have to fail alike. -/
theorem field_both {σ τ : M.Store} (both : F.both = true) (r : Ref) (f : Name) (hR : R σ τ) : M.field τ (F.addr r) f = F.val (M.field σ r f) := h.field r f hR (F.both_hidden both r f)

/-- The same for `simp`, which finds out whether a name that is written out is secret (`notSecret`). -/
theorem said {σ τ : M.Store} (r : Ref) (f : Name) (hR : R σ τ) (hf : isSecret f = false) : M.field τ (F.addr r) f = F.val (M.field σ r f) := h.plain r f hR hf

theorem length {σ τ : M.Store} (r : Ref) (hR : R σ τ) : M.length τ (F.addr r) = M.length σ r := by
  rw [M.laws.length_eq, M.laws.length_eq, h.elems r hR, List.length_map]

theorem elem {σ τ : M.Store} (r : Ref) (i : Nat) (hR : R σ τ) : M.elem τ (F.addr r) i = (M.elem σ r i).map F.val := by
  rw [M.laws.elem_eq, M.laws.elem_eq, h.elems r hR, List.getElem?_map]

theorem setFields {σ τ : M.Store} (r : Ref) (fs : List (Name × Value M)) (hR : R σ τ) (alone : F.fixed r = false) :
    R (M.setFields σ r fs) (M.setFields τ (F.addr r) (F.fields fs)) := by
  rw [M.laws.setFields_eq, M.laws.setFields_eq]
  exact foldl_keeps (R := R) (fun p hR => h.setField r p.1 p.2 hR alone) fs hR

theorem setProps {σ τ : M.Store} (r : Ref) (ps : List (Key M.toSorts × Property M.toSorts)) (hR : R σ τ) (alone : F.fixed r = false) (hk : ∀ p ∈ ps, F.sharesKey p.1 = false) :
    R (M.setProps σ r ps) (M.setProps τ (F.addr r) (ps.map fun p => (F.key p.1, F.property p.2))) := by
  rw [M.laws.setProps_eq, M.laws.setProps_eq]
  exact foldl_keeps_of (R := R) (P := fun p => F.sharesKey p.1 = false) (fun p hk hR => h.setProp r p.1 p.2 hR alone hk) ps hk hR

end Fills

/-! ## The exact store -/

namespace Exact

open EcmaEngine

/-- What there is under other names than these. -/
def others {κ α : Type} (names : κ → Bool) (ps : List (κ × α)) : List (κ × α) := ps.filter fun p => !names p.1

/-- The cell that is at `r`, with its unknowns filled in. Of the names in `F.unsaid r` nothing is said. -/
structure CellFilled (F : Filling sorts) (r : Ref) (c d : Cell) : Prop where
  kind : d.kind = c.kind
  fields : others (F.hidden r) d.fields = F.fields (others (F.hidden r) c.fields)
  elems : d.elems.toList = c.elems.toList.map F.val
  props : SameProps F r c.props.toList d.props.toList
  bindings : others (F.unsaid r) d.bindings.toList = (others (F.unsaid r) c.bindings.toList).map fun p => (p.1, F.binding p.2)
  suspended : d.suspended = c.suspended.map F.frame
  /-- No key is a Symbol that can be at one address with others. -/
  keys : ∀ p ∈ c.props.toList, F.sharesKey p.1 = false

/-- The same of what there is at an address. -/
inductive AtFilled (F : Filling sorts) (r : Ref) : Option Cell → Option Cell → Prop where
  | none : AtFilled F r .none .none
  | some {c d} (h : CellFilled F r c d) : AtFilled F r (.some c) (.some d)

/-- `τ` is the store `σ` with its unknowns filled in. New cells come at addresses that go together: both stores number them
in their order. -/
structure Filled (F : Filling sorts) (σ τ : Store) : Prop where
  next : ∀ k, F.addr (σ.size + k) = τ.size + k
  /-- Each of them is alone at its address. -/
  alone : ∀ k, F.fixed (σ.size + k) = false
  cells : ∀ r, AtFilled F r (σ.cell? r) (τ.cell? (F.addr r))

variable {F : Filling sorts} {σ τ : Store}

/-! ### Pairs whose keys are others there

A key has to be the same as one of these only if it was. -/

theorem lookup_map {κ α β : Type} [Hashed κ] {g : κ → κ} {f : α → β} {k : κ} :
    ∀ {ps : List (κ × α)}, (∀ p ∈ ps, Hashed.same (g k) (g p.1) = Hashed.same k p.1) →
      lookup Hashed.same (g k) (ps.map fun p => (g p.1, f p.2)) = (lookup Hashed.same k ps).map f
  | [], _ => rfl
  | (k', a) :: ps, hg => by
    simp only [List.map_cons, lookup, hg _ List.mem_cons_self]
    split
    · rfl
    · exact lookup_map fun p h => hg p (List.mem_cons_of_mem _ h)

theorem write_map {κ α β : Type} [Hashed κ] {g : κ → κ} {f : α → β} {k : κ} (a : α) :
    ∀ {ps : List (κ × α)}, (∀ p ∈ ps, Hashed.same (g k) (g p.1) = Hashed.same k p.1) →
      write Hashed.same (g k) (f a) (ps.map fun p => (g p.1, f p.2)) = (write Hashed.same k a ps).map fun p => (g p.1, f p.2)
  | [], _ => rfl
  | (k', b) :: ps, hg => by
    simp only [List.map_cons, write, hg _ List.mem_cons_self]
    split
    · rfl
    · rw [write_map a fun p h => hg p (List.mem_cons_of_mem _ h)]; rfl

theorem erase_map {κ α β : Type} [Hashed κ] {g : κ → κ} {f : α → β} {k : κ} :
    ∀ {ps : List (κ × α)}, (∀ p ∈ ps, Hashed.same (g p.1) (g k) = Hashed.same p.1 k) →
      erase Hashed.same (g k) (ps.map fun p => (g p.1, f p.2)) = (erase Hashed.same k ps).map fun p => (g p.1, f p.2)
  | [], _ => rfl
  | (k', b) :: ps, hg => by
    have ih := erase_map (f := f) fun p h => hg p (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, erase, hg _ List.mem_cons_self]
    split
    · exact ih
    · rw [ih]; rfl

/-- What is written has the new key, or one that was there. -/
theorem key_of_write {κ α : Type} [Hashed κ] {k : κ} {a : α} : ∀ {ps : List (κ × α)} {p : κ × α}, p ∈ write Hashed.same k a ps → p.1 = k ∨ ∃ q ∈ ps, q.1 = p.1
  | [], p, h => by rw [write, List.mem_singleton] at h; rw [h]; exact .inl rfl
  | (k', b) :: ps, p, h => by
    unfold write at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · first
          | exact .inl rfl
          | exact .inr ⟨_, List.mem_cons_self, rfl⟩
      · exact .inr ⟨p, List.mem_cons_of_mem _ h, rfl⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨_, List.mem_cons_self, rfl⟩
      · rcases key_of_write h with h | ⟨q, hq, e⟩
        · exact .inl h
        · exact .inr ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem mem_of_erase {κ α : Type} [Hashed κ] {k : κ} : ∀ {ps : List (κ × α)} {p : κ × α}, p ∈ erase Hashed.same k ps → p ∈ ps
  | [], _, h => by cases h
  | (k', b) :: ps, p, h => by
    unfold erase at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_of_erase h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_erase h)

theorem same_key {a b : Key sorts} (alone : F.sharesKey b = false) : Hashed.same (F.key a) (F.key b) = Hashed.same a b := by
  rw [Bool.eq_iff_iff]
  exact (keySame_iff _ _).trans (Iff.trans ⟨F.key_inj alone, congrArg _⟩ (keySame_iff _ _).symm)

theorem same_key' {a b : Key sorts} (alone : F.sharesKey a = false) : Hashed.same (F.key a) (F.key b) = Hashed.same a b := by
  have swap (x y : Key sorts) : Hashed.same x y = Hashed.same y x := by
    rw [Bool.eq_iff_iff]
    exact (keySame_iff _ _).trans (Iff.trans eq_comm (keySame_iff _ _).symm)
  rw [swap, swap a b, same_key alone]

/-! ### Names of which nothing is said -/

section
variable {κ α : Type} {names : κ → Bool}

theorem others_all (h : ∀ k, names k = false) (ps : List (κ × α)) : others names ps = ps := List.filter_eq_self.2 fun p _ => by rw [h]; rfl

theorem others_map {β : Type} {g : κ → κ} {f : α → β} (hg : ∀ k, names (g k) = names k) (ps : List (κ × α)) :
    others names (ps.map fun p => (g p.1, f p.2)) = (others names ps).map fun p => (g p.1, f p.2) := by
  unfold others
  rw [List.filter_map]
  exact congrArg (List.map _) (List.filter_congr fun p _ => by simp only [Function.comp, hg])

/-- Where nothing is said of more names, no more is said. -/
theorem others_of_less {names' : κ → Bool} (h : ∀ k, names k = true → names' k = true) (ps : List (κ × α)) : others names' (others names ps) = others names' ps := by
  unfold others
  rw [List.filter_filter]
  refine List.filter_congr fun p _ => ?_
  cases hp : names p.1 with
  | false => rw [Bool.not_false, Bool.and_true]
  | true => rw [h _ hp]; rfl

variable [Hashed κ]

theorem same_eq {a b : κ} (h : Hashed.same a b = true) : a = b := (Hashed.same_iff a b).1 h

theorem lookup_others {k : κ} (hk : names k = false) : ∀ ps : List (κ × α), lookup Hashed.same k (others names ps) = lookup Hashed.same k ps
  | [] => rfl
  | (k', a) :: ps => by
    have ih := lookup_others hk ps
    unfold others at ih ⊢
    rw [List.filter_cons]
    cases hn : names k' with
    | false => simp only [Bool.not_false, ite_true, lookup, ih]
    | true =>
      have other : Hashed.same k k' = false := by
        cases hs : Hashed.same k k' with
        | false => rfl
        | true => rw [same_eq hs, hn] at hk; cases hk
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih, lookup, other]

/-- What is written under one of the names changes nothing of the others. -/
theorem others_write (k : κ) (a : α) : ∀ ps : List (κ × α), others names (write Hashed.same k a ps) =
    match names k with | true => others names ps | false => write Hashed.same k a (others names ps)
  | [] => by unfold others; simp only [write, List.filter_cons, List.filter_nil]; cases names k <;> rfl
  | (k', b) :: ps => by
    have ih := others_write k a ps
    unfold others at ih ⊢
    simp only [write]
    cases hs : Hashed.same k k' with
    | true =>
      obtain rfl := same_eq hs
      simp only [List.filter_cons]
      cases names k with
      | true => rfl
      | false => simp only [Bool.not_false, ite_true, write, hs]
    | false =>
      simp only [List.filter_cons, ih]
      cases names k <;> cases names k' <;> simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, write, hs]

/-- Nor does it when one of the names is taken away. -/
theorem others_erase (k : κ) : ∀ ps : List (κ × α), others names (erase Hashed.same k ps) =
    match names k with | true => others names ps | false => erase Hashed.same k (others names ps)
  | [] => by cases names k <;> rfl
  | (k', b) :: ps => by
    have ih := others_erase k ps
    unfold others at ih ⊢
    simp only [erase]
    cases hs : Hashed.same k' k with
    | true =>
      obtain rfl := same_eq hs
      simp only [ih, List.filter_cons]
      cases names k' with
      | true => rfl
      | false => simp only [Bool.not_false, ite_true, erase, hs]
    | false =>
      simp only [List.filter_cons, ih]
      cases names k <;> cases names k' <;> simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, erase, hs]

end

/-- Two lists that have the same properties under all names that are said, in the same order. -/
theorem SameProps.of_others {r : Ref} {ps qs : Props} (keys : ∀ p ∈ ps, F.sharesKey p.1 = false)
    (h : others (isNamed (F.unsaid r)) qs = (others (isNamed (F.unsaid r)) ps).map fun p => (F.key p.1, F.property p.2)) : SameProps F r ps qs where
  found k hk := by
    have hk' : isNamed (S := sorts) (F.unsaid r) (F.key k) = false := by cases k <;> exact hk
    rw [← lookup_others hk, ← lookup_others hk', h]
    exact lookup_map fun p hp => same_key (keys p (List.mem_filter.1 hp).1)
  symbols s q hq := by
    have hq : (Key.sym s, q) ∈ others (isNamed (F.unsaid r)) qs := List.mem_filter.2 ⟨hq, rfl⟩
    rw [h] at hq
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hq
    obtain ⟨k, p⟩ := p
    cases k with
    | str => cases e
    | sym t => cases e; exact ⟨t, p, (List.mem_filter.1 hp).1, rfl⟩
  all ha := by rwa [others_all (isNamed_none ha), others_all (isNamed_none ha)] at h

theorem isNamed_key (names : Text → Bool) (k : Key sorts) : isNamed (S := sorts) names (F.key k) = isNamed (S := sorts) names k := by cases k <;> rfl

/-! ### Fields of which nothing is said -/

section
variable {S : Sorts} {names : Name → Bool}

theorem find?_others {f : Name} (hf : names f = false) : ∀ fs : List (Name × Val S), find? f (others names fs) = find? f fs
  | [] => rfl
  | (g, v) :: fs => by
    have ih := find?_others hf fs
    unfold others at ih ⊢
    rw [List.filter_cons]
    cases hg : names g with
    | false => simp only [Bool.not_false, ite_true, find?, ih]
    | true =>
      have other : Nat.beq f g = false := by
        cases hs : Nat.beq f g with
        | false => rfl
        | true => rw [Nat.eq_of_beq_eq_true hs, hg] at hf; cases hf
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih, find?, other]

/-- What is written under one of the names changes nothing of the others. -/
theorem others_setIn (f : Name) (v : Val S) (fs : List (Name × Val S)) : others names (setIn f v fs) =
    match names f with | true => others names fs | false => setIn f v (others names fs) := by
  have taken : ∀ fs : List (Name × Val S), others names (without f fs) = match names f with | true => others names fs | false => without f (others names fs) := fun fs => by
    induction fs with
    | nil => cases names f <;> rfl
    | cons p fs ih =>
      obtain ⟨g, w⟩ := p
      unfold others at ih ⊢
      simp only [without]
      cases hs : Nat.beq f g with
      | true =>
        obtain rfl := Nat.eq_of_beq_eq_true hs
        simp only [ih, List.filter_cons]
        cases names f with
        | true => rfl
        | false => simp only [Bool.not_false, ite_true, without, hs]
      | false =>
        simp only [List.filter_cons, ih]
        cases names f <;> cases names g <;> simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, without, hs]
  have written : ∀ fs : List (Name × Val S), others names (withField f v fs) = match names f with | true => others names fs | false => withField f v (others names fs) := fun fs => by
    induction fs with
    | nil => unfold others; simp only [withField, List.filter_cons, List.filter_nil]; cases names f <;> rfl
    | cons p fs ih =>
      obtain ⟨g, w⟩ := p
      unfold others at ih ⊢
      simp only [withField]
      cases hs : Nat.beq f g with
      | true =>
        obtain rfl := Nat.eq_of_beq_eq_true hs
        simp only [List.filter_cons]
        cases names f with
        | true => rfl
        | false => simp only [Bool.not_false, ite_true, withField, hs]
      | false =>
        simp only [List.filter_cons, ih]
        cases names f <;> cases names g <;> simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, withField, hs]
  unfold setIn
  cases v.isAbsent with
  | true => exact taken fs
  | false => exact written fs

/-- The fields that are left are the same ones with the unknowns filled in. -/
theorem others_fields {F : Filling S} (fs : List (Name × Val S)) : others names (F.fields fs) = F.fields (others names fs) := others_map (g := id) (f := F.val) (fun _ => rfl) fs

end

theorem Filled.change {f g : Cell → Cell} (h : Filled F σ τ) (r : Ref) (alone : F.fixed r = false) (hf : ∀ c d, CellFilled F r c d → CellFilled F r (f c) (g d)) :
    Filled F (σ.change f r) (τ.change g (F.addr r)) where
  next := h.next
  alone := h.alone
  cells r' := by
    rw [Store.cell?_change, Store.cell?_change]
    have hc := h.cells r'
    by_cases hr : r' = r
    · subst hr
      rw [ite_eq_left rfl, ite_eq_left rfl]
      revert hc
      generalize σ.cell? r' = c, τ.cell? (F.addr r') = d
      intro hc
      cases hc with
      | none => exact .none
      | some hc => exact .some (hf _ _ hc)
    · rw [ite_eq_right hr, ite_eq_right (fun e => hr (F.addr_alone (F.shared_of_fixed alone) e))]
      exact hc

theorem Filled.add {c d : Cell} (h : Filled F σ τ) (hc : ∀ r, CellFilled F r c d) : Filled F (σ.add c).2 (τ.add d).2 where
  next k := by
    show F.addr (σ.size + 1 + k) = τ.size + 1 + k
    rw [Nat.add_assoc, h.next, Nat.add_assoc]
  alone k := by
    show F.fixed (σ.size + 1 + k) = false
    rw [Nat.add_assoc]; exact h.alone _
  cells r := by
    rw [Store.cell?_add, Store.cell?_add]
    have hs : F.addr σ.size = τ.size := h.next 0
    by_cases hr : r = σ.size
    · rw [ite_eq_left hr, ite_eq_left (by rw [hr, hs])]; exact .some (hc r)
    · rw [ite_eq_right hr, ite_eq_right (fun e => hr (F.addr_alone (F.shared_of_fixed (h.alone 0)) (e.trans hs.symm)))]; exact h.cells r

/-- A question about a cell, where both have the same answer when there is none. -/
theorem Filled.ask {α β : Type} (h : Filled F σ τ) (r : Ref) (to : α → β) (q : Option Cell → α) (q' : Option Cell → β) (hn : q' none = to (q none))
    (hs : ∀ c d, CellFilled F r c d → q' (some d) = to (q (some c))) : q' (τ.cell? (F.addr r)) = to (q (σ.cell? r)) := by
  have hc := h.cells r
  revert hc
  generalize σ.cell? r = c, τ.cell? (F.addr r) = d
  intro hc
  cases hc with
  | none => exact hn
  | some hc => exact hs _ _ hc

theorem withElems_toList (c : Cell) (r : Row (Val sorts)) : (c.withElems r).elems.toList = r.toList := rfl

namespace Filled

theorem keys (h : Filled F σ τ) (r : Ref) : ∀ p ∈ (Store.props σ r).toList, F.sharesKey p.1 = false := by
  have hc := h.cells r
  unfold Store.props
  revert hc
  generalize σ.cell? r = c, τ.cell? (F.addr r) = d
  intro hc
  cases hc with
  | none => exact fun _ hp => by cases hp
  | some hc => exact hc.keys

/-- What the properties of a cell are. -/
theorem sameProps (h : Filled F σ τ) (r : Ref) : SameProps F r (Store.props σ r).toList (Store.props τ (F.addr r)).toList := by
  have hc := h.cells r
  unfold Store.props
  revert hc
  generalize σ.cell? r = c, τ.cell? (F.addr r) = d
  intro hc
  cases hc with
  | none => exact .none
  | some hc => exact hc.props

theorem prop (h : Filled F σ τ) (r : Ref) (k : Key sorts) (hk : isNamed (F.unsaid r) k = false) :
    (Store.props τ (F.addr r)).get? (F.key k) = ((Store.props σ r).get? k).map F.property := by
  rw [Pairs.get?_eq, Pairs.get?_eq]
  exact (h.sameProps r).found k hk

theorem props (h : Filled F σ τ) (r : Ref) (hr : ∀ s, F.unsaid r s = false) :
    (Store.props τ (F.addr r)).toList = (Store.props σ r).toList.map fun p => (F.key p.1, F.property p.2) := (h.sameProps r).all hr

theorem otherBindings (h : Filled F σ τ) (r : Ref) : others (F.unsaid r) (Store.bindings τ (F.addr r)).toList =
    (others (F.unsaid r) (Store.bindings σ r).toList).map fun p => (p.1, F.binding p.2) :=
  h.ask r (List.map fun p => (p.1, F.binding p.2))
    (fun c => others (F.unsaid r) (match c with | some c => c.bindings | none => .empty : Pairs Text (Binding sorts)).toList)
    (fun c => others (F.unsaid r) (match c with | some c => c.bindings | none => .empty : Pairs Text (Binding sorts)).toList) rfl fun _ _ hc => hc.bindings

theorem bindings (h : Filled F σ τ) (r : Ref) (hr : ∀ s, F.unsaid r s = false) :
    (Store.bindings τ (F.addr r)).toList = (Store.bindings σ r).toList.map fun p => (p.1, F.binding p.2) := by
  have said := h.otherBindings r
  rwa [others_all hr, others_all hr] at said

theorem binding (h : Filled F σ τ) (r : Ref) (n : Text) (hn : F.unsaid r n = false) :
    (Store.bindings τ (F.addr r)).get? n = ((Store.bindings σ r).get? n).map F.binding := by
  rw [Pairs.get?_eq, Pairs.get?_eq, ← lookup_others hn, ← lookup_others hn (Store.bindings σ r).toList, h.otherBindings]
  exact lookup_map (g := id) fun _ _ => rfl

theorem elems (h : Filled F σ τ) (r : Ref) : (Store.elems τ (F.addr r)).toList = (Store.elems σ r).toList.map F.val :=
  h.ask r (List.map F.val) (fun c => (match c with | some c => c.elems | none => {} : Row (Val sorts)).toList)
    (fun c => (match c with | some c => c.elems | none => {} : Row (Val sorts)).toList) rfl fun _ _ hc => hc.elems

theorem otherFields (h : Filled F σ τ) (r : Ref) : others (F.hidden r) (Store.fields τ (F.addr r)) = F.fields (others (F.hidden r) (Store.fields σ r)) :=
  h.ask r F.fields (fun c => others (F.hidden r) (match c with | some c => c.fields | none => [])) (fun c => others (F.hidden r) (match c with | some c => c.fields | none => [])) rfl
    fun _ _ hc => hc.fields

theorem fields (h : Filled F σ τ) (r : Ref) (hr : F.secret r = false) : Store.fields τ (F.addr r) = F.fields (Store.fields σ r) := by
  have said := h.otherFields r
  rwa [others_all (F.hidden_none hr), others_all (F.hidden_none hr)] at said

theorem field (h : Filled F σ τ) (r : Ref) (f : Name) (hf : F.hidden r f = false) : Store.field τ (F.addr r) f = F.val (Store.field σ r f) := by
  unfold Store.field
  rw [← find?_others hf, h.otherFields, F.find?_fields, find?_others hf]
  cases find? f (Store.fields σ r) <;> rfl

theorem setField (h : Filled F σ τ) (r : Ref) (f : Name) (v : Val sorts) (alone : F.fixed r = false) : Filled F (σ.setField r f v) (τ.setField (F.addr r) f (F.val v)) := by
  refine h.change r alone fun c d hc => { hc with fields := ?_ }
  show others _ (setIn f (F.val v) d.fields) = F.fields (others _ (setIn f v c.fields))
  rw [others_setIn, others_setIn, hc.fields]
  cases F.hidden r f with
  | true => rfl
  | false => exact (F.fields_setIn f v _).symm

/-- A change of the elements alone. -/
theorem changeElems (h : Filled F σ τ) (r : Ref) (alone : F.fixed r = false) (f g : Cell → Row (Val sorts))
    (hf : ∀ c d, CellFilled F r c d → (g d).toList = (f c).toList.map F.val) :
    Filled F (σ.change (fun c => c.withElems (f c)) r) (τ.change (fun c => c.withElems (g c)) (F.addr r)) :=
  h.change r alone fun c d hc =>
    { kind := hc.kind, fields := hc.fields, elems := hf c d hc, props := hc.props, bindings := hc.bindings, suspended := hc.suspended, keys := hc.keys }

theorem setProp (h : Filled F σ τ) (r : Ref) (k : Key sorts) (p : Property sorts) (alone : F.fixed r = false) (hk : F.sharesKey k = false) :
    Filled F (σ.setProp r k p) (τ.setProp (F.addr r) (F.key k) (F.property p)) := by
  refine h.change r alone fun c d hc => { hc with props := ?_, keys := fun q hq => ?_ }
  case refine_2 =>
    have hq : q ∈ (c.props.set k p).toList := hq
    rw [Pairs.toList_set] at hq
    rcases key_of_write hq with e | ⟨q', hq', e⟩
    · rw [e]; exact hk
    · rw [← e]; exact hc.keys q' hq'
  show SameProps F r (c.props.set k p).toList (d.props.set (F.key k) (F.property p)).toList
  rw [Pairs.toList_set, Pairs.toList_set]
  exact hc.props.set hk p fun _ => write_map p fun q hq => same_key (hc.keys q hq)

theorem removeProp (h : Filled F σ τ) (r : Ref) (k : Key sorts) (alone : F.fixed r = false) : Filled F (σ.removeProp r k) (τ.removeProp (F.addr r) (F.key k)) := by
  refine h.change r alone fun c d hc => { hc with props := ?_, keys := fun q hq => ?_ }
  case refine_2 =>
    have hq : q ∈ (c.props.remove k).toList := hq
    rw [Pairs.toList_remove] at hq
    exact hc.keys q (mem_of_erase hq)
  show SameProps F r (c.props.remove k).toList (d.props.remove (F.key k)).toList
  rw [Pairs.toList_remove, Pairs.toList_remove]
  exact hc.props.remove hc.keys k fun _ => erase_map fun q hq => same_key' (hc.keys q hq)

theorem setBinding (h : Filled F σ τ) (r : Ref) (n : Text) (b : Binding sorts) (alone : F.fixed r = false) :
    Filled F (σ.setBinding r n b) (τ.setBinding (F.addr r) n (F.binding b)) := by
  refine h.change r alone fun c d hc => { hc with bindings := ?_ }
  show others _ (d.bindings.set n (F.binding b)).toList = (others _ (c.bindings.set n b).toList).map _
  rw [Pairs.toList_set, Pairs.toList_set, others_write, others_write, hc.bindings]
  cases F.unsaid r n with
  | true => rfl
  | false => exact write_map (g := id) b fun _ _ => rfl

theorem removeBinding (h : Filled F σ τ) (r : Ref) (n : Text) (alone : F.fixed r = false) : Filled F (σ.removeBinding r n) (τ.removeBinding (F.addr r) n) := by
  refine h.change r alone fun c d hc => { hc with bindings := ?_ }
  show others _ (d.bindings.remove n).toList = (others _ (c.bindings.remove n).toList).map _
  rw [Pairs.toList_remove, Pairs.toList_remove, others_erase, others_erase, hc.bindings]
  cases F.unsaid r n with
  | true => rfl
  | false => exact erase_map (g := id) fun _ _ => rfl

/-! ### Where nothing is said

A property or a binding that one of the two stores has under a name of which nothing is said makes no difference, whatever it is. So two stores that differ in these are one store with
its unknowns filled in, and go alike (`step_goes`), until a step asks for such a name. -/

/-- A store where less is said is still filled in by the same one. -/
theorem silent (h : Filled F σ τ) (names : Ref → Text → Bool) : Filled (F.silent names) σ τ where
  next := h.next
  alone := h.alone
  cells r := by
    have hc := h.cells r
    revert hc
    show AtFilled F r (σ.cell? r) (τ.cell? (F.addr r)) → AtFilled (F.silent names) r (σ.cell? r) (τ.cell? (F.addr r))
    generalize σ.cell? r = c, τ.cell? (F.addr r) = d
    intro hc
    have val : ∀ v, (F.silent names).val v = F.val v := fun v => Filling.silent_val F names v
    have lang : ∀ v, (F.silent names).lang v = F.lang v := fun v => by
      unfold Filling.lang
      congr 1
      exact val v.val
    have less : ∀ s, F.unsaid r s = true → (F.silent names).unsaid r s = true := fun s hs => by show (F.unsaid r s || names r s) = true; rw [hs]; rfl
    cases hc with
    | none => exact .none
    | @some c d hc =>
      have keys (p : Key sorts × Property sorts) (hp : p ∈ c.props.toList) : (F.silent names).sharesKey p.1 = false :=
        (show (F.silent names).sharesKey p.1 = F.sharesKey p.1 by cases p.1 <;> rfl).trans (hc.keys p hp)
      refine .some ⟨hc.kind, ?_, ?_, ?_, ?_, ?_, keys⟩
      · show others (F.hidden r) _ = (F.silent names).fields (others (F.hidden r) _)
        rw [hc.fields]; exact List.map_congr_left fun p _ => by rw [val]
      · rw [hc.elems]; exact List.map_congr_left fun v _ => (val v).symm
      · exact hc.props.of_less less (fun p _ => by cases p.1 <;> rfl) (fun p _ => by cases p.2 <;> simp only [Filling.property, lang]) keys
      · rw [← others_of_less less, hc.bindings]
        refine (others_map (g := id) (f := F.binding) (fun _ => rfl) _).trans ?_
        rw [others_of_less less]
        exact List.map_congr_left fun p _ => by
          have hb : (F.silent names).binding p.2 = F.binding p.2 := by cases p.2 <;> simp only [Filling.binding, lang, val]
          rw [hb]; rfl
      · rw [hc.suspended]
        exact List.map_congr_left fun f _ => by
          cases f with
          | alg id pc L d => simp only [Filling.frame, Filling.locals, show (F.silent names).val = F.val from funext val]
          | resumed => rfl

/-- A change of a cell of the store with unknowns alone. -/
theorem changeLeft {f : Cell → Cell} (h : Filled F σ τ) (r : Ref) (hf : ∀ c d, CellFilled F r c d → CellFilled F r (f c) d) : Filled F (σ.change f r) τ where
  next := h.next
  alone := h.alone
  cells r' := by
    have hc := h.cells r'
    rw [Store.cell?_change]
    by_cases hr : r' = r
    · subst hr
      rw [ite_eq_left rfl]
      revert hc
      generalize σ.cell? r' = c, τ.cell? (F.addr r') = d
      intro hc
      cases hc with
      | none => exact .none
      | some hc => exact .some (hf _ _ hc)
    · rw [ite_eq_right hr]; exact hc

/-- A change of a cell of the real store alone. -/
theorem changeRight {g : Cell → Cell} (h : Filled F σ τ) (r : Ref) (alone : F.fixed r = false) (hg : ∀ c d, CellFilled F r c d → CellFilled F r c (g d)) :
    Filled F σ (τ.change g (F.addr r)) where
  next := h.next
  alone := h.alone
  cells r' := by
    have hc := (h.change r alone (f := id) hg).cells r'
    rw [Store.cell?_change (f := id)] at hc
    split at hc
    · rwa [Option.map_id] at hc
    · exact hc

section
variable {r : Ref} {s : Text} (h : Filled F σ τ) (hs : F.unsaid r s = true)
include h hs

theorem setPropLeft (p : Property sorts) : Filled F (σ.setProp r (.str s) p) τ := by
  refine h.changeLeft r fun c d hc => { hc with props := ?_, keys := fun q hq => ?_ }
  case refine_2 =>
    have hq : q ∈ (c.props.set (.str s) p).toList := hq
    rw [Pairs.toList_set] at hq
    rcases key_of_write hq with e | ⟨q', hq', e⟩
    · rw [e]; rfl
    · rw [← e]; exact hc.keys q' hq'
  show SameProps F r (c.props.set (.str s) p).toList _
  rw [Pairs.toList_set]
  exact hc.props.setLeft hs p

theorem setPropRight (p : Property sorts) (alone : F.fixed r = false) : Filled F σ (τ.setProp (F.addr r) (.str s) p) := by
  refine h.changeRight r alone fun c d hc => { hc with props := ?_ }
  show SameProps F r _ (d.props.set (.str s) p).toList
  rw [Pairs.toList_set]
  exact hc.props.setRight hs p

theorem removePropRight (alone : F.fixed r = false) : Filled F σ (τ.removeProp (F.addr r) (.str s)) := by
  refine h.changeRight r alone fun c d hc => { hc with props := ?_ }
  show SameProps F r _ (d.props.remove (.str s)).toList
  rw [Pairs.toList_remove]
  exact hc.props.removeRight hs

theorem setBindingLeft (b : Binding sorts) : Filled F (σ.setBinding r s b) τ := by
  refine h.changeLeft r fun c d hc => { hc with bindings := ?_ }
  show _ = (others (F.unsaid r) (c.bindings.set s b).toList).map _
  rw [Pairs.toList_set, others_write, hs]
  exact hc.bindings

theorem setBindingRight (b : Binding sorts) (alone : F.fixed r = false) : Filled F σ (τ.setBinding (F.addr r) s b) := by
  refine h.changeRight r alone fun c d hc => { hc with bindings := ?_ }
  show others (F.unsaid r) (d.bindings.set s b).toList = _
  rw [Pairs.toList_set, others_write, hs]
  exact hc.bindings

theorem removeBindingRight (alone : F.fixed r = false) : Filled F σ (τ.removeBinding (F.addr r) s) := by
  refine h.changeRight r alone fun c d hc => { hc with bindings := ?_ }
  show others (F.unsaid r) (d.bindings.remove s).toList = _
  rw [Pairs.toList_remove, others_erase, hs]
  exact hc.bindings

end

/-- A store in which more cells keep their secret fields to themselves is still filled in by the same one. -/
theorem keeping (h : Filled F σ τ) (cells : Ref → Bool) (nb : F.both = false) : Filled (F.keeping cells nb) σ τ where
  next := h.next
  alone := h.alone
  cells r := by
    have hc := h.cells r
    revert hc
    show AtFilled F r (σ.cell? r) (τ.cell? (F.addr r)) → AtFilled (F.keeping cells nb) r (σ.cell? r) (τ.cell? (F.addr r))
    generalize σ.cell? r = c, τ.cell? (F.addr r) = d
    intro hc
    have val : (F.keeping cells nb).val = F.val := funext (Filling.keeping_val F cells nb)
    have less : ∀ f, F.hidden r f = true → (F.keeping cells nb).hidden r f = true := fun f hf => by
      obtain ⟨hr, hf⟩ := Bool.and_eq_true_iff.1 hf
      exact Bool.and_eq_true_iff.2 ⟨Bool.or_eq_true_iff.2 (.inl hr), hf⟩
    cases hc with
    | none => exact .none
    | @some c d hc =>
      have keys (p : Key sorts × Property sorts) (hp : p ∈ c.props.toList) : (F.keeping cells nb).sharesKey p.1 = false :=
        (show (F.keeping cells nb).sharesKey p.1 = F.sharesKey p.1 by cases p.1 <;> rfl).trans (hc.keys p hp)
      have property : (F.keeping cells nb).property = F.property := funext fun p => by cases p <;> simp only [Filling.property, Filling.lang, val]
      have binding : (F.keeping cells nb).binding = F.binding := funext fun b => by cases b <;> simp only [Filling.binding, Filling.lang, val]
      have frame : (F.keeping cells nb).frame = F.frame := funext fun f => by cases f <;> simp only [Filling.frame, Filling.locals, val]; rfl
      refine .some ⟨hc.kind, ?_, ?_, ?_, ?_, ?_, keys⟩
      · rw [← others_of_less less, hc.fields, others_fields, others_of_less less]; unfold Filling.fields; rw [val]
      · rw [hc.elems, val]
      · exact hc.props.of_less (fun _ h => h) (fun p _ => by cases p.1 <;> rfl) (fun p _ => by rw [property]) keys
      · rw [binding]; exact hc.bindings
      · rw [hc.suspended, frame]

/-- What a cell keeps to itself can be anything there. -/
theorem setSecretRight (h : Filled F σ τ) {r : Ref} {f : Name} (hr : F.secret r = true) (hf : isSecret f = true) (v : Val sorts) (alone : F.fixed r = false) :
    Filled F σ (τ.setField (F.addr r) f v) := by
  refine h.changeRight r alone fun c d hc => { hc with fields := ?_ }
  show others (F.hidden r) (setIn f v d.fields) = _
  rw [others_setIn, show F.hidden r f = true from Bool.and_eq_true_iff.2 ⟨hr, hf⟩]
  exact hc.fields

theorem setElems (h : Filled F σ τ) (r : Ref) (vs : List (Val sorts)) (alone : F.fixed r = false) : Filled F (σ.setElems r vs) (τ.setElems (F.addr r) (vs.map F.val)) :=
  h.changeElems r alone (fun _ => .ofList vs) (fun _ => .ofList (vs.map F.val)) fun c d hc => by rw [Row.toList_ofList, Row.toList_ofList]

theorem extend (h : Filled F σ τ) (r other : Ref) (vs : List (Val sorts)) (alone : F.fixed r = false) :
    Filled F (σ.extend r other vs) (τ.extend (F.addr r) (F.addr other) (vs.map F.val)) :=
  h.changeElems r alone (fun _ => (σ.elems other).pushAll vs) (fun _ => (τ.elems (F.addr other)).pushAll (vs.map F.val)) fun c d hc => by
    rw [Row.toList_pushAll, Row.toList_pushAll, h.elems, List.map_append]

theorem setElem (h : Filled F σ τ) (r : Ref) (i : Nat) (v : Val sorts) (alone : F.fixed r = false) : Filled F (σ.setElem r i v) (τ.setElem (F.addr r) i (F.val v)) :=
  h.changeElems r alone (fun c => c.elems.set i v) (fun c => c.elems.set i (F.val v)) fun c d hc => by
    rw [Row.toList_set, Row.toList_set, hc.elems, List.map_set]

theorem push (h : Filled F σ τ) (r : Ref) (v : Val sorts) (alone : F.fixed r = false) : Filled F (σ.push r v) (τ.push (F.addr r) (F.val v)) :=
  h.changeElems r alone (fun c => c.elems.push v) (fun c => c.elems.push (F.val v)) fun c d hc => by
    rw [Row.toList_push, Row.toList_push, hc.elems, List.map_append]; rfl

theorem removeFirst (h : Filled F σ τ) (r : Ref) (alone : F.fixed r = false) : Filled F (σ.removeFirst r) (τ.removeFirst (F.addr r)) :=
  h.changeElems r alone (fun c => c.elems.removeFirst) (fun c => c.elems.removeFirst) fun c d hc => by
    rw [Row.toList_removeFirst, Row.toList_removeFirst, hc.elems, List.map_tail]

theorem alloc_ref (h : Filled F σ τ) (k : Name) (fs : List (Name × Val sorts)) : (τ.alloc k (F.fields fs)).1 = F.addr (σ.alloc k fs).1 := (h.next 0).symm

theorem alloc (h : Filled F σ τ) (k : Name) (fs : List (Name × Val sorts)) : Filled F (σ.alloc k fs).2 (τ.alloc k (F.fields fs)).2 :=
  h.add fun _ =>
    { kind := rfl, fields := (congrArg _ (F.fields_present fs).symm).trans (others_fields _), elems := rfl, props := .none, bindings := rfl, suspended := rfl, keys := fun _ hp => (by cases hp) }

end Filled

/-- Answers of an implementation that go along with every filling: they depend neither on where the cells are nor on what the unknowns in them stand for. -/
class AnswersFilled (answers : Answers) : Prop where
  filled : ∀ {F : Filling sorts} {σ τ : Store} (what : Name) (args : List (Val sorts)), Filled F σ τ → (∀ v ∈ args, F.isUnknown v = false) →
    (∀ v ∈ args, KnownRecord F σ.field v) → AnswerFilled F (Filled F) (answers what args σ) (answers what (args.map F.val) τ)

/-- spec 020 FR8: every operation of the exact store does with unknowns what it does with the values in their place, when the answers of the implementation go along
(`Exact.fills` in Facts.Answers). -/
theorem fills_of (p : Profile) (answers : Answers) (F : Filling sorts) (ha : AnswersFilled (withAnswers p answers).implementation) :
    Fills (withAnswers p answers) F (Filled F) where
  kind r h := h.ask r id (fun c => match c with | some c => some c.kind | none => none) (fun c => match c with | some c => some c.kind | none => none)
    rfl fun c d hc => congrArg some hc.kind
  field r f h hf := h.field r f hf
  fields r h := h.fields r
  elems r h := h.elems r
  prop r k h hk := h.prop r k hk
  propKeys {σ τ} r h hr := by
    show (Store.props τ (F.addr r)).toList.map Prod.fst = ((Store.props σ r).toList.map Prod.fst).map F.key
    rw [h.props r hr, List.map_map, List.map_map]; rfl
  props r h hr := h.props r hr
  binding r n h hn := h.binding r n hn
  bindings r h hr := h.bindings r hr
  suspended r h := h.ask r (List.map F.frame) (fun c => match c with | some c => c.suspended | none => [])
    (fun c => match c with | some c => c.suspended | none => []) rfl fun c d hc => hc.suspended
  alloc_ref k fs h := h.alloc_ref k fs
  alloc k fs h := h.alloc k fs
  alloc_alone k fs h := h.alone 0
  setField r f v h := h.setField r f v
  setElems r vs h := h.setElems r vs
  extend r other vs h := h.extend r other vs
  setElem r i v h := h.setElem r i v
  push r v h := h.push r v
  removeFirst r h := h.removeFirst r
  setProp r k p h := h.setProp r k p
  removeProp r k h := h.removeProp r k
  setBinding r n b h := h.setBinding r n b
  removeBinding r n h := h.removeBinding r n
  setSuspended r fs h alone := h.change r alone fun c d hc => { hc with suspended := rfl }
  implementation what args h hk hr := ha.filled what args h hk hr

end Exact

end Facts
