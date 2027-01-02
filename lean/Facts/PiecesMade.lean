import Facts.PiecesMove

/-!
# Objects that a piece has made

When a piece returns an object that it has made, or hands it to another piece, the object is data from then on: nobody changes it any more. Then the value stands for what is in it (`At.made`).
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

theorem sameCell_spec {c d : Cell} (h : sameCell c d = true) : c.kind = d.kind ∧ c.fields = d.fields ∧ c.elems.toList = d.elems.toList ∧ c.props.toList = d.props.toList ∧
    c.bindings.toList = d.bindings.toList ∧ c.suspended = d.suspended := by
  simp only [sameCell, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- With the cells of some things that are given away. -/
def heapWith (F : Filling sorts) (gone : List Nat) (τ : Store) (Φ : Heap) : Heap := fun t => if gone.any (fun r => Nat.beq (F.addr r) t) then τ.cell? t else Φ t

section
variable {p : Profile} {answers : Answers} {W : World p answers} {B : Filling sorts} {q : Piece} {Own : Nat → Prop} {Φ : Heap} {first : Store} {n : Nat} {s : Sit} {env : List Data} {F : Filling sorts}
  {d : Config (withAnswers p answers) nobody}

theorem heapWith_gone {gone : List Nat} {τ : Store} {r : Nat} (hr : r ∈ gone) : heapWith F gone τ Φ (F.addr r) = τ.cell? (F.addr r) :=
  have here : gone.any (fun x => Nat.beq (F.addr x) (F.addr r)) = true := List.any_eq_true.2 ⟨r, hr, Nat.beq_refl _⟩
  ite_eq_left here

/-- The data that were there are still there. -/
theorem At.heapWith_more (h : At W B q Own first n Φ s env F d) (gone : List Nat) : ∀ t c, Φ t = some c → heapWith F gone d.store Φ t = some c := fun t c ht => by
  unfold heapWith
  split
  · exact h.heap t c ht
  · exact ht

theorem At.heapWith_there (h : At W B q Own first n Φ s env F d) (gone : List Nat) : ∀ t c, heapWith F gone d.store Φ t = some c → Store.cell? d.store t = some c := fun t c ht => by
  unfold heapWith at ht
  split at ht
  · exact ht
  · exact h.heap t c ht

/-- What is given away was data already, or it's new. -/
theorem At.heapWith_new (h : At W B q Own first n Φ s env F d) {gone : List Nat} (above : ∀ r ∈ gone, n ≤ r) : ∀ t c, heapWith F gone d.store Φ t = some c → Φ t = some c ∨ first.size ≤ t := fun t c ht => by
  unfold heapWith at ht
  split at ht
  · next hg =>
    obtain ⟨r, hr, e⟩ := List.any_eq_true.1 hg
    have e : (F.addr r : Nat) = t := Nat.beq_eq.mp e
    cases hf : F.fixed r with
    | false => exact .inr (by rw [← e]; exact h.high r (above r hr) hf)
    | true =>
      obtain ⟨c', hc⟩ := Option.isSome_iff_exists.1 (h.owned r (above r hr) hf)
      rw [e] at hc
      have := h.heap t c' hc
      rw [show Store.cell? d.store t = some c from ht] at this
      cases this; exact .inl hc
  · exact .inl ht

/-- Where the small store has such a cell, the real one has it, too, with the values in the place of the unknowns. -/
theorem filled_only {F : Filling sorts} {σ τ : Store} (hF : Filled F σ τ) (hu : ∀ r t, F.unsaid r t = false) (hs : ∀ r, F.secret r = false) {r : Nat} {kind : Name} {fields : List (Name × Val sorts)}
    {ps : Props} {c : Cell} (is : Only c kind fields ps) (h : hasCell σ r c = true) :
    ∃ e, Store.cell? τ (F.addr r) = some e ∧ Only e kind (F.fields fields) (ps.map fun p => (F.key p.1, F.property p.2)) := by
  unfold hasCell at h
  split at h
  case h_2 => cases h
  next d hd =>
  obtain ⟨k, f, el, pr, bi, su⟩ := sameCell_spec h
  have hc := hF.cells r
  rw [hd] at hc
  cases he : Store.cell? τ (F.addr r) with
  | none => rw [he] at hc; cases hc
  | some e =>
    rw [he] at hc
    cases hc
    next hc =>
    have fields_ := hc.fields
    rw [others_none (F.hidden_none (hs r)), others_none (F.hidden_none (hs r))] at fields_
    have bindings_ := hc.bindings
    rw [others_none (hu r), others_none (hu r)] at bindings_
    exact ⟨e, rfl, by rw [hc.kind, ← k]; exact is.kind, by rw [fields_, ← f, is.fields], by rw [hc.elems, ← el, is.elems]; rfl, by rw [hc.props.all (hu r), ← pr, is.props],
      by rw [bindings_, ← bi, is.bindings]; rfl, by rw [hc.suspended, ← su, is.suspended]; rfl⟩

theorem zip_names {F : Filling sorts} : ∀ {ps : List (Text × Made)} {ds : List (Text × Data)}, ds.map (·.1) = ps.map (·.1) →
    (ds.map (·.1)).zip (ps.map fun p => F.lang p.2.value) = (ps.map fun p => (p.1, p.2.value)).map fun p => (p.1, F.lang p.2)
  | [], ds, _ => by cases ds <;> rfl
  | (s, x) :: ps, [], h => by cases h
  | (s, x) :: ps, (t, d) :: ds, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have := zip_names (F := F) h.2
    simp only [List.map_cons, List.zip_cons_cons, List.map_map] at this ⊢
    rw [this, h.1]

mutual
/-- spec 031 DEC-5: what a piece has made, and what is in it, stands for the data that the small program says, as soon as its cells are data. -/
theorem At.made (h : At W B q Own first n Φ s env F d) (proto : W.protos.isIn W.ground.store.size = true) {gone : List Nat} : ∀ {x : Made} {e : Data}, x.isThere W s.K s.store n = true → x.data env = some e →
    (∀ r ∈ x.cells, r ∈ gone) → Stands B W.protos (heapWith F gone d.store Φ) (F.val x.value.val) e
  | .val v, e, ht, hd, _ => (h.data ht hd).more (h.heapWith_more gone)
  | .object r l ps, e, ht, hd, hg => by
    simp only [Made.isThere, Bool.and_eq_true, Nat.ble_eq] at ht
    obtain ⟨⟨⟨⟨_, _⟩, here⟩, list⟩, parts⟩ := ht
    unfold Made.data at hd
    split at hd
    case h_2 => cases hd
    next ds hds =>
    cases hd
    obtain ⟨names, each⟩ := h.parts_made proto parts hds (gone := gone) fun r hr => hg r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    obtain ⟨c, hc, is⟩ := filled_only h.under.store h.unsaid h.secret ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ here
    obtain ⟨e, he, empty⟩ := filled_only h.under.store h.unsaid h.secret ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ list
    have small := Nat.blt_eq.mp (Bool.and_eq_true_iff.1 proto).1
    have rl : r ∈ gone := hg r List.mem_cons_self
    have ll : l ∈ gone := hg l (List.mem_cons_of_mem _ List.mem_cons_self)
    refine .object (ws := ps.map fun p => F.lang p.2.value) (r := F.addr r) (l := F.addr l) ((heapWith_gone rl).trans hc) ?_ ((heapWith_gone ll).trans he) empty
      (by have := congrArg List.length names; simpa using this.symm) fun i s' d' w hp hw => ?_
    · rw [zip_names names, named_map F]
      have fields_ : F.fields (objectFields W.protos.object l) = objectFields (B.addr W.protos.object) (F.addr l) := by
        simp only [objectFields, Filling.fields, List.map_cons, List.map_nil, Filling.val, h.ground.addr _ small]
      rw [← fields_]; exact is
    · rw [List.getElem?_map] at hw
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      exact each i s' d' x hp hx
  | .list r l es, e, ht, hd, hg => by
    simp only [Made.isThere, Bool.and_eq_true, Nat.ble_eq] at ht
    obtain ⟨⟨⟨⟨_, _⟩, here⟩, list⟩, parts⟩ := ht
    unfold Made.data at hd
    split at hd
    case h_2 => cases hd
    next ds hds =>
    split at hd
    case isFalse => cases hd
    next few =>
    cases hd
    obtain ⟨size, each⟩ := h.all_made proto parts hds (gone := gone) fun r hr => hg r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    obtain ⟨c, hc, is⟩ := filled_only h.under.store h.unsaid h.secret ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ here
    obtain ⟨e, he, empty⟩ := filled_only h.under.store h.unsaid h.secret ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ list
    have small := Nat.blt_eq.mp (Bool.and_eq_true_iff.1 proto).2
    have rl : r ∈ gone := hg r List.mem_cons_self
    have ll : l ∈ gone := hg l (List.mem_cons_of_mem _ List.mem_cons_self)
    refine .list (ws := es.map fun x => F.lang x.value) (r := F.addr r) (l := F.addr l) ((heapWith_gone rl).trans hc) ?_ ((heapWith_gone ll).trans he) empty
      (by rw [List.length_map]; exact size.symm) few fun i d' w hp hw => ?_
    · have vals : (es.map fun x => F.lang x.value) = (es.map Made.value).map F.lang := by rw [List.map_map]; rfl
      rw [vals, elements_map F]
      have fields_ : F.fields (arrayFields W.protos.array l) = arrayFields (B.addr W.protos.array) (F.addr l) := by
        simp only [arrayFields, objectFields, Filling.fields, List.cons_append, List.nil_append, List.map_cons, List.map_nil, Filling.val, h.ground.addr _ small]
      rw [← fields_]; exact is
    · rw [List.getElem?_map] at hw
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      exact each i d' x hp hx
theorem At.parts_made (h : At W B q Own first n Φ s env F d) (proto : W.protos.isIn W.ground.store.size = true) {gone : List Nat} : ∀ {ps : List (Text × Made)} {ds : List (Text × Data)},
    partsThere W s.K s.store n ps = true → partsData env ps = some ds → (∀ r ∈ partsCells ps, r ∈ gone) →
      ds.map (·.1) = ps.map (·.1) ∧ ∀ (i : Nat) (t : Text) (e : Data) (x : Text × Made), ds[i]? = some (t, e) → ps[i]? = some x → Stands B W.protos (heapWith F gone d.store Φ) (F.lang x.2.value).val e
  | [], ds, _, hd, _ => by cases hd; exact ⟨rfl, fun _ _ _ _ hp => by cases hp⟩
  | (t, x) :: ps, ds, ht, hd, hg => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 ht
    unfold partsData at hd
    split at hd
    case h_2 => cases hd
    next e ds' he hds =>
    cases hd
    have one := h.made proto h₁ he (gone := gone) fun r hr => hg r (List.mem_append_left _ hr)
    obtain ⟨names, each⟩ := h.parts_made proto h₂ hds (gone := gone) fun r hr => hg r (List.mem_append_right _ hr)
    refine ⟨by rw [List.map_cons, List.map_cons, names], fun i t' e' x' hp hx => ?_⟩
    cases i with
    | zero => cases hp; cases hx; exact one
    | succ i => exact each i t' e' x' hp hx
theorem At.all_made (h : At W B q Own first n Φ s env F d) (proto : W.protos.isIn W.ground.store.size = true) {gone : List Nat} : ∀ {xs : List Made} {ds : List Data},
    madeThere W s.K s.store n xs = true → madeData env xs = some ds → (∀ r ∈ madeCells xs, r ∈ gone) →
      ds.length = xs.length ∧ ∀ (i : Nat) (e : Data) (x : Made), ds[i]? = some e → xs[i]? = some x → Stands B W.protos (heapWith F gone d.store Φ) (F.lang x.value).val e
  | [], ds, _, hd, _ => by cases hd; exact ⟨rfl, fun _ _ _ hp => by cases hp⟩
  | x :: xs, ds, ht, hd, hg => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 ht
    unfold madeData at hd
    split at hd
    case h_2 => cases hd
    next e ds' he hds =>
    cases hd
    have one := h.made proto h₁ he (gone := gone) fun r hr => hg r (List.mem_append_left _ hr)
    obtain ⟨size, each⟩ := h.all_made proto h₂ hds (gone := gone) fun r hr => hg r (List.mem_append_right _ hr)
    refine ⟨congrArg Nat.succ size, fun i e' x' hp hx => ?_⟩
    cases i with
    | zero => cases hp; cases hx; exact one
    | succ i => exact each i e' x' hp hx
end

mutual
/-- The cells are there, and came after the first `n` ones. -/
theorem made_above {K : Knowledge sorts} {σ : Store} {n : Nat} : ∀ {x : Made}, x.isThere W K σ n = true → ∀ r ∈ x.cells, n ≤ r ∧ r < σ.size ∧ (σ.cell? r).isSome = true
  | .val _, _ => fun _ hr => by cases hr
  | .object r l ps, h | .list r l ps, h => by
    simp only [Made.isThere, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
    have small {r : Nat} {c : Cell} (h : hasCell σ r c = true) : r < σ.size ∧ (σ.cell? r).isSome = true := by
      unfold hasCell at h
      cases hc : σ.cell? r with
      | none => rw [hc] at h; cases h
      | some => exact ⟨Nat.lt_of_not_le fun le => (by rw [show σ.cell? r = none from Memory.get?_none _ le] at hc; cases hc), rfl⟩
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨h₁, small h₃⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨h₂, small h₄⟩
      · first | exact parts_above h₅ t ht | exact all_above h₅ t ht
theorem parts_above {K : Knowledge sorts} {σ : Store} {n : Nat} : ∀ {ps : List (Text × Made)}, partsThere W K σ n ps = true → ∀ r ∈ partsCells ps, n ≤ r ∧ r < σ.size ∧ (σ.cell? r).isSome = true
  | [], _ => fun _ hr => by cases hr
  | (_, x) :: ps, h => fun r hr => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
    exact (List.mem_append.1 hr).elim (made_above h₁ r) (parts_above h₂ r)
theorem all_above {K : Knowledge sorts} {σ : Store} {n : Nat} : ∀ {xs : List Made}, madeThere W K σ n xs = true → ∀ r ∈ madeCells xs, n ≤ r ∧ r < σ.size ∧ (σ.cell? r).isSome = true
  | [], _ => fun _ hr => by cases hr
  | x :: xs, h => fun r hr => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
    exact (List.mem_append.1 hr).elim (made_above h₁ r) (all_above h₂ r)
end

end

end Facts.Pieces
