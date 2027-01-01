import Facts.Evaluate

/-!
# Collecting garbage

An engine can take what nothing in use refers to out of the places that hold it weakly (§9.9, `Ecma.Machine.Garbage`). With unknowns it takes what the search of `Facts.Garbage`
finds: what the machine takes with any values in their place, each thing where it is there (spec 020 FR8). Where an unknown that can be an object would have to be looked at, it stops.
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-! ## Taking it -/

/-- Empties the entries whose key is taken, when it is known of each key whether it is (`Garbage.emptyEntries`). -/
def Knowledge.emptyEntries (K : Knowledge M.toSorts) (isTaken : Value M → Bool) : List Ref → M.Store → Option M.Store
  | [], σ => some σ
  | p :: ps, σ => match K.sees (M.field σ p n%"Key") with
    | true => K.emptyEntries isTaken ps (match isTaken (M.field σ p n%"Key") with
      | true => Garbage.emptyField p n%"Value" (Garbage.emptyField p n%"Key" σ)
      | false => σ)
    | false => none

/-- Whether all addresses in a WeakSet are known. -/
def Knowledge.seesSet (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) : Bool :=
  K.sees (M.field σ r n%"WeakSetData") && K.seesAll (Garbage.elemsOf σ (M.field σ r n%"WeakSetData"))

/-- Takes what is taken out of the places that hold it weakly, at each of some addresses (`Garbage.take`). -/
def Knowledge.take (K : Knowledge M.toSorts) (isTaken : Value M → Bool) : List Ref → M.Store → Option M.Store
  | [], σ => some σ
  | r :: rs, σ => match K.sees (M.field σ r n%"WeakRefTarget") && K.seesEntries σ r && K.seesSet (Garbage.emptyTarget isTaken r σ) r with
    | true => match K.emptyEntries isTaken (K.entriesOf σ r) (Garbage.emptySet isTaken r (Garbage.emptyTarget isTaken r σ)) with
      | some σ => K.take isTaken rs σ
      | none => none
    | false => none

/-- Whether something is a FinalizationRegistry with a cell about something that is taken (`Garbage.hasTaken`). -/
def Knowledge.hasTaken (K : Knowledge M.toSorts) (σ : M.Store) (isTaken : Value M → Bool) (r : Ref) : Bool :=
  (K.refsOfList (Garbage.elemsOf σ (M.field σ r n%"Cells"))).any fun c => isTaken (M.field σ c n%"WeakRefTarget")

/-- Whether it is known what its cells are about. -/
def Knowledge.seesCells (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) : Bool :=
  K.sees (M.field σ r n%"Cells") && K.seesAll (Garbage.elemsOf σ (M.field σ r n%"Cells")) &&
    (K.refsOfList (Garbage.elemsOf σ (M.field σ r n%"Cells"))).all fun c => K.sees (M.field σ c n%"WeakRefTarget")

/-- Which of `chosen` can be taken together (`Garbage.together`). -/
def Knowledge.together (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) : Except Fault (Garbage.Taking M) :=
  match K.garbage home σ roots with
  | .error why => .error why
  | .ok vs =>
    let asked := Garbage.Marks.addAll (K.refsOfList chosen) (.new σ)
    match K.seesAll vs && K.seesAll chosen with
    | false => .error unknownFault
    | true => match K.reached home σ (K.addRefsOfList (vs.filter fun v => !K.hasAny asked v) roots) with
      | .error why => .error why
      | .ok f => .ok { holders := f.holders.reverse, isTaken := fun v => K.hasAny asked v && !K.hasAny f.marks v }

/-- Takes what can be taken of `chosen` (`Garbage.collect`). -/
def Knowledge.collect (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) : Except Fault (List Ref × M.Store) :=
  match K.together home σ roots chosen with
  | .error why => .error why
  | .ok t => match t.holders.all (K.seesCells σ), K.take t.isTaken t.holders σ with
    | true, some σ' => .ok (t.holders.filter (K.hasTaken σ t.isTaken), σ')
    | _, _ => .error unknownFault

theorem emptyField_keeps (h : Fills M F R) (alone : ∀ r, F.fixed r = false) (hR : R σ τ) (r : Ref) (f : Name) : R (Garbage.emptyField r f σ) (Garbage.emptyField (F.addr r) f τ) := by
  unfold Garbage.emptyField
  rw [h.kind r hR]
  cases M.kind σ r with
  | none => exact hR
  | some _ => exact h.setField r f Garbage.empty hR (alone r)

section
variable {isTaken isTaken' : Value M → Bool} (ht : ∀ v, K.sees v = true → isTaken' (F.val v) = isTaken v)
include ht

theorem emptyTarget_keeps (h : Fills M F R) (alone : ∀ r, F.fixed r = false) (hR : R σ τ) {r : Ref} (hs : K.sees (M.field σ r n%"WeakRefTarget") = true) :
    R (Garbage.emptyTarget isTaken r σ) (Garbage.emptyTarget isTaken' (F.addr r) τ) := by
  unfold Garbage.emptyTarget
  rw [h.plain r _ hR, ht _ hs]
  cases isTaken (M.field σ r n%"WeakRefTarget") with
  | true => exact emptyField_keeps h alone hR r _
  | false => exact hR

theorem emptyMembers_map : ∀ {vs : List (Value M)}, K.seesAll vs = true → Garbage.emptyMembers isTaken' (vs.map F.val) = (Garbage.emptyMembers isTaken vs).map F.val
  | [], _ => rfl
  | v :: vs, hs => by
    obtain ⟨hv, hs⟩ := seesAll_cons hs
    simp only [List.map_cons, Garbage.emptyMembers, ht v hv, emptyMembers_map hs]
    cases isTaken v <;> rfl

theorem emptySet_keeps (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.fixed r = false) (hR : R σ τ) {r : Ref} (hs : K.seesSet σ r = true) : R (Garbage.emptySet isTaken r σ) (Garbage.emptySet isTaken' (F.addr r) τ) := by
  unfold Knowledge.seesSet at hs
  unfold Garbage.emptySet
  rw [h.plain r _ hR]
  revert hs
  cases M.field σ r n%"WeakSetData" with
  | list l =>
    intro hs
    have hs : K.seesAll (M.elems σ l) = true := (Bool.and_eq_true_iff.1 hs).2
    simp only [Filling.val, h.elems l hR, h.kind l hR, List.any_map, emptyMembers_map ht hs]
    rw [show (M.elems σ l).any (isTaken' ∘ F.val) = (M.elems σ l).any isTaken from any_eq fun v hv => ht v (seesAll_mem hs v hv)]
    cases (M.elems σ l).any isTaken with
    | false => exact hR
    | true => cases M.kind σ l with
      | none => exact hR
      | some _ => exact h.setElems l _ hR (alone l)
  | sym s => intro _; obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang s; rw [e]; cases w <;> first | (cases hw; done) | exact hR
  | real x => intro hs; rcases F.real_cases (sees_hides hF (v := .real x) (Bool.and_eq_true_iff.1 hs).1) with e | ⟨_, e⟩ <;> rw [e] <;> exact hR
  | _ => exact fun _ => hR

theorem emptyEntries_keeps (h : Fills M F R) (alone : ∀ r, F.fixed r = false) : ∀ {ps : List Ref} {σ τ σ' : M.Store}, R σ τ → K.emptyEntries isTaken ps σ = some σ' →
    R σ' (Garbage.emptyEntries isTaken' (ps.map F.addr) τ)
  | [], _, _, _, hR, hs => by cases hs; exact hR
  | p :: ps, σ, τ, _, hR, hs => by
    unfold Knowledge.emptyEntries at hs
    split at hs
    case h_2 => cases hs
    next hv =>
    simp only [List.map_cons, Garbage.emptyEntries]
    refine emptyEntries_keeps h alone ?_ hs
    rw [h.plain p _ hR, ht _ hv]
    cases isTaken (M.field σ p n%"Key") with
    | true => exact emptyField_keeps h alone (emptyField_keeps h alone hR p _) p _
    | false => exact hR

theorem take_keeps (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.fixed r = false) : ∀ {rs : List Ref} {σ τ σ' : M.Store}, R σ τ → K.take isTaken rs σ = some σ' → R σ' (Garbage.take isTaken' (rs.map F.addr) τ)
  | [], _, _, _, hR, hs => by cases hs; exact hR
  | r :: rs, σ, τ, _, hR, hs => by
    unfold Knowledge.take at hs
    split at hs
    case h_2 => cases hs
    next seen =>
    simp only [Bool.and_eq_true] at seen
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := seen
    split at hs
    case h_2 => cases hs
    next he =>
    simp only [List.map_cons, Garbage.take, entriesOf_val h hF hR h₂]
    exact take_keeps h hF alone (emptyEntries_keeps ht h alone (emptySet_keeps ht h hF alone (emptyTarget_keeps ht h alone hR h₁) h₃) he) hs

theorem hasTaken_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {r : Ref} (hs : K.seesCells σ r = true) : Garbage.hasTaken τ isTaken' (F.addr r) = K.hasTaken σ isTaken r := by
  simp only [Knowledge.seesCells, Bool.and_eq_true] at hs
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hs
  unfold Garbage.hasTaken Knowledge.hasTaken
  rw [h.plain r _ hR, elemsOf_val h hF hR h₁, refsOfList_val hF h₂, List.any_map]
  refine any_eq fun c hc => ?_
  show isTaken' (M.field τ (F.addr c) n%"WeakRefTarget") = _
  rw [h.plain c _ hR, ht _ (List.all_eq_true.1 h₃ c hc)]

end

/-- What is taken is the same, each thing where it is. -/
structure TakingFilled (F : Filling M.toSorts) (K : Knowledge M.toSorts) (t t' : Garbage.Taking M) : Prop where
  holders : t'.holders = t.holders.map F.addr
  isTaken : ∀ v, K.sees v = true → t'.isTaken (F.val v) = t.isTaken v

theorem together_filled (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.fixed r = false) (hR : R σ τ) (home : Name) (roots : List Ref) (chosen : List (Value M)) {t : Garbage.Taking M}
    (hs : K.together home σ roots chosen = .ok t) : ∃ t', Garbage.together home τ (roots.map F.addr) (chosen.map F.val) = some t' ∧ TakingFilled F K t t' := by
  unfold Knowledge.together at hs
  unfold Garbage.together
  cases hg : K.garbage home σ roots with
  | error => rw [hg] at hs; cases hs
  | ok vs =>
    rw [hg] at hs
    rw [garbage_filled h hF (fun r => F.shared_of_fixed (alone r)) hR home roots hg]
    simp only at hs ⊢
    split at hs
    · cases hs
    next seen =>
    obtain ⟨sv, sc⟩ := Bool.and_eq_true_iff.1 seen
    have ha : MarksFilled F (Garbage.Marks.addAll (K.refsOfList chosen) (.new σ)) (Garbage.Marks.addAll (Val.refsOfList (chosen.map F.val)) (.new τ)) := by
      rw [refsOfList_val hF sc]
      exact (MarksFilled.new σ τ).addAll (fun r => F.shared_of_fixed (alone r)) _
    revert ha
    generalize Garbage.Marks.addAll (K.refsOfList chosen) (.new σ) = asked at hs
    generalize Garbage.Marks.addAll (Val.refsOfList (chosen.map F.val)) (.new τ) = asked'
    intro ha
    have hv : (vs.map F.val).filter (fun v => !asked'.hasAny v) = (vs.filter fun v => !K.hasAny asked v).map F.val := by
      rw [List.filter_map]
      exact congrArg (List.map F.val) (List.filter_congr fun v hv => congrArg not (ha.hasAny hF (seesAll_mem sv v hv)))
    rw [hv, addRefsOfList_val hF (seesAll_of fun v hv => seesAll_mem sv v (List.mem_filter.1 hv).1)]
    cases hr : K.reached home σ (K.addRefsOfList (vs.filter fun v => !K.hasAny asked v) roots) with
    | error => rw [hr] at hs; cases hs
    | ok f =>
      rw [hr] at hs
      cases hs
      obtain ⟨f', hf', hm, hh⟩ := reached_filled h hF (fun r => F.shared_of_fixed (alone r)) hR home _ hr
      rw [hf']
      refine ⟨_, rfl, ?_, fun v hs => ?_⟩
      · show f'.holders.reverse = _
        rw [hh, List.map_reverse]
      · show (asked'.hasAny (F.val v) && !f'.marks.hasAny (F.val v)) = (K.hasAny asked v && !K.hasAny f.marks v)
        rw [ha.hasAny hF hs, hm.hasAny hF hs]

theorem collect_filled (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.fixed r = false) (hR : R σ τ) (home : Name) (roots : List Ref) (chosen : List (Value M)) {registries : List Ref} {σ' : M.Store}
    (hs : K.collect home σ roots chosen = .ok (registries, σ')) :
    ∃ τ', Garbage.collect home τ (roots.map F.addr) (chosen.map F.val) = some (registries.map F.addr, τ') ∧ R σ' τ' := by
  unfold Knowledge.collect at hs
  unfold Garbage.collect
  cases hg : K.together home σ roots chosen with
  | error => rw [hg] at hs; cases hs
  | ok t =>
    rw [hg] at hs
    simp only at hs
    split at hs <;> cases hs
    next seen ht =>
    obtain ⟨t', ht', hh, hi⟩ := together_filled h hF alone hR home roots chosen hg
    rw [ht', Option.map_some, hh]
    refine ⟨_, congrArg (fun l => some (l, _)) ?_, take_keeps hi h hF alone hR ht⟩
    rw [List.filter_map]
    exact congrArg (List.map F.addr) (List.filter_congr fun r hr => hasTaken_eq hi h hF hR (List.all_eq_true.1 seen r hr))

/-! ## Where nothing is unknown, all of it is seen -/

section
variable (isTaken : Value M → Bool)

theorem emptyEntries_nothing : ∀ (ps : List Ref) (σ : M.Store), ((Knowledge.nothing : Knowledge M.toSorts).emptyEntries isTaken ps σ).isSome = true
  | [], _ => rfl
  | p :: ps, σ => by unfold Knowledge.emptyEntries; simp only [sees_nothing]; exact emptyEntries_nothing ps _

theorem take_nothing : ∀ (rs : List Ref) (σ : M.Store), ((Knowledge.nothing : Knowledge M.toSorts).take isTaken rs σ).isSome = true
  | [], _ => rfl
  | r :: rs, σ => by
    unfold Knowledge.take
    simp only [sees_nothing, seesEntries_nothing, Knowledge.seesSet, seesAll_nothing, Bool.and_self]
    split
    · exact take_nothing rs _
    · next hn => have := emptyEntries_nothing isTaken _ _ ▸ congrArg Option.isSome hn; cases this

theorem seesCells_nothing (σ : M.Store) (r : Ref) : (Knowledge.nothing : Knowledge M.toSorts).seesCells σ r = true := by
  simp only [Knowledge.seesCells, sees_nothing, seesAll_nothing, Bool.and_self, List.all_eq_true, implies_true, Bool.true_and]

end

/-- The machine's searches stop when these do because they have followed too many references. -/
theorem together_none (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.fixed r = false) (hR : R σ τ) (home : Name) (roots : List Ref) (chosen : List (Value M)) {why : Fault}
    (hs : K.together home σ roots chosen = .error why) (fails : F.fails why = true) :
    why = .limit n%"garbage" ∧ Garbage.together home τ (roots.map F.addr) (chosen.map F.val) = none := by
  unfold Knowledge.together at hs
  unfold Garbage.together
  cases hg : K.garbage home σ roots with
  | error => rw [hg] at hs; cases hs; have := garbage_none h hF (fun r => F.shared_of_fixed (alone r)) hR home roots hg fails; exact ⟨this.1, by rw [this.2]⟩
  | ok vs =>
    rw [hg] at hs
    rw [garbage_filled h hF (fun r => F.shared_of_fixed (alone r)) hR home roots hg]
    simp only at hs ⊢
    split at hs
    · next unseen =>
      cases hs
      rw [hF.both fails, seesAll_nothing, seesAll_nothing] at unseen; cases unseen
    next seen =>
    obtain ⟨sv, sc⟩ := Bool.and_eq_true_iff.1 seen
    have ha : MarksFilled F (Garbage.Marks.addAll (K.refsOfList chosen) (.new σ)) (Garbage.Marks.addAll (Val.refsOfList (chosen.map F.val)) (.new τ)) := by
      rw [refsOfList_val hF sc]
      exact (MarksFilled.new σ τ).addAll (fun r => F.shared_of_fixed (alone r)) _
    revert ha
    generalize Garbage.Marks.addAll (K.refsOfList chosen) (.new σ) = asked at hs
    generalize Garbage.Marks.addAll (Val.refsOfList (chosen.map F.val)) (.new τ) = asked'
    intro ha
    have hv : (vs.map F.val).filter (fun v => !asked'.hasAny v) = (vs.filter fun v => !K.hasAny asked v).map F.val := by
      rw [List.filter_map]
      exact congrArg (List.map F.val) (List.filter_congr fun v hv => congrArg not (ha.hasAny hF (seesAll_mem sv v hv)))
    rw [hv, addRefsOfList_val hF (seesAll_of fun v hv => seesAll_mem sv v (List.mem_filter.1 hv).1)]
    cases hr : K.reached home σ (K.addRefsOfList (vs.filter fun v => !K.hasAny asked v) roots) with
    | error => rw [hr] at hs; cases hs; have := reached_none h hF (fun r => F.shared_of_fixed (alone r)) hR home _ hr fails; exact ⟨this.1, by rw [this.2]⟩
    | ok f => rw [hr] at hs; cases hs

theorem collect_none (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.fixed r = false) (hR : R σ τ) (home : Name) (roots : List Ref) (chosen : List (Value M)) {why : Fault}
    (hs : K.collect home σ roots chosen = .error why) (fails : F.fails why = true) :
    why = .limit n%"garbage" ∧ Garbage.collect home τ (roots.map F.addr) (chosen.map F.val) = none := by
  unfold Knowledge.collect at hs
  unfold Garbage.collect
  cases hg : K.together home σ roots chosen with
  | error => rw [hg] at hs; cases hs; have := together_none h hF alone hR home roots chosen hg fails; exact ⟨this.1, by rw [this.2]; rfl⟩
  | ok t =>
    rw [hg] at hs
    simp only at hs
    split at hs <;> cases hs
    next hn =>
    obtain rfl := hF.both fails
    have := take_nothing (M := M) t.isTaken t.holders σ
    cases ht : (Knowledge.nothing : Knowledge M.toSorts).take t.isTaken t.holders σ with
    | none => rw [ht] at this; cases this
    | some σ' => exact absurd ht (hn _ (List.all_eq_true.2 fun r _ => seesCells_nothing (M := M) σ r))

/-- Takes what was chosen of the garbage, where some values are not known (`Act.takeGarbage`). -/
def Knowledge.takeGarbage (K : Knowledge M.toSorts) (E : Env M) (vs : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match vs, M.field σ E.agent n%"Signifier" with
  | [.list chosen, .list held, .list registries], .enum home => match K.fixesNone && (E.callers.all K.seesFrame && K.seesAll (M.elems σ held)) with
    | true => match K.collect home σ (K.roots E.callers cx E.agent ++ K.refsOfList (M.elems σ held)) (M.elems σ chosen) with
      | .ok (fgs, σ) => .ok (M.setElems σ registries (M.elems σ registries ++ fgs.map .obj)) cx
      | .error why => .fail why σ
    | false => .fail unknownFault σ
  | vs, v => .fail (K.reason (v :: vs) (.stuck n%"argument types")) σ

/-- spec 020 FR8: garbage is taken with unknowns as it is with any values in their place. -/
theorem takeGarbage_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (vs : List (Value M)) (cx : List Ref) :
    AlikeA F R (K.takeGarbage E vs σ cx) (Act.takeGarbage (F.env E) (vs.map F.val) τ (cx.map F.addr)) := by
  unfold Knowledge.takeGarbage
  split
  · next chosen held registries home hs =>
    split
    case h_2 =>
      next hn =>
      refine .fail fun both => ?_
      rw [hF.both both, seesAll_nothing, List.all_eq_true.2 fun f _ => seesFrame_nothing f] at hn
      cases hn
    next seen =>
    obtain ⟨h₀, seen⟩ := Bool.and_eq_true_iff.1 seen
    have alone := hF.mayAll h₀
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 seen
    split
    · next fgs σ' hg =>
      obtain ⟨τ', hg', hR'⟩ := collect_filled h hF alone hR home _ _ hg
      rw [List.map_append, ← refsOfList_val hF h₂, ← roots_val hF h₁, ← h.elems held hR, ← h.elems chosen hR] at hg'
      have hs' : M.field τ (F.env E).agent n%"Signifier" = .enum home := (h.plain _ _ hR).trans (by rw [hs]; rfl)
      simp only [List.map_cons, List.map_nil, Filling.val, Act.takeGarbage, hs']
      rw [show Garbage.collect home τ (Garbage.roots (F.env E).callers (cx.map F.addr) (F.env E).agent ++ Val.refsOfList (M.elems τ (F.addr held))) (M.elems τ (F.addr chosen)) = _ from hg']
      have := h.setElems registries (M.elems σ' registries ++ fgs.map .obj) hR' (alone registries)
      rw [List.map_append, ← h.elems registries hR', List.map_map] at this
      simp only [List.map_map]
      exact .ok this
    · next hn =>
      refine .fail fun fails => ?_
      obtain ⟨rfl, none_⟩ := collect_none h hF alone hR home _ _ hn fails
      rw [List.map_append, ← refsOfList_val hF h₂, ← roots_val hF h₁, ← h.elems held hR, ← h.elems chosen hR] at none_
      have hs' : M.field τ (F.env E).agent n%"Signifier" = .enum home := (h.plain _ _ hR).trans (by rw [hs]; rfl)
      simp only [List.map_cons, List.map_nil, Filling.val, Act.takeGarbage, hs']
      rw [show Garbage.collect home τ (Garbage.roots (F.env E).callers (cx.map F.addr) (F.env E).agent ++ Val.refsOfList (M.elems τ (F.addr held))) (M.elems τ (F.addr chosen)) = _ from none_]
      failed
  · exact .fail

end Facts
