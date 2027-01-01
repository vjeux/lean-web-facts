import Facts.Conditions

/-!
# More primitives on Lists, with unknowns

A search in a List compares its elements with a value, and an element can be an unknown even when that value is none. So a search has a condition: it has to be
known of the elements whether they are the same (spec 020 FR8, spec 025 FR2).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## Searches -/

/-- Whether it is known of each element of a List if it is the one that is looked for, up to that one. -/
def tellsFirst : Check M := fun K _ args σ => match args with
  | .list r :: v :: more => (K.amongIn (!more.isEmpty) v (M.elems σ r)).isSome
  | _ => true

/-- The same of all elements. -/
def tellsElements : Check M := fun K _ args σ => match args with
  | .list r :: v :: more => (M.elems σ r).all fun w => (K.sameIn (!more.isEmpty) v w).isSome
  | _ => true

theorem position_eq (hF : F.Knows K) {byValue : Bool} {v : Value M} : ∀ {ws : List (Value M)} (i : Nat), (K.amongIn byValue v ws).isSome = true →
    Prim.position (sameIn byValue (F.val v)) i (ws.map F.val) = Prim.position (sameIn byValue v) i ws
  | [], _, _ => rfl
  | w :: ws, i, hk => by
    unfold Knowledge.amongIn at hk
    cases hs : K.sameIn byValue v w with
    | none => simp only [hs] at hk; cases hk
    | some b =>
      simp only [List.map_cons, Prim.position, Knowledge.sameIn_sound hF hs, Knowledge.sameIn_here hs]
      cases b with
      | true => rfl
      | false => simp only [hs] at hk; exact position_eq hF (i + 1) hk

theorem count_eq (hF : F.Knows K) {byValue : Bool} {v : Value M} : ∀ {ws : List (Value M)}, (∀ w ∈ ws, (K.sameIn byValue v w).isSome = true) →
    Prim.count (sameIn byValue (F.val v)) (ws.map F.val) = Prim.count (sameIn byValue v) ws
  | [], _ => rfl
  | w :: ws, hk => by
    obtain ⟨b, hs⟩ := Option.isSome_iff_exists.1 (hk w (.head _))
    simp only [List.map_cons, Prim.count, Knowledge.sameIn_sound hF hs, Knowledge.sameIn_here hs, count_eq hF fun w hw => hk w (.tail _ hw)]

/-! ## New Lists, and Lists of numbers -/

/-- A new List of natural numbers. -/
theorem newNats_alike (h : Fills M F R) (hR : R σ τ) (ns : List Nat) : Alike F R F.val (Prim.newList (ns.map Prim.nat) σ) (Prim.newList (ns.map Prim.nat) τ) :=
  newList_alike' h hR (by rw [List.map_map]; rfl)

/-- The natural numbers that a List holds: none of them is an unknown. -/
theorem natsOf_sound : ∀ {vs : List (Value M)} {ns : List Nat}, natsOf vs = some ns → natsOf (vs.map F.val) = some ns
  | [], _, h => h
  | v :: vs, ns, h => by
    unfold natsOf at h
    split at h
    · next he => cases he
    · next n ws he =>
      cases he
      split at h
      · next ms hm => simp only [List.map_cons, Filling.val, natsOf, natsOf_sound hm]; exact h
      · cases h
    · cases h

/-- The same, when nothing in the List is an unknown. -/
theorem natsOf_eq : ∀ {vs : List (Value M)}, Known F vs → natsOf (vs.map F.val) = natsOf vs
  | [], _ => rfl
  | v :: vs, hk => by
    cases v with
    | math a => cases a with
      | int n => cases n with
        | ofNat n => simp only [List.map_cons, Filling.val, natsOf, natsOf_eq hk.tail]
        | negSucc n => rfl
      | _ => rfl
    | sym r => rw [List.map_cons]; by_unknown
    | real x => rw [List.map_cons, F.val_known_real hk.head]; rfl
    | _ => rfl

/-! ## Sorting -/

theorem natsOf_both (both : F.both = true) (vs : List (Value M)) : natsOf (vs.map F.val) = natsOf vs := natsOf_eq fun v _ => F.both_isUnknown both v

theorem insertBy_sound (h : Fills M F R) (hR : R σ τ) (f : Name) (hn : ∀ r, F.hidden r f = false) (k : Int) (v : Value M) : ∀ {vs ws : List (Value M)}, Prim.insertBy σ f k v vs = some ws →
    Prim.insertBy τ f k (F.val v) (vs.map F.val) = some (ws.map F.val)
  | [], _, hi => by cases hi; rfl
  | u :: vs, ws, hi => by
    unfold Prim.insertBy at hi
    split at hi
    · next he => cases he
    · next s _ he =>
      cases he
      split at hi
      · next m hm =>
        simp only [List.map_cons, Filling.val, Prim.insertBy, h.field s f hR (hn s), hm]
        split at hi
        · cases hi; rfl
        · split at hi
          · next ws hs => cases hi; simp only [insertBy_sound h hR f hn k v hs]; rfl
          · cases hi
      · cases hi
    · cases hi

theorem insertBy_none (h : Fills M F R) (hR : R σ τ) (both : F.both = true) (f : Name) (hf : ∀ r, F.hidden r f = false) (k : Int) (v : Value M) : ∀ {vs : List (Value M)}, Prim.insertBy σ f k v vs = none →
    Prim.insertBy τ f k (F.val v) (vs.map F.val) = none
  | [], hi => by cases hi
  | u :: vs, hi => by
    cases u with
    | record s =>
      simp only [List.map_cons, Filling.val, Prim.insertBy, h.field s f hR (hf s)] at hi ⊢
      revert hi
      cases M.field σ s f with
      | math m => cases m with
        | int j =>
          simp only [Filling.val]
          split
          · exact nofun
          · intro hi
            cases hn : Prim.insertBy σ f k v vs with
            | none => rw [insertBy_none h hR both f hf k v hn]
            | some => rw [hn] at hi; cases hi
        | _ => exact fun _ => rfl
      | sym r => intro _; rw [F.both_sym both]
      | real x => intro _; rw [F.both_real both]
      | _ => exact fun _ => rfl
    | sym r => rw [List.map_cons, F.both_sym both]; rfl
    | real x => rw [List.map_cons, F.both_real both]; rfl
    | _ => rfl

theorem sortRecords_sound (h : Fills M F R) (hR : R σ τ) (f : Name) (hn : ∀ r, F.hidden r f = false) : ∀ {vs sorted ws : List (Value M)}, Prim.sortRecords σ f vs sorted = some ws →
    Prim.sortRecords τ f (vs.map F.val) (sorted.map F.val) = some (ws.map F.val)
  | [], _, _, hs => by cases hs; rfl
  | u :: vs, sorted, ws, hs => by
    unfold Prim.sortRecords at hs
    split at hs
    · next he => cases he
    · next s _ he =>
      cases he
      split at hs
      · next k hk =>
        simp only [List.map_cons, Filling.val, Prim.sortRecords, h.field s f hR (hn s), hk]
        split at hs
        · next sorted hi =>
          have hi := insertBy_sound h hR f hn k (.record s) hi
          simp only [Filling.val] at hi
          rw [hi]
          exact sortRecords_sound h hR f hn hs
        · cases hs
      · cases hs
    · cases hs

theorem sortRecords_none (h : Fills M F R) (hR : R σ τ) (both : F.both = true) (f : Name) (hn : ∀ r, F.hidden r f = false) : ∀ {vs sorted : List (Value M)}, Prim.sortRecords σ f vs sorted = none →
    Prim.sortRecords τ f (vs.map F.val) (sorted.map F.val) = none
  | [], _, hs => by cases hs
  | u :: vs, sorted, hs => by
    cases u with
    | record s =>
      simp only [List.map_cons, Filling.val, Prim.sortRecords, h.field s f hR (hn s)] at hs ⊢
      revert hs
      cases M.field σ s f with
      | math m => cases m with
        | int k =>
          simp only [Filling.val]
          cases hi : Prim.insertBy σ f k (.record s) sorted with
          | none =>
            have hi := insertBy_none h hR both f hn k (.record s) hi
            simp only [Filling.val] at hi
            intro _; rw [hi]
          | some ws =>
            have hi := insertBy_sound h hR f hn k (.record s) hi
            simp only [Filling.val] at hi
            intro hs; rw [hi]; exact sortRecords_none h hR both f hn hs
        | _ => exact fun _ => rfl
      | sym r => intro _; rw [F.both_sym both]
      | real x => intro _; rw [F.both_real both]
      | _ => exact fun _ => rfl
    | sym r => rw [List.map_cons, F.both_sym both]; rfl
    | real x => rw [List.map_cons, F.both_real both]; rfl
    | _ => rfl

/-! ## Entries -/

/-- Whether it is known if the implementation has the fields of a Record, and what each of them is. -/
def hasFields : Check M := fun K _ args σ => match args with
  | [.record r] => !K.hides r && K.knowsAsked σ r
  | _ => true

/-- Whether the store says what a field is by which Records are sorted. -/
def tellsOrder : Check M := fun K _ args _ => match args with
  | [.list _, .enum f] => K.tellsEach f
  | _ => true

theorem pairs_alike (h : Fills M F R) : ∀ (fs : List (Name × Value M)) {σ τ : M.Store}, R σ τ →
    (Prim.pairs (F.fields fs) τ).1 = (Prim.pairs fs σ).1.map F.val ∧ R (Prim.pairs fs σ).2 (Prim.pairs (F.fields fs) τ).2
  | [], _, _, hR => ⟨rfl, hR⟩
  | (f, v) :: fs, σ, τ, hR => by
    have hr := h.alloc_ref n%"List" [] hR
    have hs := h.setElems (M.alloc σ n%"List" []).1 [.enum f, v] (h.alloc n%"List" [] hR) (h.alloc_alone n%"List" [] hR)
    rw [← hr] at hs
    have ih := pairs_alike h fs hs
    refine ⟨?_, ih.2⟩
    show Val.list (M.alloc τ n%"List" []).1 :: (Prim.pairs (F.fields fs) _).1 = _ :: _
    exact congr (congrArg _ (congrArg Val.list hr)) ih.1

namespace Prims

/-- spec 025 FR2: "the index of" a value, when it is known of each element up to that one whether it is it. -/
theorem indexOf : CarriesIf (M := M) tellsFirst Prim.indexOf := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.indexOf
  split
  · next r v more =>
    simp only [List.map_cons, Filling.val, List.isEmpty_map, h.elems r hR, position_eq hF 0 hs]
    split
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem occurrences : CarriesIf (M := M) tellsElements Prim.occurrences := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.occurrences
  split
  · next r v more =>
    simp only [List.map_cons, Filling.val, List.isEmpty_map, h.elems r hR, count_eq hF (List.all_eq_true.1 hs)]
    exact .ok hR
  · exact .fail

theorem allButLast : Follows (M := M) Prim.allButLast := by
  intro F R h E σ τ hR args hk
  unfold Prim.allButLast
  split
  · next r =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR]
    cases M.elems σ r with
    | nil => exact .fail
    | cons v vs =>
      show Alike F R F.val (Prim.newList (v :: vs).dropLast σ) (Prim.newList ((v :: vs).map F.val).dropLast τ)
      rw [← List.map_dropLast]
      exact newList_alike h hR _
  · exact .fail

theorem sortedBy : CarriesIf (M := M) tellsOrder Prim.sortedBy := by
  intro F K R h hF E σ τ hR args hc hn
  unfold Prim.sortedBy
  split
  · next r f =>
    have hn := hF.tellsEach (show K.tellsEach f = true from hn)
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR]
    cases hs : Prim.sortRecords σ f (M.elems σ r) [] with
    | none =>
      refine .fail fun both => ?_
      have hs := sortRecords_none h hR both f hn hs
      rw [List.map_nil] at hs
      rw [hs]; failed
    | some vs =>
      have hs := sortRecords_sound h hR f hn hs
      rw [List.map_nil] at hs
      rw [hs]
      exact newList_alike h hR vs
  · exact .fail

/-- "the entries of" a Record, when it has all of its fields itself, or it is known that it hasn't. -/
theorem entries : CarriesIf (M := M) hasFields Prim.entries := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.entries
  split
  · next r =>
    obtain ⟨hn, hs⟩ := Bool.and_eq_true_iff.1 hs
    simp only [List.map_cons, List.map_nil, Filling.val, allFieldsOf_eq h hF hR hs (hF.hidesNot (by simpa only [Bool.not_eq_true'] using hn))]
    cases Prim.allFieldsOf σ r with
    | error why => exact .fail
    | ok fs =>
      have hp := pairs_alike h fs hR
      show Alike F R F.val (Prim.newList (Prim.pairs fs σ).1 (Prim.pairs fs σ).2) (Prim.newList (Prim.pairs (F.fields fs) τ).1 (Prim.pairs (F.fields fs) τ).2)
      rw [hp.1]
      exact newList_alike h hp.2 _
  · exact .fail

end Prims

end Facts
