import Facts.Questions

/-!
# How long an unknown String is, and what is cut out of it

The length of an unknown String is an unknown integer, and that of a concatenation is the sum of the lengths of its parts. So it is known where each part begins, as an integer that can be
unknown itself, and what is cut out of a concatenation is put together of what is cut out of its parts. No question is asked for that: what lies before the beginning of a part is nothing,
and so is what lies behind its end. Only where the standard says that the places are in the String, it has to be known that they are (spec 025 FR4, FR6).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts}

/-! ## The length -/

/-- How many code units a String has that is no concatenation. -/
def Knowledge.lengthOfOne (K : Knowledge M.toSorts) (v : Value M) : Told M.toSorts (Value M) :=
  match v with
  | .str s => .ok (.math (.int (M.strLength s)))
  | v => match K.isText v with
    | true => K.valueOf .length [v]
    | false => .error none

/-- How many some Strings have together. -/
def Knowledge.lengthOfAll (K : Knowledge M.toSorts) : List (Value M) → Told M.toSorts (Value M)
  | [] => .ok (.math (.int 0))
  | v :: vs => match K.lengthOfOne v, K.lengthOfAll vs with
    | .ok n, .ok m => K.plus n m
    | .error q, _ | _, .error q => .error q

/-- How many code units a String has. -/
def Knowledge.lengthOf (K : Knowledge M.toSorts) (v : Value M) : Told M.toSorts (Value M) := K.lengthOfAll (K.partsOf v)

theorem lengthOfOne_sound (hF : F.Knows K) {v n : Value M} {s : M.Str} (h : K.lengthOfOne v = .ok n) (hv : F.val v = .str s) : F.val n = .math (.int (M.strUnits s).length) := by
  rw [← M.laws.strLength_eq]
  unfold Knowledge.lengthOfOne at h
  split at h
  · cases h; cases hv; rfl
  · split at h
    · exact hF.valueOf h (by rw [List.map_cons, List.map_nil, hv]; rfl)
    · cases h

theorem lengthOfAll_sound (hF : F.Knows K) : ∀ {vs : List (Value M)} {n : Value M} {us : List Nat}, K.lengthOfAll vs = .ok n → Spells (vs.map F.val) us →
    F.val n = .math (.int us.length)
  | [], _, _, h, hs => by cases h; cases hs; rfl
  | v :: vs, n, us, h, hs => by
    rw [List.map_cons] at hs
    generalize hv : F.val v = w at hs
    cases hs with
    | cons s hs =>
      unfold Knowledge.lengthOfAll at h
      split at h
      · next hn hm => rw [plus_sound hF (lengthOfOne_sound hF hn hv) (lengthOfAll_sound hF hm hs) h, List.length_append, Int.natCast_add]
      · cases h
      · cases h

theorem spells_self {v : Value M} {s : M.Str} (hv : F.val v = .str s) : Spells [F.val v] (M.strUnits s) := by
  rw [hv, ← List.append_nil (M.strUnits s)]; exact .cons s .nil

theorem lengthOf_sound (hF : F.Knows K) {v n : Value M} {s : M.Str} (h : K.lengthOf v = .ok n) (hv : F.val v = .str s) : F.val n = .math (.int (M.strUnits s).length) :=
  lengthOfAll_sound hF h (partsOf_spells hF (spells_self hv))

/-! ## Whether it isn't too long -/

/-- Whether some Strings have no more code units together than a String of the implementation can have, when that is known. They are counted in the form in which their concatenation is a
term (`Knowledge.join`), so that the answer says how long the value of that term is. -/
def Knowledge.isShort (K : Knowledge M.toSorts) (vs : List (Value M)) : Told M.toSorts Bool :=
  match K.lengthOfAll (gathered (vs.flatMap K.partsOf)) with
  | .ok n => K.isLessThan n (M.limits.stringLength + 1)
  | .error q => .error q

theorem isShort_sound (hF : F.Knows K) {vs : List (Value M)} {us : List Nat} (hs : Spells (vs.map F.val) us) {b : Bool} (h : K.isShort vs = .ok b) :
    decide (us.length ≤ M.limits.stringLength) = b := by
  unfold Knowledge.isShort at h
  split at h
  · next n hn =>
    have len := lengthOfAll_sound hF hn (gathered_spells (flat_spells hF hs))
    rw [← isLessThan_sound hF (n := us.length) (by rw [len]; rfl) h]
    exact decide_eq_decide.2 (by omega)
  · cases h

/-- How many code units some Strings have together at most, when each of them has so many that they are `most` together: what was answered about all of them can say less. -/
def Knowledge.mostOf (K : Knowledge M.toSorts) (vs : List (Value M)) (most : Nat) : Nat :=
  match K.lengthOfAll vs with
  | .ok n => match K.span n with
    | some (_, some m) => min most m.toNat
    | _ => most
  | .error _ => most

theorem mostOf_sound (hF : F.Knows K) {vs : List (Value M)} {us : List Nat} (hs : Spells (vs.map F.val) us) {most : Nat} (h : us.length ≤ most) : us.length ≤ K.mostOf vs most := by
  unfold Knowledge.mostOf
  split
  · next n hn =>
    split
    · next l m hp =>
      have := span_sound hF (n := us.length) (by rw [lengthOfAll_sound hF hn hs]; rfl) hp
      rw [liesIn_iff] at this
      have := this.2 m rfl
      omega
    · exact h
  · exact h

/-! ## What is cut out -/

/-- Whether an integer is not greater than another one, when that is known. -/
def Knowledge.isUpTo (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts Bool := (K.isAhead w v).map not

theorem isUpTo_sound (hF : F.Knows K) {v w : Value M} {n m : Int} (hv : F.val v = .math (.int n)) (hw : F.val w = .math (.int m)) {b : Bool} (h : K.isUpTo v w = .ok b) :
    decide (n ≤ m) = b := by
  obtain ⟨c, hc, rfl⟩ := map_ok h
  rw [← isAhead_sound hF hw hv hc, ← decide_not]
  exact decide_eq_decide.2 Int.not_lt.symm

/-- Whether the answer is yes, and known. -/
def isSure {S : Sorts} : Told S Bool → Bool
  | .ok true => true
  | _ => false

theorem isSure_iff {S : Sorts} {x : Told S Bool} : isSure x = true ↔ x = .ok true := by
  cases x with
  | error => exact ⟨nofun, nofun⟩
  | ok b => cases b with
    | true => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | false => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

/-- What is in a String between two places. -/
def Knowledge.piece (K : Knowledge M.toSorts) (v a b : Value M) : Told M.toSorts (List (Value M)) :=
  match v, a, b with
  | .str s, .math (.int a), .math (.int b) => .ok [.str (M.strSub s a.toNat b.toNat)]
  | v, a, b => (K.valueOf .part [v, a, b]).map ([·])

/-- What a String with `n` code units has of those from `a` up to `b`. Where it is known that these places are outside of it, they are its beginning and its end. -/
def Knowledge.cutOne (K : Knowledge M.toSorts) (v n a b : Value M) : Told M.toSorts (List (Value M)) :=
  match isSure (K.isUpTo n a) || isSure (K.isUpTo b (.math (.int 0))) || isSure (K.isUpTo b a) with
  | true => .ok []
  | false => match isSure (K.isUpTo a (.math (.int 0))), isSure (K.isUpTo n b) with
    | true, true => .ok [v]
    | true, false => K.piece v (.math (.int 0)) b
    | false, true => K.piece v a n
    | false, false => K.piece v a b

/-- What some Strings, one after the other, have from the code unit `a` up to `b`. -/
def Knowledge.cut (K : Knowledge M.toSorts) : List (Value M) → (a b : Value M) → Told M.toSorts (List (Value M))
  | [], _, _ => .ok []
  | v :: vs, a, b => match isSure (K.isUpTo b (.math (.int 0))) with
    | true => .ok []
    | false => match K.lengthOfOne v with
      | .error q => .error q
      | .ok n => match K.cutOne v n a b, vs with
        | .error q, _ => .error q
        | .ok us, [] => .ok us
        | .ok us, vs => match K.difference a n, K.difference b n with
          | .ok a, .ok b => (K.cut vs a b).map (us ++ ·)
          | .error q, _ | _, .error q => .error q

/-- What a String has from the code unit `a` up to `b`, when it is known that there are so many. -/
def Knowledge.substring (K : Knowledge M.toSorts) (v a b : Value M) : Told M.toSorts (Value M) :=
  match K.lengthOf v, K.isUpTo (.math (.int 0)) a, K.isUpTo a b with
  | .error q, _, _ | _, .error q, _ | _, _, .error q => .error q
  | .ok n, .ok true, .ok true => match K.isUpTo b n with
    | .ok true => match K.cut (K.partsOf v) a b with
      | .ok vs => K.join vs
      | .error q => .error q
    | .ok false => .error none
    | .error q => .error q
  | _, _, _ => .error none

/-- The code unit at a place of a String, when it is known that there is one. -/
def Knowledge.unitAt (K : Knowledge M.toSorts) (v a : Value M) : Told M.toSorts (Value M) :=
  match K.lengthOf v, K.isUpTo (.math (.int 0)) a with
  | .error q, _ | _, .error q => .error q
  | .ok n, .ok true => match K.isAhead a n with
    | .ok true => K.valueOf .unit [v, a]
    | .ok false => .error none
    | .error q => .error q
  | _, _ => .error none

theorem unitAt_sound (hF : F.Knows K) {v a w : Value M} {i : Int} {s : M.Str} (hv : F.val v = .str s) (ha : F.val a = .math (.int i)) (h : K.unitAt v a = .ok w) :
    0 ≤ i ∧ ∃ u, (M.strUnits s)[i.toNat]? = some u ∧ F.val w = .math (.int (u : Int)) := by
  unfold Knowledge.unitAt at h
  split at h
  case h_1 => cases h
  case h_2 => cases h
  case h_4 => cases h
  next n hn h₀ =>
  split at h
  case h_2 => cases h
  case h_3 => cases h
  next hb =>
  have len := lengthOf_sound hF hn hv
  have lower := of_decide_eq_true (isUpTo_sound hF (n := 0) rfl ha h₀)
  have less := of_decide_eq_true (isAhead_sound hF ha len hb)
  have lt : i.toNat < (M.strUnits s).length := by omega
  refine ⟨lower, _, List.getElem?_eq_getElem lt, hF.valueOf h ?_⟩
  rw [List.map_cons, List.map_cons, List.map_nil, hv, ha]
  show some (Val.math (.int (((M.strUnits s)[i.toNat]?.getD 0 : Nat) : Int))) = _
  rw [List.getElem?_eq_getElem lt]; rfl

theorem drop_nothing {us : List Nat} {a b : Nat} (h : us.length ≤ a ∨ b ≤ a) : (us.take b).drop a = [] := by
  rw [List.drop_eq_nil_iff, List.length_take]; omega

theorem piece_sound (hF : F.Knows K) {v a b : Value M} {i j : Int} {ws : List (Value M)} {s : M.Str} (hv : F.val v = .str s) (ha : F.val a = .math (.int i))
    (hb : F.val b = .math (.int j)) (h : K.piece v a b = .ok ws) : Spells (ws.map F.val) (((M.strUnits s).take j.toNat).drop i.toNat) := by
  rw [← M.laws.strUnits_sub]
  unfold Knowledge.piece at h
  split at h
  · cases h; cases hv; cases ha; cases hb; exact spells_self (F := F) (v := .str _) rfl
  · obtain ⟨w, hw, rfl⟩ := map_ok h
    exact spells_self (hF.valueOf hw (w := .str (M.strSub s i.toNat j.toNat)) (by rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, hv, ha, hb]; rfl))

theorem cutOne_sound (hF : F.Knows K) {v n a b : Value M} {i j : Int} {ws : List (Value M)} {s : M.Str} (hv : F.val v = .str s) (hn : F.val n = .math (.int (M.strUnits s).length))
    (ha : F.val a = .math (.int i)) (hb : F.val b = .math (.int j)) (h : K.cutOne v n a b = .ok ws) : Spells (ws.map F.val) (((M.strUnits s).take j.toNat).drop i.toNat) := by
  have sure {v w : Value M} {n m : Int} (hv : F.val v = .math (.int n)) (hw : F.val w = .math (.int m)) (h : isSure (K.isUpTo v w) = true) : n ≤ m :=
    of_decide_eq_true (isUpTo_sound hF hv hw (isSure_iff.1 h))
  have zero : F.val (.math (.int 0) : Value M) = .math (.int 0) := rfl
  unfold Knowledge.cutOne at h
  split at h
  · next hs =>
    cases h
    rw [Bool.or_eq_true, Bool.or_eq_true] at hs
    rw [drop_nothing]
    · exact .nil
    · rcases hs with (hs | hs) | hs
      · have := sure hn ha hs; omega
      · have := sure hb zero hs; omega
      · have := sure hb ha hs; omega
  -- the whole String up to its end
  have toEnd (h : isSure (K.isUpTo n b) = true) : (M.strUnits s).take j.toNat = (M.strUnits s).take ((M.strUnits s).length : Int).toNat := by
    have := sure hn hb h
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  have fromStart (h : isSure (K.isUpTo a (.math (.int 0))) = true) : i.toNat = (0 : Int).toNat := by have := sure ha zero h; omega
  split at h
  · next hs he =>
    cases h
    rw [fromStart hs, toEnd he, List.take_of_length_le (by omega)]
    exact spells_self hv
  · next hs _ => rw [fromStart hs]; exact piece_sound hF hv zero hb h
  · next _ he => rw [toEnd he]; exact piece_sound hF hv ha hn h
  · exact piece_sound hF hv ha hb h

theorem cut_sound (hF : F.Knows K) : ∀ {vs ws : List (Value M)} {a b : Value M} {i j : Int} {us : List Nat}, F.val a = .math (.int i) → F.val b = .math (.int j) →
    K.cut vs a b = .ok ws → Spells (vs.map F.val) us → Spells (ws.map F.val) ((us.take j.toNat).drop i.toNat)
  | [], _, _, _, _, _, _, _, _, h, hs => by cases h; cases hs; rw [List.take_nil, List.drop_nil]; exact .nil
  | v :: vs, ws, a, b, i, j, us, ha, hb, h, hs => by
    rw [List.map_cons] at hs
    generalize hv : F.val v = w at hs
    cases hs with
    | @cons s _ us hs =>
      unfold Knowledge.cut at h
      split at h
      · next hz =>
        cases h
        have := of_decide_eq_true (isUpTo_sound hF hb (w := .math (.int 0)) rfl (isSure_iff.1 hz))
        rw [show j.toNat = 0 by omega, List.take_zero, List.drop_nil]; exact .nil
      split at h
      · cases h
      next n hn =>
      have len := lengthOfOne_sound hF hn hv
      -- what is in the first String, and what is in the others
      have both : ((M.strUnits s ++ us).take j.toNat).drop i.toNat = ((M.strUnits s).take j.toNat).drop i.toNat ++
          (us.take (j - (M.strUnits s).length).toNat).drop (i - (M.strUnits s).length).toNat := by
        rw [List.take_append, List.drop_append, List.length_take, show j.toNat - (M.strUnits s).length = (j - (M.strUnits s).length).toNat by omega]
        by_cases hj : (M.strUnits s).length ≤ j.toNat
        · rw [Nat.min_eq_right hj, show i.toNat - (M.strUnits s).length = (i - (M.strUnits s).length).toNat by omega]
        · rw [show (j - (M.strUnits s).length).toNat = 0 by omega, List.take_zero, List.drop_nil, List.drop_nil]
      rw [both]
      split at h
      · cases h
      · next us' _ h₁ =>
        cases h
        cases hs
        rw [List.take_nil, List.drop_nil, List.append_nil]
        exact cutOne_sound hF hv len ha hb h₁
      · next us' _ h₁ _ =>
        split at h
        · next a' b' h₂ h₃ =>
          obtain ⟨ws', h₄, rfl⟩ := map_ok h
          rw [List.map_append]
          exact (cutOne_sound hF hv len ha hb h₁).append (cut_sound hF (difference_sound hF ha len h₂) (difference_sound hF hb len h₃) h₄ hs)
        · cases h
        · cases h

theorem substring_sound (hF : F.Knows K) {v a b w : Value M} {i j : Int} {s : M.Str} (ha : F.val a = .math (.int i)) (hb : F.val b = .math (.int j)) (h : K.substring v a b = .ok w)
    (hv : F.val v = .str s) : 0 ≤ i ∧ i ≤ j ∧ j ≤ M.strLength s ∧ F.val w = .str (M.strSub s i.toNat j.toNat) := by
  unfold Knowledge.substring at h
  split at h
  · cases h
  · cases h
  · cases h
  · next n hn h₁ h₂ =>
    have len := lengthOf_sound hF hn hv
    split at h
    · next h₃ =>
      split at h
      · next vs hc =>
        have h₁ := of_decide_eq_true (isUpTo_sound hF (v := .math (.int 0)) rfl ha h₁)
        have h₂ := of_decide_eq_true (isUpTo_sound hF ha hb h₂)
        have h₃ := of_decide_eq_true (isUpTo_sound hF hb len h₃)
        obtain ⟨t, ht, hu⟩ := join_spells hF h (cut_sound hF ha hb hc (partsOf_spells hF (spells_self hv)))
        refine ⟨h₁, h₂, by rw [M.laws.strLength_eq]; exact h₃, ht.trans (congrArg Val.str (M.laws.strUnits_inj _ _ ?_))⟩
        rw [hu, M.laws.strUnits_sub]
      · cases h
    · cases h
    · cases h
  · cases h

end Facts
