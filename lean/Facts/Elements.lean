import EcmaEngine.ArgumentsCorrect

/-!
# An Array and its elements

What an Array of the standard has: a property for each of its elements, whose name is the index, and a *"length"* (§10.4.2). `Has σ o vs` says that its elements are `vs`, all there are, in any
store. An Array of unknown length is one whose elements are an unknown (spec 028 DEC-1). What `push` makes of it has one element more (`Has.push`).
-/

namespace Facts.Elements

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect

variable {M : Model} {σ σ' : M.Store} {o : Ref}

/-! ## The names of the indices -/

theorem decimal_ge : ∀ (us : List Nat) (n m : Nat), Prim.decimal n us = some m → n * 10 ^ us.length ≤ m ∧ m < (n + 1) * 10 ^ us.length
  | [], n, m, h => by cases h; simp
  | u :: us, n, m, h => by
    unfold Prim.decimal at h
    split at h
    · next hu =>
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hu
      obtain ⟨l, r⟩ := decimal_ge us _ m h
      have p : 0 < 10 ^ us.length := Nat.pos_of_ne_zero (by simp)
      rw [List.length_cons, Nat.pow_succ]
      refine ⟨Nat.le_trans ?_ l, Nat.lt_of_lt_of_le r ?_⟩
      · rw [show n * (10 ^ us.length * 10) = (10 * n) * 10 ^ us.length by rw [Nat.mul_comm (10 ^ us.length) 10, ← Nat.mul_assoc, Nat.mul_comm n 10]]
        exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      · rw [show (n + 1) * (10 ^ us.length * 10) = (10 * (n + 1)) * 10 ^ us.length by rw [Nat.mul_comm (10 ^ us.length) 10, ← Nat.mul_assoc, Nat.mul_comm (n + 1) 10]]
        exact Nat.mul_le_mul_right _ (by omega)
    · cases h

/-- As many digits that spell the same number are the same digits. -/
theorem decimal_inj : ∀ (us vs : List Nat) (n m : Nat), us.length = vs.length → Prim.decimal n us = some m → ∀ n', Prim.decimal n' vs = some m → n = n' → us = vs
  | [], [], _, _, _, _, _, _, _ => rfl
  | u :: us, v :: vs, n, m, hl, h, n', h', e => by
    subst e
    unfold Prim.decimal at h h'
    split at h
    case h_2 => cases h
    next hu =>
    split at h'
    case h_2 => cases h'
    next hv =>
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hu hv
    have same : us.length = vs.length := Nat.succ.inj hl
    obtain ⟨l, r⟩ := decimal_ge us _ m h
    obtain ⟨l', r'⟩ := decimal_ge vs _ m h'
    rw [← same] at l' r'
    have p : 0 < 10 ^ us.length := Nat.pos_of_ne_zero (by simp)
    have a := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt l r')
    have b := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt l' r)
    obtain rfl : u = v := by omega
    rw [decimal_inj us vs _ m same h _ h' rfl]
  | [], _ :: _, _, _, hl, _, _, _, _ | _ :: _, [], _, _, hl, _, _, _, _ => by cases hl

/-- Two names of the same index are the same String: an index has no zero in front. -/
theorem index_inj {s t : M.Str} {i : Nat} (hs : Prim.arrayIndex? s = some i) (ht : Prim.arrayIndex? t = some i) : s = t := by
  have form {s : M.Str} (h : Prim.arrayIndex? s = some i) : (M.strUnits s = [0x30] ∧ i = 0) ∨ ∃ u us, M.strUnits s = u :: us ∧ u ≠ 0x30 ∧ 0x30 ≤ u ∧ Prim.decimal 0 (u :: us) = some i := by
    unfold Prim.arrayIndex? Prim.indexBelow? at h
    split at h
    · cases h
    split at h
    · cases h
    next u us hu =>
    split at h
    · next e => cases h; exact .inl ⟨by rw [hu, Nat.eq_of_beq_eq_true e], rfl⟩
    · cases h
    · next e =>
      refine .inr ⟨u, _, hu, (fun h' => by rw [h'] at e; cases e), ?_, ?_⟩
      · split at h
        · next n hn => unfold Prim.decimal at hn; split at hn <;> first | cases hn | (next hb => rw [Bool.and_eq_true, Nat.ble_eq] at hb; exact hb.1)
        · cases h
      · split at h
        · next n hn => split at h <;> first | (cases h; exact hn) | cases h
        · cases h
  -- with a digit that isn't 0 in front, a number has as many digits as its size says
  have size {u : Nat} {us : List Nat} (ne : u ≠ 0x30) (ge : 0x30 ≤ u) (h : Prim.decimal 0 (u :: us) = some i) : 10 ^ us.length ≤ i ∧ i < 10 ^ (us.length + 1) := by
    unfold Prim.decimal at h
    split at h
    case h_2 => cases h
    next hb =>
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb
    obtain ⟨l, r⟩ := decimal_ge us _ i h
    refine ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) l, Nat.lt_of_lt_of_le r ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm (10 ^ us.length) 10]
    exact Nat.mul_le_mul_right _ (by omega)
  refine M.laws.strUnits_inj s t ?_
  rcases form hs with ⟨es, rfl⟩ | ⟨u, us, es, nu, gu, du⟩ <;> rcases form ht with ⟨et, e⟩ | ⟨v, vs, et, nv, gv, dv⟩
  · rw [es, et]
  · have := (size nv gv dv).1
    have : 0 < 10 ^ vs.length := Nat.pos_of_ne_zero (by simp)
    omega
  · subst e
    have := (size nu gu du).1
    have : 0 < 10 ^ us.length := Nat.pos_of_ne_zero (by simp)
    omega
  · rw [es, et]
    obtain ⟨l, r⟩ := size nu gu du
    obtain ⟨l', r'⟩ := size nv gv dv
    have a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).1 (Nat.lt_of_le_of_lt l r')
    have b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).1 (Nat.lt_of_le_of_lt l' r)
    exact decimal_inj _ _ 0 i (by rw [List.length_cons, List.length_cons]; omega) du 0 dv rfl

/-- *"length"* is no index. -/
theorem length_apart {s : M.Str} {i : Nat} (hs : Prim.arrayIndex? s = some i) : M.keyIs (.str s) (lengthKey (M := M)) = false :=
  Arguments.not_an_index ⟨s, rfl, hs⟩ (Arguments.no_array_index (u := u%"length") (a := 108) (us := [101, 110, 103, 116, 104]) (by decide) (by decide))

/-- The Array at `o` has the elements `vs`, each in a property that nobody has made special, and no other property whose name is an index. -/
structure Has (σ : M.Store) (o : Ref) (vs : List (LanguageValue M.toSorts)) : Prop where
  /-- It defines properties as an Array does. -/
  array : M.field σ o n%"DefineOwnProperty" = .alg n%"Array exotic object.[[DefineOwnProperty]]"
  length : ∃ x : M.Number, M.numView x = .real vs.length ∧ ∃ h, M.prop σ o (lengthKey (M := M)) = some (.data ⟨.num x, h⟩ true false false)
  element : ∀ (s : M.Str) (i : Nat), Prim.arrayIndex? s = some i → M.prop σ o (.str s) = vs[i]?.map fun v => .data v true true true

/-- Two lists that an Array has are equally long. -/
theorem Has.length_eq {vs ws : List (LanguageValue M.toSorts)} (h : Has σ o vs) (h' : Has σ o ws) : vs.length = ws.length := by
  obtain ⟨x, hx, hl, e⟩ := h.length
  obtain ⟨y, hy, hl', e'⟩ := h'.length
  rw [e] at e'
  have e' : x = y := by simpa using e'
  subst e'
  rw [hx] at hy
  have := NumberView.real.inj hy
  exact_mod_cast this

/-- What happens to other objects, and to other properties than the elements and the length, makes no difference. -/
theorem Has.same {vs : List (LanguageValue M.toSorts)} (h : Has σ o vs) (array : M.field σ' o n%"DefineOwnProperty" = M.field σ o n%"DefineOwnProperty")
    (length : M.prop σ' o (lengthKey (M := M)) = M.prop σ o (lengthKey (M := M))) (element : ∀ (s : M.Str) (i : Nat), Prim.arrayIndex? s = some i → M.prop σ' o (.str s) = M.prop σ o (.str s)) :
    Has σ' o vs where
  array := array.trans h.array
  length := by obtain ⟨x, hx, hl, e⟩ := h.length; exact ⟨x, hx, hl, length.trans e⟩
  element s i hs := (element s i hs).trans (h.element s i hs)

/-- The Array after one more element was put behind the others, and its length with it: in the store that [[DefineOwnProperty]] leaves (§10.4.2.1). -/
theorem Has.push {vs : List (LanguageValue M.toSorts)} (h : Has σ o vs) (there : M.kind σ o ≠ none) {s : M.Str} (hs : Prim.arrayIndex? s = some vs.length) (v : LanguageValue M.toSorts)
    {x : M.Number} (hx : M.numView x = .real (vs.length + 1 : Nat)) (hl : (Val.num x : Value M).isLanguageValue = true) :
    Has (M.setProp (M.setProp σ o (.str s) (.data v true true true)) o (lengthKey (M := M)) (.data ⟨.num x, hl⟩ true false false)) o (vs ++ [v]) where
  array := by
    rw [Properties.field_setProp (by rw [Properties.kind_setProp there]; exact there), Properties.field_setProp there]
    exact h.array
  length := by
    refine ⟨x, by rw [hx, List.length_append]; rfl, hl, ?_⟩
    rw [Properties.prop_setProp (by rw [Properties.kind_setProp there]; exact there), keyIs_self]
    rfl
  element t i ht := by
    rw [Properties.prop_setProp (by rw [Properties.kind_setProp there]; exact there), length_apart ht, ite_eq_right (by decide), Properties.prop_setProp there]
    by_cases e : i = vs.length
    · subst e
      rw [index_inj ht hs, keyIs_self, ite_eq_left rfl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · rw [Arguments.IsIndex.apart ⟨t, rfl, ht⟩ ⟨s, rfl, hs⟩ e, ite_eq_right (by decide), h.element t i ht]
      congr 1
      by_cases lt : i < vs.length
      · rw [List.getElem?_append_left lt]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_append]; show vs.length + 1 ≤ i; omega)]

end Facts.Elements
