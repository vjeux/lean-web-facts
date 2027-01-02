import Facts.Given

/-!
# More free unknowns

At the beginning of a round of a loop some values are unknown of which only the shape is known: the number of the round, and the text until now. What was known before goes on to be known beside
them (`Knowledge.opening`), when their numbers are new. `Filling.Knows.opening` says that this is right for every values that have these shapes (spec 028 DEC-5).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model}

/-- What is known with some free unknowns more. -/
def Knowledge.opening (K : Knowledge M.toSorts) (us : List (Nat × Shape)) : Knowledge M.toSorts := { K with
  shape := fun r => match us.find? fun u => Nat.beq u.1 r && !u.2.isMarked with
    | some u => some u.2
    | none => K.shape r
  marks := fun r => match us.find? fun u => Nat.beq u.1 r && u.2.isMarked with
    | some u => u.2.ofMark (K.marks r)
    | none => K.marks r }

/-- The same filling, with these values for them. -/
def Filling.opening (F : Filling M.toSorts) (us : List (Nat × Shape)) (vs : List (Value M)) : Filling M.toSorts where
  addr := F.addr
  shared := F.shared
  addr_inj := F.addr_inj
  stays := F.stays
  unknown r := ((Given.valueAt false r us vs).bind Val.language?).or (F.unknown r)
  marks r := ((Given.valueAt true r us vs).bind thing?).or (F.marks r)
  unsaid := F.unsaid
  secret := F.secret

/-- Nothing is known of these numbers yet, neither of a Symbol nor of a mark. -/
def Knowledge.areNew (K : Knowledge M.toSorts) (us : List (Nat × Shape)) : Bool := us.all fun u => (K.shape u.1).isNone && decide (K.marks u.1 = .anything)

/-- Each of them has a value of its shape. -/
def HaveValues (us : List (Nat × Shape)) (vs : List (Value M)) : Prop := ∀ u ∈ us, ∃ w, Given.valueAt u.2.isMarked u.1 us vs = some w ∧ u.2.Has w

variable {F : Filling M.toSorts} {K : Knowledge M.toSorts} {us : List (Nat × Shape)} {vs : List (Value M)}

theorem areNew_spec (h : K.areNew us = true) {u : Nat × Shape} (hu : u ∈ us) : K.shape u.1 = none ∧ K.marks u.1 = .anything := by
  have := List.all_eq_true.1 h u hu
  rw [Bool.and_eq_true] at this
  exact ⟨Option.isNone_iff_eq_none.1 this.1, of_decide_eq_true this.2⟩

/-- A number that none of them has is what it was. -/
theorem opening_old (h : K.areNew us = true) : (∀ r, (K.shape r).isSome = true → F.unknown r = (F.opening us vs).unknown r) ∧
    ∀ r, (K.marks r).isKnown = true → F.marks r = (F.opening us vs).marks r := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · show _ = ((Given.valueAt false r us vs).bind Val.language?).or (F.unknown r)
    rw [Given.valueAt_none fun u hu e => by subst e; rw [(areNew_spec h hu).1] at hr; cases hr]; rfl
  · show _ = ((Given.valueAt true r us vs).bind thing?).or (F.marks r)
    rw [Given.valueAt_none fun u hu e => by subst e; rw [(areNew_spec h hu).2] at hr; cases hr]; rfl

theorem opening_shape (h : K.areNew us = true) {v : Value M} (hv : (K.shapeOf v).isSome = true) : (K.opening us).shapeOf v = K.shapeOf v := by
  cases v with
  | sym r =>
    have hv : (K.shape r).isSome = true := hv
    show (match us.find? fun u => Nat.beq u.1 r && !u.2.isMarked with | some u => some u.2 | none => K.shape r) = K.shape r
    split
    · next u hu =>
      have e := List.find?_some hu
      simp only [Bool.and_eq_true, Nat.beq_eq] at e
      rw [← e.1, (areNew_spec h (List.mem_of_find?_eq_some hu)).1] at hv; cases hv
    · rfl
  | real x =>
    have hv : (K.ofReal x).known.isSome = true := hv
    show ((K.opening us).ofReal x).known = (K.ofReal x).known
    unfold Knowledge.ofReal at hv ⊢
    cases hx : marked x with
    | none => rfl
    | some r =>
      rw [hx] at hv
      have hv : (K.marks r).known.isSome = true := hv
      show (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && u.2.isMarked with | some u => u.2.ofMark (K.marks r) | none => K.marks r).known = (K.marks r).known
      split
      · next u hu =>
        have e := List.find?_some hu
        simp only [Bool.and_eq_true, Nat.beq_eq] at e
        rw [← e.1, (areNew_spec h (List.mem_of_find?_eq_some hu)).2] at hv; cases hv
      · rfl
  | math m => cases m <;> rfl
  | _ => rfl

theorem opening_shapes (h : K.areNew us = true) : ∀ {ws : List (Value M)}, (K.shapesOf ws).isSome = true → (K.opening us).shapesOf ws = K.shapesOf ws
  | [], _ => rfl
  | w :: ws, hw => by
    unfold Knowledge.shapesOf at hw ⊢
    split at hw
    · next s ss hs hss => rw [opening_shape h (by rw [hs]; rfl), opening_shapes h (by rw [hss]; rfl), hs, hss]
    · cases hw

theorem opening_settled (h : K.areNew us = true) {v : Value M} (hv : K.settled v = true) : (K.opening us).settled v = true := by
  rcases settled_iff.1 hv with ⟨b, rfl⟩ | hv
  · rfl
  · exact settled_iff.2 (.inr (by rw [opening_shape h hv]; exact hv))

/-- spec 028 DEC-5: with values of their shapes, all that was known is still so, and the shapes are known, too. -/
theorem Filling.Knows.opening (hF : F.Knows K) (hK : K.Closed) (h : K.areNew us = true) (has : HaveValues us vs) :
    (F.opening us vs).Knows (K.opening us) ∧ (K.opening us).Closed := by
  have old := opening_old (F := F) (vs := vs) h
  refine ⟨⟨fun r hr => ?_, fun r s hr => ?_, fun op ws v w hm hw => ?_, fun r => ?_, hF.unsaid, hF.shared, hF.stays, hF.secret, nofun⟩, fun op ws v hm => ?_⟩
  · have hr : (match us.find? fun u => Nat.beq u.1 r && !u.2.isMarked with | some u => some u.2 | none => K.shape r) = none := hr
    split at hr
    · cases hr
    · next hn =>
      show ((Given.valueAt false r us vs).bind Val.language?).or (F.unknown r) = none
      rw [Given.valueAt_none fun u hu e => by
        have := List.find?_eq_none.1 hn u hu
        simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', not_and, Bool.not_eq_false] at this
        exact this e, hF.known r hr]; rfl
  · have hr : (match us.find? fun u => Nat.beq u.1 r && !u.2.isMarked with | some u => some u.2 | none => K.shape r) = some s := hr
    split at hr
    · next u hu =>
      cases hr
      have e := List.find?_some hu
      simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at e
      obtain ⟨w, hw, hs⟩ := has u (List.mem_of_find?_eq_some hu)
      rw [e.1, e.2] at hw
      refine ⟨⟨w, hs.isLanguageValue e.2⟩, ?_, hs⟩
      show ((Given.valueAt false r us vs).bind Val.language?).or (F.unknown r) = _
      rw [hw, show (some w).bind Val.language? = some ⟨w, hs.isLanguageValue e.2⟩ from Val.language?_eq_some.2 rfl]; rfl
    · obtain ⟨w, hw, hs⟩ := hF.has r s hr
      exact ⟨w, by rw [← old.1 r (by rw [hr]; rfl)]; exact hw, hs⟩
  · have hc := hK op ws v hm
    rw [← shapesOf_map old.1 hF.unknown_ne old.2 hc.1] at hw
    rw [← shapeOf_val old.1 hF.unknown_ne old.2 hc.2]
    exact hF.made op ws v w hm hw
  · show (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && u.2.isMarked with | some u => u.2.ofMark (K.marks r) | none => K.marks r).Says (((Given.valueAt true r us vs).bind thing?).or (F.marks r))
    split
    · next u hu =>
      have e := List.find?_some hu
      simp only [Bool.and_eq_true, Nat.beq_eq] at e
      obtain ⟨w, hw, hs⟩ := has u (List.mem_of_find?_eq_some hu)
      have mark := (areNew_spec h (List.mem_of_find?_eq_some hu)).2
      rw [e.1, e.2] at hw
      rw [e.1] at mark
      have isMarked := e.2
      generalize u.2 = s at hs isMarked ⊢
      rw [hw]
      cases hs with
      | integer n hn => exact ⟨n, rfl, hn⟩
      | hidden v hv => show (K.marks r).Says _; rw [mark]; trivial
      | _ => cases isMarked
    · next hn =>
      rw [Given.valueAt_none fun u hu e => by
        have := List.find?_eq_none.1 hn u hu
        simp only [Bool.and_eq_true, Nat.beq_eq, not_and, Bool.not_eq_true] at this
        exact this e]
      exact hF.marks r
  · have hc := hK op ws v hm
    exact ⟨by rw [opening_shapes h hc.1]; exact hc.1, opening_settled h hc.2⟩

/-- Something is known of a value, and with the unknowns filled in it is one of the language. Then it is one already. -/
theorem settled_language (hF : F.Knows K) {v : Value M} (h : K.settled v = true) (hl : (F.val v).isLanguageValue = true) : v.isLanguageValue = true := by
  cases v with
  | real x =>
    rcases settled_iff.1 h with ⟨_, e⟩ | h
    · cases e
    have h : (K.ofReal x).known.isSome = true := h
    have said := hF.ofReal x
    cases ho : K.ofReal x with
    | integer a b =>
      rw [ho] at said
      obtain ⟨n, hn, _⟩ := said
      rw [F.val_real_unknown hn] at hl; cases hl
    | _ => rw [ho] at h; cases h
  | math m => cases m <;> cases hl
  | sym | bool | num | str => rfl
  | _ => cases h

/-- Something is known of a value, so a field can hold it. -/
theorem settled_thing {v : Value M} (h : K.settled v = true) : isThing v = true := by cases v <;> first | rfl | cases h

theorem thing_of {S : Sorts} (w : Thing S) : thing? w.val = some w := by unfold thing?; rw [dite_eq_left w.isThing]

/-! ## Values that fit -/

/-- Each unknown gets a value that it can stand for, when `F` says what is unknown in these values. -/
def Fits (F : Filling M.toSorts) (us : List (Nat × Shape)) (ys : List (Value M)) : Prop :=
  ∀ u ∈ us, ∃ v, Given.valueAt u.2.isMarked u.1 us ys = some v ∧ u.2.Has (F.val v) ∧ isThing v = true ∧ (u.2.isMarked = false → v.isLanguageValue = true)

theorem Fits.have {ys : List (Value M)} (h : Fits F us ys) : HaveValues us (ys.map F.val) := fun u hu =>
  let ⟨v, hv, has, _⟩ := h u hu
  ⟨F.val v, by rw [Given.valueAt_map, hv]; rfl, has⟩

/-- Whether a value can stand for an unknown of this shape, by what is known. Where nothing is said of the unknown, each value of the language can, or each one that is there, and nothing has to
be known of it. -/
def Knowledge.takes (K : Knowledge M.toSorts) (v : Value M) (s : Shape) : Bool :=
  K.hasShape v s || (decide (s = .any) && v.isLanguageValue) || (decide (s = .hidden) && isThing v)

theorem takes_sound (hF : F.Knows K) {v : Value M} {s : Shape} (h : K.takes v s = true) : s.Has (F.val v) ∧ isThing v = true ∧ (s.isMarked = false → v.isLanguageValue = true) := by
  rw [Knowledge.takes, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · obtain ⟨has, known⟩ := hasShape_sound hF h
    exact ⟨has, settled_thing known, fun hm => settled_language hF known (has.isLanguageValue hm)⟩
  · obtain ⟨e, hl⟩ := Bool.and_eq_true_iff.1 h
    obtain rfl := of_decide_eq_true e
    exact ⟨.any _ (F.isLanguageValue_val v hl), isThing_of hl, fun _ => hl⟩
  · obtain ⟨e, ht⟩ := Bool.and_eq_true_iff.1 h
    obtain rfl := of_decide_eq_true e
    exact ⟨.hidden _ ((F.isThing_eq v).trans ht), ht, nofun⟩

/-! ## Unknowns one after the other -/

/-- Shapes with numbers, one after the other. -/
def numbered (k : Nat) : List Shape → List (Nat × Shape)
  | [] => []
  | s :: ss => (k, s) :: numbered (k + 1) ss

/-- What stands for an unknown with this number and this shape. -/
def standsAt {S : Sorts} (u : Nat × Shape) : Val S := match u.2.isMarked with
  | true => mark u.1
  | false => .sym u.1

theorem numbered_mem : ∀ {ss : List Shape} {k : Nat} {u : Nat × Shape}, u ∈ numbered k ss → k ≤ u.1 ∧ u.1 < k + ss.length
  | [], _, _, h => by cases h
  | s :: ss, k, u, h => by
    rw [List.length_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨Nat.le_refl _, by show k < _; omega⟩
    · have := numbered_mem h; omega

theorem numbered_get : ∀ {ss : List Shape} {k i : Nat}, (numbered k ss)[i]? = (ss[i]?).map fun s => (k + i, s)
  | [], _, _ => rfl
  | s :: ss, k, 0 => rfl
  | s :: ss, k, i + 1 => by
    show (numbered (k + 1) ss)[i]? = _
    rw [numbered_get, show k + 1 + i = k + (i + 1) by omega]; rfl

theorem numbered_length : ∀ (ss : List Shape) (k : Nat), (numbered k ss).length = ss.length
  | [], _ => rfl
  | _ :: ss, k => congrArg (· + 1) (numbered_length ss (k + 1))

/-- The value in the place of one of them. -/
theorem valueAt_numbered {S : Sorts} : ∀ {ss : List Shape} {vs : List (Val S)} {k i : Nat} {s : Shape} {v : Val S}, ss[i]? = some s → vs[i]? = some v →
    Given.valueAt s.isMarked (k + i) (numbered k ss) vs = some v
  | [], _, _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, _, _, h => by cases h
  | s :: ss, v :: vs, k, 0, _, _, h, h' => by
    cases h; cases h'
    unfold numbered Given.valueAt
    rw [Nat.add_zero, Nat.beq_refl, beq_self_eq_true]; rfl
  | s :: ss, v :: vs, k, i + 1, s', w, h, h' => by
    unfold numbered Given.valueAt
    rw [show Nat.beq k (k + (i + 1)) = false by rw [Bool.eq_false_iff]; exact fun e => by have := Nat.eq_of_beq_eq_true e; omega]
    have ih := valueAt_numbered (S := S) (ss := ss) (vs := vs) (k := k + 1) (i := i) h h'
    rw [show k + 1 + i = k + (i + 1) by omega] at ih
    exact ih

/-- What is known in a round and is none of its unknowns was known before. -/
theorem opening_unsettled {v : Value M} (h : (K.opening us).settled v = true) (no : ∀ u ∈ us, standsAt u ≠ v) : K.settled v = true := by
  cases v with
  | sym r =>
    have h : (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && !u.2.isMarked with | some u => some u.2 | none => K.shape r).isSome = true := h
    show (K.shape r).isSome = true
    split at h
    · next u hu =>
      have e := List.find?_some hu
      simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at e
      exact absurd (by unfold standsAt; rw [e.2, e.1]) (no u (List.mem_of_find?_eq_some hu))
    · exact h
  | real x =>
    have h : ((K.opening us).ofReal x).known.isSome = true := h
    show (K.ofReal x).known.isSome = true
    unfold Knowledge.ofReal at h ⊢
    cases hx : marked x with
    | none => rw [hx] at h; exact h
    | some r =>
      rw [hx] at h
      have h : (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && u.2.isMarked with | some u => u.2.ofMark (K.marks r) | none => K.marks r).known.isSome = true := h
      split at h
      · next u hu =>
        have e := List.find?_some hu
        simp only [Bool.and_eq_true, Nat.beq_eq] at e
        exact absurd (by unfold standsAt; rw [e.2, e.1, marked_some hx]; rfl) (no u (List.mem_of_find?_eq_some hu))
      · exact h
  | math m => cases m <;> exact h
  | _ => exact h

/-- What was known of a mark is known in a round, too. -/
theorem opening_marks (h : K.areNew us = true) {r : Nat} (hr : (K.marks r).isKnown = true) : ((K.opening us).marks r).isKnown = true :=
  opening_settled h (v := mark r) hr

end Facts
