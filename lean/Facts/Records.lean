import Facts.Arithmetic

/-!
# Lists, Records, objects and sums, with unknowns

Primitives that a click goes through and that `prim` doesn't prove by itself (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

theorem allElems_eq (h : Fills M F R) (hR : R σ τ) : ∀ {vs : List (Value M)}, Known F vs →
    Prim.allElems τ (vs.map F.val) = (Prim.allElems σ vs).map (List.map F.val)
  | [], _ => rfl
  | v :: vs, hk => by
    have ih := allElems_eq h hR hk.tail
    cases v with
    | list r =>
      simp only [List.map_cons, Filling.val, Prim.allElems, ih, h.elems r hR]
      cases Prim.allElems σ vs with
      | none => rfl
      | some ws => simp only [Option.map_some, List.map_append]
    | sym r => rw [List.map_cons, F.val_known hk.head]; rfl
    | real x => rw [List.map_cons, F.val_known_real hk.head]; rfl
    | _ => rfl

theorem extended_alike (h : Fills M F R) (hR : R σ τ) (r : Ref) (vs : List (Value M)) :
    Alike F R F.val (Prim.extended r vs σ) (Prim.extended (F.addr r) (vs.map F.val) τ) := by
  have hr : (M.alloc τ n%"List" []).1 = F.addr (M.alloc σ n%"List" []).1 := h.alloc_ref n%"List" [] hR
  have hs := h.alloc n%"List" [] hR
  show Alike F R F.val (.ok (.list (M.alloc σ n%"List" []).1) (M.extend (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 r vs))
    (.ok (.list (M.alloc τ n%"List" []).1) (M.extend (M.alloc τ n%"List" []).2 (M.alloc τ n%"List" []).1 (F.addr r) (vs.map F.val)))
  rw [hr]
  exact .ok (h.extend _ r vs hs (h.alloc_alone n%"List" [] hR))

/-- The slots of a new object are named by the specification: none of the names is an unknown. -/
theorem slots_or : ∀ vs : List (Value M), Prim.slots (vs.map F.val) = (Prim.slots vs).map F.fields ∨ F.both = false ∧ Prim.slots vs = none
  | [] => .inl rfl
  | v :: vs => by
    cases v with
    | enum f =>
      simp only [List.map_cons, Filling.val, Prim.slots]
      rcases slots_or vs with ih | ⟨nb, ih⟩ <;> rw [ih]
      · exact .inl (by cases Prim.slots vs <;> rfl)
      · exact .inr ⟨nb, rfl⟩
    | sym r => cases hb : F.both with
      | true => rw [List.map_cons, F.both_sym hb]; exact .inl rfl
      | false => exact .inr ⟨rfl, rfl⟩
    | real x => cases hb : F.both with
      | true => rw [List.map_cons, F.both_real hb]; exact .inl rfl
      | false => exact .inr ⟨rfl, rfl⟩
    | _ => exact .inl rfl

namespace Prims

theorem listConcat : Follows (M := M) Prim.listConcat := by
  intro F R h E σ τ hR args hk
  rcases args with _ | ⟨v, vs⟩
  · exact newList_alike h hR []
  · cases v with
    | list r =>
      show Alike F R F.val (match Prim.allElems σ vs with | some ws => Prim.extended r ws σ | none => Prim.badArgs σ)
        (match Prim.allElems τ (vs.map F.val) with | some ws => Prim.extended (F.addr r) ws τ | none => Prim.badArgs τ)
      rw [allElems_eq h hR hk.tail]
      cases Prim.allElems σ vs with
      | none => exact .fail
      | some ws => exact extended_alike h hR r ws
    | sym r => rw [List.map_cons, F.val_known hk.head]; exact .fail
    | _ => exact .fail

theorem newObject : Follows (M := M) Prim.newObject := by
  intro F R h E σ τ hR args hk
  rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail
  · cases v with
    | list r =>
      show Alike F R F.val
        (match Prim.slots (M.elems σ r) with | some fs => (match M.alloc σ n%"Object" fs with | (o, σ) => .ok (.obj o) σ) | none => Prim.badArgs σ)
        (match Prim.slots (M.elems τ (F.addr r)) with
          | some fs => (match M.alloc τ n%"Object" fs with | (o, τ) => .ok (.obj o) τ)
          | none => Prim.badArgs τ)
      rw [h.elems r hR]
      rcases slots_or (F := F) (M.elems σ r) with e | ⟨nb, e⟩ <;> rw [e]
      · cases Prim.slots (M.elems σ r) with
        | none => exact .fail
        | some fs => exact alloc_alike h hR _ fs .obj fun _ => rfl
      · exact .fail
    | sym r => rw [List.map_cons, F.val_known hk.head]; exact .fail
    | _ => exact .fail
  · cases v with
    | sym r => rw [List.map_cons, F.val_known hk.head]; exact .fail
    | _ => exact .fail

theorem currentRealm : Follows (M := M) Prim.currentRealm := by
  intro F R h E σ τ hR args hk
  obtain ⟨P, callers, cx, ag⟩ := E
  rcases args with _ | ⟨v, vs⟩
  · cases cx with
    | nil => exact .fail
    | cons c cs => exact fieldOf_alike h hR c _ (F.hidden_plain rfl c)
  · cases cx <;> exact .fail

theorem add : FollowsOperator (M := M) Prim.add := by
  intro F R h E σ τ hR args hk ho
  have ha := realArith_alike (F := F) hR RealTerm.add (fun _ _ => rfl) hk
  peel 12
  all_goals (try simp only [known_cons, Filling.isUnknown, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hk)
  all_goals (try simp only [List.map_cons, List.map_nil, Filling.val, hk] at ha ⊢)
  all_goals first
    | exact ha
    | arith_case hR hk
    | exact withRoom_alike hR ho _ _ _ (bigOf_alike hR _)
    | (simp only [Prim.add]; split <;> first | exact addDecimal_alike hR _ _ _ | exact .fail)

theorem sub : FollowsOperator (M := M) Prim.sub := by
  intro F R h E σ τ hR args hk ho
  have ha := realArith_alike (F := F) hR RealTerm.sub (fun _ _ => rfl) hk
  peel 12
  all_goals (try simp only [known_cons, Filling.isUnknown, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hk)
  all_goals (try simp only [List.map_cons, List.map_nil, Filling.val, hk] at ha ⊢)
  all_goals first
    | exact ha
    | arith_case hR hk
    | exact withRoom_alike hR ho _ _ _ (bigOf_alike hR _)
    | (simp only [Prim.sub]; split <;> first | exact .ok hR | exact .fail)

end Prims

end Facts
