import Facts.Compose
import Facts.Opened

/-!
# One value under two names

Behind a loop each value that its rounds change has the name that it had in the last round. When another script has gone through the same loop before, the value has a name already. Then a state
with that name in its place is the same state, and the real run is there, too: nothing but the names is different (`Filled.renamed`, spec 028 DEC-5).
-/

namespace Facts

open Ecma Ecma.Machine

section
variable {S : Sorts}

/-- Other names for some unknowns: what stands in the places of `us` is `ys`. Every cell is where it was, and every other unknown stands for itself. -/
def newNames (us : List (Nat × Shape)) (ys : List (Val S)) : Filling S where
  addr := id
  addr_inj e := .inl e
  unknown r := (Given.valueAt false r us ys).bind Val.language?
  marks r := (Given.valueAt true r us ys).bind thing?

/-- The old and the new name stand for the same value. -/
structure SameNames (F : Filling S) (us : List (Nat × Shape)) (ys : List (Val S)) : Prop where
  symbols : ∀ r v, Given.valueAt false r us ys = some v → F.val v = F.val (.sym r)
  marks : ∀ r v, Given.valueAt true r us ys = some v → F.val v = F.val (mark r) ∧ F.marks r ≠ none

variable {F : Filling S} {us : List (Nat × Shape)} {ys : List (Val S)} {K : Knowledge S} {n : Nat}

/-- Then it makes no difference whether the names are changed first. -/
theorem newNames_agree (h : SameNames F us ys) : Agree K n F (F.comp (newNames us ys)) := by
  refine { addr := fun _ _ => rfl, sym := fun r _ => ?_, marks := fun r _ => ?_, unsaid := fun r s hs => ?_, secret := fun r hr => ?_ }
  · rw [Filling.comp_sym]
    cases hu : (newNames us ys).unknown r with
    | none => rw [Filling.val_sym _ hu]; rfl
    | some w =>
      rw [Filling.val_sym_unknown _ hu]
      obtain ⟨v, hv, hw⟩ := Option.bind_eq_some_iff.1 (show (Given.valueAt false r us ys).bind Val.language? = some w from hu)
      have e : w.val = v := Val.language?_eq_some.1 hw
      rw [e]; exact (h.symbols r v hv).symm
  · show F.marks r = match (newNames us ys).marks r with | some w => some (F.thing w) | none => F.marks r
    cases hu : (newNames us ys).marks r with
    | none => rfl
    | some w =>
      obtain ⟨v, hv, hw⟩ := Option.bind_eq_some_iff.1 (show (Given.valueAt true r us ys).bind thing? = some w from hu)
      obtain ⟨same, there⟩ := h.marks r v hv
      cases hm : F.marks r with
      | none => exact absurd hm there
      | some w' =>
        have e : w.val = v := by
          unfold thing? at hw
          split at hw
          · cases hw; rfl
          · cases hw
        refine congrArg some ?_
        have val := F.val_mark hm
        cases w'
        simp only [Filling.thing, e, same, val]
  · show (false || F.unsaid r s) = true
    rw [hs]; rfl
  · show (false || F.secret r) = true
    rw [hr]; rfl

end

namespace Exact

open EcmaEngine

variable {F : Filling sorts} {us : List (Nat × Shape)} {ys : List (Val sorts)}

/-- A cell with the new names is filled in by the same real cell. -/
theorem CellFilled.renamed {r : Ref} {c c' d : Cell} (alone : ∀ r, F.shared r = false) (h : CellFilled (newNames us ys) r c c') (h' : CellFilled (F.comp (newNames us ys)) r c d) : CellFilled F r c' d where
  keys p _ := by cases p.1 <;> first | rfl | exact alone _
  kind := h'.kind.trans h.kind.symm
  fields := by
    have names : (F.comp (newNames us ys)).hidden r = F.hidden r := funext fun f => by
      show ((false || F.secret r) && isSecret f) = (F.secret r && isSecret f)
      rw [Bool.false_or]
    have here := h.fields
    rw [others_all (fun f => Filling.hidden_none _ (show (newNames us ys).secret r = false from rfl) f), others_all (fun f => Filling.hidden_none _ (show (newNames us ys).secret r = false from rfl) f)] at here
    have there := h'.fields
    rw [names, Filling.comp_fields, ← others_fields, ← here] at there
    exact there
  elems := by rw [h'.elems, h.elems, Filling.comp_map]
  props := by
    have all : c'.props.toList = c.props.toList.map fun p => ((newNames us ys).key p.1, (newNames us ys).property p.2) := h.props.all fun _ => rfl
    have key (k : Key sorts) : (newNames us ys).key k = k := by cases k <;> rfl
    refine ⟨fun k hk => ?_, fun s q hq => ?_, fun ha => ?_⟩
    · have there := h'.props.found k (show isNamed (S := sorts) (fun s => false || F.unsaid r s) k = false by cases k <;> first | rfl | exact (Bool.false_or _).trans hk)
      have here := h.props.found k (by cases k <;> rfl)
      rw [Filling.comp_key, key] at there
      rw [key] at here
      rw [there, here, Option.map_map]
      exact congrArg (Option.map · _) (funext fun p => Filling.comp_property F _ p)
    · obtain ⟨t, p, hp, e⟩ := h'.props.symbols s q hq
      exact ⟨t, (newNames us ys).property p, by rw [all]; exact List.mem_map.2 ⟨_, hp, rfl⟩, e⟩
    · have there := h'.props.all fun s => (Bool.false_or _).trans (ha s)
      rw [there, all, List.map_map]
      exact List.map_congr_left fun p _ => by simp only [Function.comp, Filling.comp_key, Filling.comp_property]
  bindings := by
    have here := h.bindings
    have all : ∀ s, (newNames us ys).unsaid r s = false := fun _ => rfl
    rw [others_all all, others_all all] at here
    have names : (F.comp (newNames us ys)).unsaid r = F.unsaid r := funext fun s => Bool.false_or _
    have there := h'.bindings
    rw [names] at there
    rw [there, here]
    refine Eq.trans ?_ (congrArg (List.map _) (others_map (g := id) (f := (newNames us ys).binding) (fun _ => rfl) _).symm)
    rw [List.map_map]
    exact List.map_congr_left fun p _ => by simp only [Function.comp, id, Filling.comp_binding]
  suspended := by
    rw [h'.suspended, h.suspended, List.map_map]
    exact List.map_congr_left fun f _ => by simp only [Function.comp, Filling.comp_frame]

/-- spec 028 DEC-5: a store with the new names is filled in by the same real store. -/
theorem Filled.renamed {K : Knowledge sorts} {s b τ : Store} (h : Filled F s τ) (alone : ∀ r, F.shared r = false) (names : SameNames F us ys) (size : b.size = s.size)
    (within_ : withinStore K s.size s = true) (same : ∀ r : Nat, r < s.size → b.cell? r = s.cell? r ∨ AtFilled (newNames us ys) r (s.cell? r) (b.cell? r)) : Filled F b τ where
  next k := by rw [size]; exact h.next k
  alone k := by rw [size]; exact h.alone k
  cells r := by
    by_cases lt : (r : Nat) < s.size
    · have hc := h.cells r
      rcases same r lt with e | e
      · rw [e]; exact hc
      · revert hc e
        cases hs : s.cell? r with
        | none => intro hc e; cases hb : b.cell? r <;> rw [hb] at e <;> cases e; exact hc
        | some c =>
          intro hc e
          cases hb : b.cell? r <;> rw [hb] at e <;> cases e
          next c' e =>
          cases hd : τ.cell? (F.addr r) <;> rw [hd] at hc <;> cases hc
          next d hc =>
          refine .some (e.renamed alone (hc.agree (newNames_agree (K := K) (n := s.size) names) (fun p _ => ?_) (withinStore_spec within_ hs)))
          cases p.1 with
          | str => rfl
          | sym t => show (false || F.shared t) = false; rw [alone]; rfl
    · have hc := h.cells r
      rw [show s.cell? r = none from Memory.get?_none _ (Nat.le_of_not_lt lt)] at hc
      rw [show b.cell? r = none from Memory.get?_none _ (by rw [size]; exact Nat.le_of_not_lt lt)]
      exact hc

end Exact

end Facts
