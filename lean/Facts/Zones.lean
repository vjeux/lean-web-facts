import Facts.Answers
import Intl.Zones.Profiles

/-!
# What the profiles of engines answer about time zones

They read names and numbers, and make new Lists of Strings and BigInts, so what they answer goes along with every filling. So `Exact.fills` holds for the model of a page with
the time zones of its engine (spec 020 FR8).
-/

namespace Facts.Exact

open Ecma EcmaEngine Intl.Zones

variable {F : Filling sorts} {σ τ : Store}

/-! ## What is read -/

theorem nameIn_eq {v : Val sorts} (hv : F.isUnknown v = false) : nameIn (F.val v) = nameIn v := by
  cases v with
  | sym r => rw [F.val_known hv]; rfl
  | real x => rw [F.val_known_real hv]
  | _ => rfl

theorem integersOf_eq (h : Filled F σ τ) {r : Ref} (hr : ∀ f, F.isUnknown (σ.field r f) = false) : ∀ (names : List Name), (names.all fun f => !isSecret f) = true →
    integersOf τ (F.addr r) names = integersOf σ r names
  | [], _ => rfl
  | f :: names, hn => by
    obtain ⟨hf, hn⟩ := Bool.and_eq_true_iff.1 hn
    have ih := integersOf_eq h hr names hn
    have cons (ρ : Store) (r : Ref) : integersOf ρ r (f :: names) = (int? (ρ.field r f)).bind fun n => (integersOf ρ r names).bind fun ns => some (n :: ns) := by
      unfold integersOf; rw [List.mapM_cons]; rfl
    rw [cons, cons, h.field r f (F.hidden_plain (by simpa only [Bool.not_eq_true'] using hf) r), int?_eq (hr f), ih]

theorem integers_eq : ∀ {vs : List (Val sorts)}, Known F vs → (vs.map F.val).mapM int? = vs.mapM int?
  | [], _ => rfl
  | v :: vs, hk => by rw [List.map_cons, List.mapM_cons, List.mapM_cons, int?_eq hk.head, integers_eq hk.tail]

theorem clockIn_eq (h : Filled F σ τ) {args : List (Val sorts)} (hk : Known F args) (hr : ∀ v ∈ args, KnownRecord F σ.field v) : clockIn τ (args.map F.val) = clockIn σ args := by
  have numbers (ρ : Store) (args : List (Val sorts)) (hn : ∀ r, args ≠ [.record r]) : clockIn ρ args = (args.mapM int?).bind clockOf := by
    unfold clockIn
    split
    · next r => exact absurd rfl (hn r)
    · show (List.mapM (m := Option) _ args).bind clockOf = _
      refine congrArg (fun f : Val sorts → Option Int => (args.mapM f).bind clockOf) (funext fun v => ?_)
      cases v <;> first
        | rfl
        | (rename_i a; cases a <;> rfl)
  by_cases one : ∃ r, args = [.record r]
  · obtain ⟨r, rfl⟩ := one
    obtain ⟨ka, ha⟩ := hr _ List.mem_cons_self r rfl n%"ISODate"
    obtain ⟨kb, hb⟩ := hr _ List.mem_cons_self r rfl n%"Time"
    have plain (f : Name) (hf : isSecret f = false) : τ.field (F.addr r) f = F.val (σ.field r f) := h.field r f (F.hidden_plain hf r)
    simp only [List.map_cons, List.map_nil, Filling.val, clockIn, plain _ (by rfl : isSecret n%"ISODate" = false), plain _ (by rfl : isSecret n%"Time" = false)]
    revert ka ha kb hb
    generalize σ.field r n%"ISODate" = a, σ.field r n%"Time" = b
    intro ka ha kb hb
    cases a with
    | record date => cases b with
      | record time => simp only [Filling.val]; rw [integersOf_eq h (ha _ rfl), integersOf_eq h (hb _ rfl)] <;> rfl
      | sym r => by_unknown
      | real x => rw [F.val_known_real kb]; rfl
      | _ => rfl
    | sym r => by_unknown
    | real x => rw [F.val_known_real ka]
    | _ => rfl
  · rw [numbers σ args fun r e => one ⟨r, e⟩, numbers τ _ fun r e => ?_, integers_eq hk]
    rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
    · cases e
    · have e := (List.cons.inj e).1
      cases v <;> first
        | (cases e; done)
        | exact one ⟨_, rfl⟩
        | (known_at hk.head e; cases e)
    · cases (List.cons.inj e).2

/-! ## What is answered -/

/-- A new List of values that have no address in them. -/
theorem listOf_filled (h : Filled F σ τ) {vs : List (Val sorts)} (hv : vs.map F.val = vs) :
    AnswerFilled F (Filled F) (some (.ok (listOf vs σ))) (some (.ok (listOf vs τ))) := by
  have hs := (h.alloc n%"List" []).setElems (σ.alloc n%"List" []).1 vs (h.alone 0)
  rw [hv, ← h.alloc_ref n%"List" []] at hs
  have hn := AnswerFilled.ok (F := F) (R := Filled F) (v := .list (σ.alloc n%"List" []).1) hs
  rw [show F.val (.list (σ.alloc n%"List" []).1) = .list (F.addr (σ.alloc n%"List" []).1) from rfl, ← h.alloc_ref n%"List" []] at hn
  exact hn

theorem bind_filled {α : Type} (o : Option α) {f g : α → Option (Except Name (Val sorts × Store))} (hf : ∀ a, AnswerFilled F (Filled F) (f a) (g a)) :
    AnswerFilled F (Filled F) (o.bind f) (o.bind g) := by
  cases o with
  | none => exact .none
  | some a => exact hf a

theorem ite_filled {c : Prop} [Decidable c] {x x' y y' : Option (Except Name (Val sorts × Store))} (hx : AnswerFilled F (Filled F) x x') (hy : AnswerFilled F (Filled F) y y') :
    AnswerFilled F (Filled F) (if c then x else y) (if c then x' else y') := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]; exact hx
  · rw [ite_eq_right hc, ite_eq_right hc]; exact hy

/-- Goes through the arguments of an operation that has an answer to a name and a number alone, and leaves that case. -/
macro "by_two" args:ident hk:ident : tactic => `(tactic| (
  rcases $args:ident with _ | ⟨a, _ | ⟨b, bs⟩⟩ <;> try exact .none
  cases b <;> cases bs <;> first
    | exact .none
    | (rw [List.map_cons, List.map_cons]; known (Known.head (Known.tail $hk)); exact .none)
    | simp only [List.map_cons, List.map_nil, Filling.val, nameIn_eq (Known.head $hk)]))

instance zoned_filled (Z : Zoned) : AnswersFilled Z.answers where
  filled {F σ τ} what args h hk hr := by
    replace hk : Known F args := hk
    unfold Zoned.answers
    -- by the operations, in their order there
    refine ite_filled ?offset (ite_filled ?instants (ite_filled ?transition (ite_filled (.ok h) (ite_filled (listOf_filled h (by rw [List.map_map]; rfl))
      (ite_filled ?primary (ite_filled (.ok h) (ite_filled (ite_filled .none .error) (ite_filled ?before .none))))))))
    case offset =>
      by_two args hk
      exact bind_filled _ fun _ => .ok h
    case instants =>
      cases args with
      | nil => exact .none
      | cons a time =>
        simp only [List.map_cons, nameIn_eq hk.head, clockIn_eq h hk.tail fun v hv => hr v (List.mem_cons_of_mem _ hv)]
        exact bind_filled _ fun _ => bind_filled _ fun _ => listOf_filled h (by rw [List.map_map]; rfl)
    case transition =>
      by_two args hk
      exact bind_filled _ fun T => by split <;> exact .ok h
    case primary =>
      rcases args with _ | ⟨a, _ | ⟨b, bs⟩⟩
      · exact .none
      · simp only [List.map_cons, List.map_nil, nameIn_eq hk.head]
        exact bind_filled _ fun _ => .ok h
      · exact .none
    case before =>
      by_two args hk
      refine bind_filled _ fun T => ?_
      split
      · exact bind_filled _ fun _ => listOf_filled h rfl
      · exact .none

/-- spec 020 FR8: what a profile answers about time zones goes along with every filling. -/
instance zones_filled (p : Profile) : AnswersFilled (Intl.Zones.answers p) where
  filled what args h hk hr := by
    unfold Intl.Zones.answers
    cases ofProfile p with
    | none => exact .none
    | some zones =>
      refine ite_filled ?_ .none
      cases zones.get with
      | none => exact .error
      | some zones => exact (zoned_filled _).filled what args h hk hr

end Facts.Exact
