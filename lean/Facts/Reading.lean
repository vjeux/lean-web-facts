import Facts.Calculating
import Facts.Indices

/-!
# The steps that read an element of an Array

`Get` and `HasProperty` (§7.3.2, §7.3.11) of an Array whose elements are some values, when they are called with the text of an index that it has. They return the element, and *true*, and leave
nothing behind but new Records (spec 028 DEC-5). The Array has the internal methods of ordinary objects, but for [[DefineOwnProperty]].
-/

namespace Facts.Elements

open Ecma Ecma.Machine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties
open EcmaEngine.ShortcutCorrect.Dates (eval_var eval_field)

/-- The algorithms of reading that lean-web's proofs about writing don't speak of. -/
def reading : List AlgId := [n%"Get", n%"ordinary object.[[Get]]", n%"OrdinaryGet", n%"HasProperty", n%"ordinary object.[[HasProperty]]", n%"OrdinaryHasProperty"]

/-- A program has these steps as ES2026 has them, and those that lean-web's proofs about properties speak of. -/
structure HasReading (P : Machine.Program) : Prop where
  steps : ∀ a ∈ reading, P.def? a = (Es2026.def? a).map Def.plain
  properties : HasProperties P

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ' : M.Store}

theorem HasReading.fetch (has : HasReading P) {a : AlgId} (ha : a ∈ reading) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

/-- An object that is read as an ordinary one. -/
structure IsRead (σ : M.Store) (o : Ref) : Prop where
  there : There σ o
  own : hasOrdinary σ o n%"GetOwnProperty" = true
  get : hasOrdinary σ o n%"Get" = true
  asked : hasOrdinary σ o n%"HasProperty" = true

/-- A value of the language comes back as the value of a normal completion. -/
theorem eval_returns {E : Env M} {L : Locals M} {e : Exp} {v : LanguageValue M.toSorts} (he : eval E L e σ = .ok v.val σ) : eval E L (.asCompletion e) σ = .ok (.normal v.val) σ := by
  show toCompletion (eval E L e σ) = _
  rw [he]
  have hv := v.isLanguageValue
  cases h : v.val <;> first | rfl | (rw [h] at hv; cases hv)

section
variable (has : HasReading P)
include has

/-- §7.3.2, §10.1.8: a data property that the object has itself. -/
theorem gets {o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {w e c : Bool} (plain : IsRead σ o) (h : M.prop σ o k = some (.data v w e c)) :
    EndsIn P H cx ag σ n%"Get" [.obj o, k.val] fun x σ' => x = .normal v.val ∧ Keeps σ σ' := by
  have at₁ := has.fetch (a := n%"Get") (by decide)
  have at₂ := has.fetch (a := n%"ordinary object.[[Get]]") (by decide)
  have at₃ := has.fetch (a := n%"OrdinaryGet") (by decide)
  have inner : EndsIn P H cx ag σ n%"OrdinaryGet" [.obj o, k.val, .obj o] fun x σ' => x = .normal v.val ∧ Keeps σ σ' := by
    refine ⟨_, has.steps n%"OrdinaryGet" (by decide), rfl, rfl, .internal (at₃ 0) (fun E _ => rfl) rfl (ordinary_method has.properties plain.own rfl) (own_data has.properties plain.there h)
      fun x σ₁ ⟨hk, d, e₁, _, hd⟩ => ?_⟩
    subst e₁
    refine .unwrap (at₃ 1) rfl (.no (at₃ 2) (fun E _ => rfl) (.gives (at₃ 10) (fun E _ => rfl) (is_data has.properties hd.toIsData) fun y σ₂ ⟨e₂, e₃⟩ => ?_))
    subst e₂; subst e₃
    exact .yes (at₃ 11) (fun E _ => rfl) (.ret (at₃ 12) (fun E _ => eval_returns (eval_field rfl hd.value (value_there v))) ⟨rfl, hk⟩)
  have method : EndsIn P H cx ag σ n%"ordinary object.[[Get]]" [.obj o, k.val, .obj o] fun x σ' => x = .normal v.val ∧ Keeps σ σ' := by
    refine ⟨_, has.steps n%"ordinary object.[[Get]]" (by decide), rfl, rfl, .gives (at₂ 0) (fun E _ => rfl) inner fun x σ₁ ⟨e₁, hk⟩ => ?_⟩
    subst e₁
    exact .unwrap (at₂ 1) rfl (.ret (at₂ 2) (fun E _ => eval_returns (eval_var rfl (value_there v))) ⟨rfl, hk⟩)
  refine ⟨_, has.steps n%"Get" (by decide), rfl, rfl, .internal (at₁ 0) (fun E _ => rfl) rfl (ordinary_method has.properties plain.get rfl) method fun x σ₁ ⟨e₁, hk⟩ => ?_⟩
  subst e₁
  exact .unwrap (at₁ 1) rfl (.ret (at₁ 2) (fun E _ => eval_returns (eval_var rfl (value_there v))) ⟨rfl, hk⟩)

/-- §7.3.11, §10.1.7: and the object has it. -/
theorem has_it {o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {w e c : Bool} (plain : IsRead σ o) (h : M.prop σ o k = some (.data v w e c)) :
    EndsIn P H cx ag σ n%"HasProperty" [.obj o, k.val] fun x σ' => x = .normal (.bool true) ∧ Keeps σ σ' := by
  have at₁ := has.fetch (a := n%"HasProperty") (by decide)
  have at₂ := has.fetch (a := n%"ordinary object.[[HasProperty]]") (by decide)
  have at₃ := has.fetch (a := n%"OrdinaryHasProperty") (by decide)
  have inner : EndsIn P H cx ag σ n%"OrdinaryHasProperty" [.obj o, k.val] fun x σ' => x = .normal (.bool true) ∧ Keeps σ σ' := by
    refine ⟨_, has.steps n%"OrdinaryHasProperty" (by decide), rfl, rfl, .internal (at₃ 0) (fun E _ => rfl) rfl (ordinary_method has.properties plain.own rfl) (own_data has.properties plain.there h)
      fun x σ₁ ⟨hk, d, e₁, _, hd⟩ => ?_⟩
    subst e₁
    exact .unwrap (at₃ 1) rfl (.yes (at₃ 2) (fun E _ => rfl) (.ret (at₃ 3) (fun E _ => rfl) ⟨rfl, hk⟩))
  have method : EndsIn P H cx ag σ n%"ordinary object.[[HasProperty]]" [.obj o, k.val] fun x σ' => x = .normal (.bool true) ∧ Keeps σ σ' := by
    refine ⟨_, has.steps n%"ordinary object.[[HasProperty]]" (by decide), rfl, rfl, .gives (at₂ 0) (fun E _ => rfl) inner fun x σ₁ ⟨e₁, hk⟩ => ?_⟩
    subst e₁
    exact .unwrap (at₂ 1) rfl (.ret (at₂ 2) (fun E _ => rfl) ⟨rfl, hk⟩)
  refine ⟨_, has.steps n%"HasProperty" (by decide), rfl, rfl, .internal (at₁ 0) (fun E _ => rfl) rfl (ordinary_method has.properties plain.asked rfl) method fun x σ₁ ⟨e₁, hk⟩ => ?_⟩
  subst e₁
  exact .unwrap (at₁ 1) rfl (.ret (at₁ 2) (fun E _ => rfl) ⟨rfl, hk⟩)

end

end Facts.Elements
