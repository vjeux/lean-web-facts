import Facts.Entries
import Facts.Setting

/-!
# Reading a property of an object, or of what it inherits from

`o.[[Get]](k, r)` (§10.1.8) and `HasProperty(o, k)` (§7.3.11) for objects with the ordinary internal methods, whatever properties they have, and for every String or Symbol `k`, also one that nobody knows. The
object itself has the property, or one of those above it, or none has. Only new Records are left behind (spec 025 FR5).

`found` says what [[Get]] gives. It has no answer for a getter, which is a function of a program.
-/

namespace Facts.Looking

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties Facts.Own Facts.Setting
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field evalAll_two eval_var test_is test_not)

/-- The algorithms that read a property of an ordinary object, or ask whether there is one. -/
def looking : List AlgId := [n%"ordinary object.[[Get]]", n%"OrdinaryGet", n%"HasProperty", n%"ordinary object.[[HasProperty]]", n%"OrdinaryHasProperty"]

/-- A program has them as ES2026 has them, and those that they call. -/
structure HasLooking (P : Machine.Program) : Prop where
  steps : ∀ a ∈ looking, P.def? a = (Es2026.def? a).map Def.plain
  writing : HasWriting P

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ₂ σ' : M.Store}

theorem HasLooking.fetch (has : HasLooking P) {a : AlgId} (ha : a ∈ looking) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

/-- The value of a property, when no function has to be called for it. -/
def valueOf : Property M.toSorts → Option (LanguageValue M.toSorts)
  | .data v _ _ _ => some v
  | .accessor g _ _ _ => match g.val with
    | .undefined => some .undefined
    | _ => none

/-- What [[Get]] gives from an object on up: the value of the first property with this key, or *undefined* when there is none. -/
def found (σ : M.Store) (k : Key M.toSorts) : (fuel : Nat) → (o : Value M) → Option (LanguageValue M.toSorts)
  | _, .null => some .undefined
  | fuel + 1, .obj o => match hasOrdinary σ o n%"Get" && hasOrdinary σ o n%"GetOwnProperty" with
    | true => match M.prop σ o k with
      | some p => valueOf p
      | none => match hasOrdinary σ o n%"GetPrototypeOf" with
        | true => found σ k fuel (M.field σ o n%"Prototype")
        | false => none
    | false => none
  | _, _ => none

/-- Whether an object has a property with this key, or one of those above it. -/
def answersTo (σ : M.Store) (k : Key M.toSorts) : (fuel : Nat) → (o : Value M) → Option Bool
  | _, .null => some false
  | fuel + 1, .obj o => match hasOrdinary σ o n%"HasProperty" && hasOrdinary σ o n%"GetOwnProperty" with
    | true => match M.prop σ o k with
      | some _ => some true
      | none => match hasOrdinary σ o n%"GetPrototypeOf" with
        | true => answersTo σ k fuel (M.field σ o n%"Prototype")
        | false => none
    | false => none
  | _, _ => none

/-- An object that was asked is in the store. -/
theorem there_of_found {k : Key M.toSorts} {fuel : Nat} {o : Ref} {v : LanguageValue M.toSorts} (h : found σ k (fuel + 1) (.obj o) = some v) : There σ o := fun e => by
  have hp : M.prop σ o k = none := by rw [show M.prop σ o = fun _ => none from congrArg Contents.prop e]
  have hf : M.field σ o n%"Prototype" = .absent := by rw [M.laws.fields_eq, show M.fields σ o = [] from congrArg Contents.fields e]; rfl
  unfold found at h
  rw [hp, hf] at h
  split at h
  · simp only at h
    split at h
    · cases fuel <;> (unfold found at h; cases h)
    · cases h
  · cases h

theorem there_of_answers {k : Key M.toSorts} {fuel : Nat} {o : Ref} {b : Bool} (h : answersTo σ k (fuel + 1) (.obj o) = some b) : There σ o := fun e => by
  have hp : M.prop σ o k = none := by rw [show M.prop σ o = fun _ => none from congrArg Contents.prop e]
  have hf : M.field σ o n%"Prototype" = .absent := by rw [M.laws.fields_eq, show M.fields σ o = [] from congrArg Contents.fields e]; rfl
  unfold answersTo at h
  rw [hp, hf] at h
  split at h
  · simp only at h
    split at h
    · cases fuel <;> (unfold answersTo at h; cases h)
    · cases h
  · cases h

/-- What is found stays the same when the store gets more. -/
theorem found_keeps (hk : Keeps σ σ') {k : Key M.toSorts} {v : LanguageValue M.toSorts} : ∀ (fuel : Nat) (o : Value M), found σ k fuel o = some v → found σ' k fuel o = some v
  | fuel, .null, h => by cases fuel <;> exact h
  | fuel + 1, .obj o, h => by
    have there := there_of_found h
    unfold found at h ⊢
    rw [hasOrdinary_same (kept_field hk there _), hasOrdinary_same (kept_field hk there _), hasOrdinary_same (kept_field hk there _), kept_prop hk there k, kept_field hk there]
    split at h
    · split at h
      · exact h
      · split at h
        · exact found_keeps hk fuel _ h
        · cases h
    · cases h
  | 0, .obj _, h => by cases h
  | fuel, .undefined, h | fuel, .bool _, h | fuel, .str _, h | fuel, .sym _, h | fuel, .num _, h | fuel, .big _, h | fuel, .math _, h | fuel, .enum _, h | fuel, .list _, h | fuel, .record _, h
  | fuel, .completion .., h | fuel, .closure .., h | fuel, .alg _, h | fuel, .node .., h | fuel, .text _, h | fuel, .real _, h | fuel, .charSet _, h | fuel, .prop .., h | fuel, .absent, h
  | fuel, .rest _, h | fuel, .interval .., h => by cases fuel <;> cases h

/-- The same of whether there is a property. -/
theorem answers_keeps (hk : Keeps σ σ') {k : Key M.toSorts} {b : Bool} : ∀ (fuel : Nat) (o : Value M), answersTo σ k fuel o = some b → answersTo σ' k fuel o = some b
  | fuel, .null, h => by cases fuel <;> exact h
  | fuel + 1, .obj o, h => by
    have there := there_of_answers h
    unfold answersTo at h ⊢
    rw [hasOrdinary_same (kept_field hk there _), hasOrdinary_same (kept_field hk there _), hasOrdinary_same (kept_field hk there _), kept_prop hk there k, kept_field hk there]
    split at h
    · split at h
      · exact h
      · split at h
        · exact answers_keeps hk fuel _ h
        · cases h
    · cases h
  | 0, .obj _, h => by cases h
  | fuel, .undefined, h | fuel, .bool _, h | fuel, .str _, h | fuel, .sym _, h | fuel, .num _, h | fuel, .big _, h | fuel, .math _, h | fuel, .enum _, h | fuel, .list _, h | fuel, .record _, h
  | fuel, .completion .., h | fuel, .closure .., h | fuel, .alg _, h | fuel, .node .., h | fuel, .text _, h | fuel, .real _, h | fuel, .charSet _, h | fuel, .prop .., h | fuel, .absent, h
  | fuel, .rest _, h | fuel, .interval .., h => by cases fuel <;> cases h

/-- What a prototype has to be, where a search has an answer. -/
theorem above_of_found {k : Key M.toSorts} {fuel : Nat} {u : Value M} {v : LanguageValue M.toSorts} (h : found σ k fuel u = some v) : u = .null ∨ ∃ c, u = .obj c := by
  cases u with
  | null => exact .inl rfl
  | obj c => exact .inr ⟨c, rfl⟩
  | _ => cases fuel <;> cases h

theorem above_of_answers {k : Key M.toSorts} {fuel : Nat} {u : Value M} {b : Bool} (h : answersTo σ k fuel u = some b) : u = .null ∨ ∃ c, u = .obj c := by
  cases u with
  | null => exact .inl rfl
  | obj c => exact .inr ⟨c, rfl⟩
  | _ => cases fuel <;> cases h

section
variable (has : HasLooking P)
include has

/-- spec 025 FR5 (§10.1.8): **`o.[[Get]](k, r)` returns what `found` says**, for every String and Symbol `k`, whatever properties `o` and the objects above it have. Only new Records are left behind. -/
theorem gets {k : Key M.toSorts} {r : Value M} {v : LanguageValue M.toSorts} : ∀ (fuel : Nat) {σ : M.Store} (o : Ref), found σ k fuel (.obj o) = some v →
    EndsIn P H cx ag σ n%"ordinary object.[[Get]]" [.obj o, k.val, r] fun x σ' => x = .normal v.val ∧ Adds σ σ'
  | 0, _, _, h => by cases h
  | fuel + 1, σ, o, h => by
    have at₁ := has.fetch (a := n%"ordinary object.[[Get]]") (by decide)
    have at₂ := has.fetch (a := n%"OrdinaryGet") (by decide)
    have there := there_of_found h
    unfold found at h
    split at h
    case h_2 => cases h
    next hm =>
    rw [Bool.and_eq_true] at hm
    refine ⟨_, has.steps n%"ordinary object.[[Get]]" (by decide), rfl, rfl, .gives (at₁ 0) (vs := [.obj o, k.val, r]) (Q₁ := fun x σ' => x = .normal v.val ∧ Adds σ σ') (fun E _ => rfl) ?_ fun x σ₁ ⟨e, adds⟩ => ?_⟩
    case refine_2 =>
      subst e
      exact .unwrap (at₁ 1) rfl (.ret (at₁ 2) (fun E _ => Entries.completion_value v (eval_var rfl (value_there v))) ⟨rfl, adds⟩)
    refine ⟨_, has.steps n%"OrdinaryGet" (by decide), rfl, rfl, .internal (at₂ 0) (vs := [k.val]) (fun E _ => args_var rfl (args_var rfl rfl)) rfl (ordinary_is has.writing.objects hm.2 rfl) (own has.writing.owning there) fun x σ₁ hx => ?_⟩
    cases hp : M.prop σ o k with
    | none =>
      rw [hp] at h hx
      simp only at h
      split at h
      case h_2 => cases h
      next hg =>
      obtain ⟨adds, rfl⟩ := hx
      have keeps := adds.keeps
      have hg' : hasOrdinary σ₁ o n%"GetPrototypeOf" = true := (hasOrdinary_same (kept_field keeps there _)).trans hg
      refine .unwrap (at₂ 1) rfl (.yes (at₂ 2) (fun E _ => rfl) (.internal (at₂ 3) (vs := []) (fun E _ => rfl) rfl (ordinary_is has.writing.objects hg' rfl)
        (prototype_of has.writing (kept_field keeps there _) (above_of_found h)) fun x σ₂ ⟨e, s⟩ => ?_))
      subst e; replace s := s.symm; subst s
      refine .unwrap (at₂ 4) rfl ?_
      rcases above_of_found h with hv | ⟨c, hv⟩
      · rw [hv] at h ⊢
        obtain rfl : v = .undefined := by cases fuel <;> (cases h; rfl)
        exact .yes (at₂ 5) (fun E _ => rfl) (.ret (at₂ 6) (fun E _ => rfl) ⟨rfl, adds⟩)
      · rw [hv] at h ⊢
        obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := by cases fuel with
          | zero => cases h
          | succ n => exact ⟨n, rfl⟩
        have h' := found_keeps keeps _ _ h
        have method : hasOrdinary σ₁ c n%"Get" = true := by
          have h := h'
          unfold found at h
          split at h
          · next hm => rw [Bool.and_eq_true] at hm; exact hm.1
          · cases h
        refine .no (at₂ 5) (fun E _ => rfl) (.internal (at₂ 7) (vs := [k.val, r]) (fun E _ => args_var rfl (args_var rfl (args_var rfl rfl))) rfl (ordinary_is has.writing.objects method rfl) (gets (fuel + 1) c h')
          fun x σ₂ ⟨e, adds₂⟩ => ?_)
        subst e
        exact .unwrap (at₂ 8) rfl (.ret (at₂ 9) (fun E _ => Entries.completion_value v (eval_var rfl (value_there v))) ⟨rfl, adds.trans adds₂⟩)
    | some p =>
      rw [hp] at h hx
      obtain ⟨adds, d, rfl, hd⟩ := hx
      cases p with
      | data w w' e c =>
        obtain rfl : w = v := Option.some.inj h
        have full := full_of hd
        refine .unwrap (at₂ 1) rfl (.no (at₂ 2) (fun E _ => rfl) (.gives (at₂ 10) (vs := [.record d]) (fun E _ => rfl) (is_data has.writing full.toIsData) fun x σ₂ ⟨e, s⟩ => ?_))
        subst e; subst s
        exact .yes (at₂ 11) (fun E _ => rfl) (.ret (at₂ 12) (fun E _ => Entries.completion_value w (eval_field (eval_var rfl nofun) full.value (value_there w))) ⟨rfl, adds⟩)
      | accessor g s e c =>
        have at_ (f : Name) : M.field σ₁ d f = (find? f [(n%"Get", g.val), (n%"Set", s.val), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)]).getD .absent := by
          rw [M.laws.fields_eq, show M.fields σ₁ d = _ from hd.fields]; rfl
        unfold valueOf at h
        simp only at h
        split at h
        case h_2 => cases h
        next hg =>
        cases h
        have get : M.field σ₁ d n%"Get" = .undefined := (at_ _).trans hg
        refine .unwrap (at₂ 1) rfl (.no (at₂ 2) (fun E _ => rfl) (.gives (at₂ 10) (vs := [.record d]) (Q₁ := fun x σ' => x = .bool false ∧ σ' = σ₁) (fun E _ => rfl) ?_ fun x σ₂ ⟨e, s⟩ => ?_))
        · have at₃ := has.writing.fetch (a := n%"IsDataDescriptor") (by decide)
          exact ⟨_, has.writing.steps n%"IsDataDescriptor" (by decide), rfl, rfl, .no (at₃ 0) (fun E _ => test_hasnt rfl (at_ _) (at_ _)) (.no (at₃ 2) (fun E _ => test_hasnt rfl (at_ _) (at_ _))
            (.ret (at₃ 4) (fun E _ => rfl) ⟨rfl, rfl⟩))⟩
        subst e; replace s := s.symm; subst s
        refine .no (at₂ 11) (fun E _ => rfl) (.gives (at₂ 13) (vs := [.record d]) (Q₁ := fun x σ' => x = .bool true ∧ σ' = σ₁) (fun E _ => rfl) ?_ fun x σ₂ ⟨e, s⟩ => ?_)
        · have at₃ := has.writing.fetch (a := n%"IsAccessorDescriptor") (by decide)
          exact ⟨_, has.writing.steps n%"IsAccessorDescriptor" (by decide), rfl, rfl, .yes (at₃ 0) (fun E _ => test_has rfl get nofun) (.ret (at₃ 1) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩
        subst e; replace s := s.symm; subst s
        exact .assert (at₂ 14) (fun E _ => rfl) (.eval (at₂ 15) (v := .undefined) (fun E _ => eval_field (eval_var rfl nofun) get nofun) (.yes (at₂ 16) (fun E _ => rfl) (.ret (at₂ 17) (fun E _ => rfl) ⟨rfl, adds⟩)))

/-- spec 025 FR5 (§7.3.11, §10.1.7): **`HasProperty(o, k)`, which `k in o` asks, returns whether `o` or an object above it has a property with the key `k`.** -/
theorem asks_property {k : Key M.toSorts} {b : Bool} : ∀ (fuel : Nat) {σ : M.Store} (o : Ref), answersTo σ k fuel (.obj o) = some b →
    EndsIn P H cx ag σ n%"ordinary object.[[HasProperty]]" [.obj o, k.val] fun x σ' => x = .normal (.bool b) ∧ Adds σ σ'
  | 0, _, _, h => by cases h
  | fuel + 1, σ, o, h => by
    have at₁ := has.fetch (a := n%"ordinary object.[[HasProperty]]") (by decide)
    have at₂ := has.fetch (a := n%"OrdinaryHasProperty") (by decide)
    have there := there_of_answers h
    unfold answersTo at h
    split at h
    case h_2 => cases h
    next hm =>
    rw [Bool.and_eq_true] at hm
    refine ⟨_, has.steps n%"ordinary object.[[HasProperty]]" (by decide), rfl, rfl, .gives (at₁ 0) (vs := [.obj o, k.val]) (Q₁ := fun x σ' => x = .normal (.bool b) ∧ Adds σ σ') (fun E _ => args_var rfl (args_var rfl rfl)) ?_
      fun x σ₁ ⟨e, adds⟩ => ?_⟩
    case refine_2 =>
      subst e
      exact .unwrap (at₁ 1) rfl (.ret (at₁ 2) (fun E _ => rfl) ⟨rfl, adds⟩)
    refine ⟨_, has.steps n%"OrdinaryHasProperty" (by decide), rfl, rfl, .internal (at₂ 0) (vs := [k.val]) (fun E _ => args_var rfl (args_var rfl rfl)) rfl (ordinary_is has.writing.objects hm.2 rfl) (own has.writing.owning there) fun x σ₁ hx => ?_⟩
    cases hp : M.prop σ o k with
    | none =>
      rw [hp] at h hx
      simp only at h
      split at h
      case h_2 => cases h
      next hg =>
      obtain ⟨adds, rfl⟩ := hx
      have keeps := adds.keeps
      have hg' : hasOrdinary σ₁ o n%"GetPrototypeOf" = true := (hasOrdinary_same (kept_field keeps there _)).trans hg
      refine .unwrap (at₂ 1) rfl (.no (at₂ 2) (fun E _ => rfl) (.internal (at₂ 4) (vs := []) (fun E _ => rfl) rfl (ordinary_is has.writing.objects hg' rfl)
        (prototype_of has.writing (kept_field keeps there _) (above_of_answers h)) fun x σ₂ ⟨e, s⟩ => ?_))
      subst e; replace s := s.symm; subst s
      refine .unwrap (at₂ 5) rfl ?_
      rcases above_of_answers h with hv | ⟨c, hv⟩
      · rw [hv] at h ⊢
        obtain rfl : b = false := by cases fuel <;> (cases h; rfl)
        exact .no (at₂ 6) (fun E _ => rfl) (.ret (at₂ 10) (fun E _ => rfl) ⟨rfl, adds⟩)
      · rw [hv] at h ⊢
        obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := by cases fuel with
          | zero => cases h
          | succ n => exact ⟨n, rfl⟩
        have h' := answers_keeps keeps _ _ h
        have method : hasOrdinary σ₁ c n%"HasProperty" = true := by
          have h := h'
          unfold answersTo at h
          split at h
          · next hm => rw [Bool.and_eq_true] at hm; exact hm.1
          · cases h
        refine .yes (at₂ 6) (fun E _ => rfl) (.internal (at₂ 7) (vs := [k.val]) (fun E _ => args_var rfl (args_var rfl rfl)) rfl (ordinary_is has.writing.objects method rfl) (asks_property (fuel + 1) c h')
          fun x σ₂ ⟨e, adds₂⟩ => ?_)
        subst e
        exact .unwrap (at₂ 8) rfl (.ret (at₂ 9) (fun E _ => rfl) ⟨rfl, adds.trans adds₂⟩)
    | some p =>
      rw [hp] at h hx
      obtain ⟨adds, d, rfl, hd⟩ := hx
      cases h
      exact .unwrap (at₂ 1) rfl (.yes (at₂ 2) (fun E _ => rfl) (.ret (at₂ 3) (fun E _ => rfl) ⟨rfl, adds⟩))

/-- HasProperty itself (§7.3.11). -/
theorem has_property {k : Key M.toSorts} {b : Bool} {fuel : Nat} {o : Ref} (h : answersTo σ k fuel (.obj o) = some b) :
    EndsIn P H cx ag σ n%"HasProperty" [.obj o, k.val] fun x σ' => x = .normal (.bool b) ∧ Adds σ σ' := by
  have at_ := has.fetch (a := n%"HasProperty") (by decide)
  have method : hasOrdinary σ o n%"HasProperty" = true := by
    cases fuel with
    | zero => cases h
    | succ n =>
      unfold answersTo at h
      split at h
      · next hm => rw [Bool.and_eq_true] at hm; exact hm.1
      · cases h
  refine ⟨_, has.steps n%"HasProperty" (by decide), rfl, rfl, .internal (at_ 0) (vs := [k.val]) (fun E _ => args_var rfl (args_var rfl rfl)) rfl (ordinary_is has.writing.objects method rfl) (asks_property has fuel o h)
    fun x σ₁ ⟨e, adds⟩ => ?_⟩
  subst e
  exact .unwrap (at_ 1) rfl (.ret (at_ 2) (fun E _ => rfl) ⟨rfl, adds⟩)

end

end Facts.Looking
