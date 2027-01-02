import Facts.Own
import Facts.Wrote

/-!
# Writing a property of an object

`o[k] = v` comes to `o.[[Set]](k, v, o)` (§10.1.9). Here this is run for an object with the ordinary internal methods, whatever properties it has, and for every String or Symbol `k`, also one that nobody knows.
One property is written, and everything else is as it was (spec 025 FR5).

A property that an object above has can keep this one from being written: an accessor takes the value, and one that can't be written refuses it. So what is asked of the objects above is that they have neither for
this key (`isFreeAbove`). Of the objects that a script makes with `{}` the key `"__proto__"` is such a one, and no other (`free_above`).

lean-web has the same theorems for a program that also has GetValue and PutValue as in ES2026 (`EcmaEngine.ShortcutCorrect.Properties`). The pages change these two. The first ones here are theirs, for programs
that only have the algorithms in `writing`.
-/

namespace Facts.Setting

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties Facts.Own
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_record evalAll_two evalAll_cons eval_var test_is test_not test_and evalArgs_one)

/-- The algorithms that write a property of an ordinary object. -/
def writing : List AlgId := owning ++ [n%"ordinary object.[[Set]]", n%"OrdinarySet", n%"OrdinarySetWithOwnDescriptor", n%"ordinary object.[[GetPrototypeOf]]", n%"OrdinaryGetPrototypeOf", n%"IsDataDescriptor",
  n%"IsAccessorDescriptor", n%"IsGenericDescriptor", n%"CreateDataProperty", n%"ordinary object.[[DefineOwnProperty]]", n%"OrdinaryDefineOwnProperty", n%"IsExtensible", n%"ordinary object.[[IsExtensible]]",
  n%"OrdinaryIsExtensible", n%"ValidateAndApplyPropertyDescriptor"]

/-- A program has them as ES2026 has them, and its ordinary objects have the internal methods of ES2026. -/
structure HasWriting (P : Machine.Program) : Prop where
  steps : ∀ a ∈ writing, P.def? a = (Es2026.def? a).map Def.plain
  objects : P.objects.find? n%"ordinary object" = Es2026.objects.find? n%"ordinary object"

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ₂ σ' σ'' : M.Store} {K : List (Frame M.toSorts) → Prop}

theorem HasWriting.fetch (has : HasWriting P) {a : AlgId} (ha : a ∈ writing) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

theorem HasWriting.owning (has : HasWriting P) : HasOwning P := ⟨fun a ha => has.steps a (List.mem_append_left _ ha), has.objects⟩

/-- A Property Descriptor that says all of a data property. -/
theorem full_of {d : Ref} {v : LanguageValue M.toSorts} {w e c : Bool} (h : Describes σ σ' d (.data v w e c)) : IsFull σ' d v w e c := isFull_of h.kind h.fields

section
variable (has : HasWriting P)
include has

/-- §6.2.6.1 and §6.2.6.2, of the Property Descriptor of a data property. -/
theorem not_accessor {d : Ref} {v : LanguageValue M.toSorts} (h : IsData σ d v) : EndsIn P H cx ag σ n%"IsAccessorDescriptor" [.record d] fun w σ' => w = .bool false ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsAccessorDescriptor") (by decide)
  exact ⟨_, has.steps n%"IsAccessorDescriptor" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_hasnt rfl h.get h.asked) (.no (at_ 2) (fun E _ => test_hasnt rfl h.set h.asked)
    (.ret (at_ 4) (fun E _ => rfl) ⟨rfl, rfl⟩))⟩

theorem is_data {d : Ref} {v : LanguageValue M.toSorts} (h : IsData σ d v) : EndsIn P H cx ag σ n%"IsDataDescriptor" [.record d] fun w σ' => w = .bool true ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsDataDescriptor") (by decide)
  exact ⟨_, has.steps n%"IsDataDescriptor" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => test_has rfl h.value (value_there v)) (.ret (at_ 1) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩

theorem not_generic {d : Ref} {v : LanguageValue M.toSorts} (h : IsData σ d v) : EndsIn P H cx ag σ n%"IsGenericDescriptor" [.record d] fun w σ' => w = .bool false ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsGenericDescriptor") (by decide)
  refine ⟨_, has.steps n%"IsGenericDescriptor" (by decide), rfl, rfl, .gives (at_ 0) (fun E _ => rfl) (not_accessor has h) fun w σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .no (at_ 1) (fun E _ => rfl) (.gives (at_ 3) (fun E _ => rfl) (is_data has h) fun w σ₁ ⟨e, k⟩ => ?_)
  subst e; subst k
  exact .yes (at_ 4) (fun E _ => rfl) (.ret (at_ 5) (fun E _ => rfl) ⟨rfl, rfl⟩)

/-- §7.2.5, §10.1.3 -/
theorem is_extensible {o : Ref} {b : Bool} (h : IsPlain σ o b) : EndsIn P H cx ag σ n%"IsExtensible" [.obj o] fun v σ' => v = .normal (.bool b) ∧ σ' = σ := by
  have at₁ := has.fetch (a := n%"IsExtensible") (by decide)
  have at₂ := has.fetch (a := n%"ordinary object.[[IsExtensible]]") (by decide)
  have at₃ := has.fetch (a := n%"OrdinaryIsExtensible") (by decide)
  have slot : EndsIn P H cx ag σ n%"OrdinaryIsExtensible" [.obj o] fun v σ' => v = .bool b ∧ σ' = σ :=
    ⟨_, has.steps n%"OrdinaryIsExtensible" (by decide), rfl, rfl, .ret (at₃ 0) (fun E _ => eval_slot rfl h.slot nofun) ⟨rfl, rfl⟩⟩
  have method : EndsIn P H cx ag σ n%"ordinary object.[[IsExtensible]]" [.obj o] fun v σ' => v = .normal (.bool b) ∧ σ' = σ := by
    refine ⟨_, has.steps n%"ordinary object.[[IsExtensible]]" (by decide), rfl, rfl, .gives (at₂ 0) (fun E _ => rfl) slot fun v σ₁ ⟨e, k⟩ => ?_⟩
    subst e; subst k
    exact .ret (at₂ 1) (fun E _ => rfl) ⟨rfl, rfl⟩
  refine ⟨_, has.steps n%"IsExtensible" (by decide), rfl, rfl, .internal (at₁ 0) (fun E _ => rfl) rfl (ordinary_is has.objects h.asks rfl) method fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  exact .unwrap (at₁ 1) rfl (.ret (at₁ 2) (fun E _ => rfl) ⟨rfl, rfl⟩)

/-- ValidateAndApplyPropertyDescriptor (§10.1.6.3) for a new property. -/
theorem applied_new {o : Ref} {k : Key M.toSorts} {d : Ref} {v : LanguageValue M.toSorts} {w e c : Bool} (hd : IsFull σ d v w e c) :
    EndsIn P H cx ag σ n%"ValidateAndApplyPropertyDescriptor" [.obj o, k.val, .bool true, .record d, .undefined] fun x σ' => x = .bool true ∧ σ' = M.setProp σ o k (.data v w e c) := by
  have at_ := has.fetch (a := n%"ValidateAndApplyPropertyDescriptor") (by decide)
  refine ⟨_, has.steps n%"ValidateAndApplyPropertyDescriptor" (by decide), rfl, rfl, .assert (at_ 0) (fun E _ => test_isA (eval_var rfl (key_there k)) (by cases k <;> rfl)) ?_⟩
  refine .yes (at_ 1) (fun E _ => rfl) (.no (at_ 2) (fun E _ => rfl) (.no (at_ 4) (fun E _ => rfl) (.gives (at_ 6) (vs := [.record d]) (fun E _ => rfl) (not_accessor has hd.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_)))
  subst e; subst k'
  refine .no (at_ 7) (fun E _ => rfl) (.act (at_ 10) (vs := [k.val, .obj o, .record d]) (fun E _ => rfl) (fun E _ => ?_) (.ret (at_ 11) (fun E _ => rfl) ⟨rfl, rfl⟩))
  show (match k.val.key?, Act.fieldOr σ₁ d n%"Value" .undefined with | some k, some v => Acted.ok (M.setProp σ₁ o k _) cx | some _, none => _ | none, _ => _) = _
  rw [key_key, fieldOr_is hd.value]
  unfold Act.flag
  rw [hd.writable, hd.enumerable, hd.configurable]

/-- The same, when the property is writable and gets another value. -/
theorem applied_old {o : Ref} {k : Key M.toSorts} {d d₀ : Ref} {v v₀ : LanguageValue M.toSorts} {b e c : Bool} (h : M.prop σ o k = some (.data v₀ true e c)) (hd : IsChange σ d v e c)
    (h₀ : IsFull σ d₀ v₀ true e c) : EndsIn P H cx ag σ n%"ValidateAndApplyPropertyDescriptor" [.obj o, k.val, .bool b, .record d, .record d₀] fun x σ' =>
      x = .bool true ∧ σ' = M.setProp σ o k (.data v true e c) := by
  have at_ := has.fetch (a := n%"ValidateAndApplyPropertyDescriptor") (by decide)
  -- from step 5 on
  have last {L : Locals M} (hs : L.size = 13) (h0 : local? L 0 = .obj o) (h1 : local? L 1 = k.val) (h3 : local? L 3 = .record d) (h4 : local? L 4 = .record d₀) :
      Ends P H cx ag anywhere σ n%"ValidateAndApplyPropertyDescriptor" 44 L fun x σ' => x = .bool true ∧ σ' = M.setProp σ o k (.data v true e c) := by
    refine .yes (at_ 44) (fun E _ => test_not (b := false) (test_is (v := .obj o) (w := .undefined) (eval_var h0 nofun) rfl)) (.gives (at_ 45) (vs := [.record d₀]) (fun E _ => ?_) (is_data has h₀.toIsData)
      fun x σ₁ ⟨e, k'⟩ => ?_)
    · show prependTo (local? L 4) (.ok [] σ) = _; rw [h4]; rfl
    subst e; subst k'
    refine .yes (at_ 46) (fun E _ => Dates.test_bool (b := true) (local?_same _ (by rw [hs]; decide))) (.gives (at_ 47) (vs := [.record d]) (fun E _ => ?_) (not_accessor has hd.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_)
    · show prependTo (local? _ 3) (.ok [] σ₁) = _; rw [local?_apart _ (by decide), h3]; rfl
    subst e; subst k'
    refine .no (at_ 48) (fun E _ => Dates.test_bool (b := false) (local?_same _ (by rw [size_setLocal, hs]; decide))) (.eval (at_ 51) (v := .bool false) (fun E _ => rfl) (.jump (at_ 52)
      (.no (at_ 54) (fun E _ => Dates.test_bool (b := false) (local?_same _ (by rw [size_setLocal, size_setLocal, hs]; decide))) (.gives (at_ 65) (vs := [.record d₀]) (fun E _ => ?_)
        (not_accessor has h₀.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_))))
    · show prependTo (local? _ 4) (.ok [] σ₁) = _; rw [local?_apart _ (by decide), local?_apart _ (by decide), local?_apart _ (by decide), h4]; rfl
    subst e; subst k'
    refine .no (at_ 66) (fun E _ => Dates.test_bool (b := false) (local?_same _ (by simp only [size_setLocal, hs]; decide))) (.eval (at_ 73) (v := .bool false) (fun E _ => rfl)
      (.no (at_ 74) (fun E _ => Dates.test_bool (b := false) (local?_same _ (by simp only [size_setLocal, hs]; decide))) (.act (at_ 85) (vs := [k.val, .obj o, .record d]) (fun E _ => ?_) (fun E _ => ?_)
        (.ret (at_ 86) (fun E _ => rfl) ⟨rfl, rfl⟩))))
    · show prependTo (local? _ 1) (prependTo (local? _ 0) (prependTo (local? _ 3) (.ok [] σ₁))) = _
      simp only [local?_apart _ (show (12 : Nat) ≠ 1 by decide), local?_apart _ (show (10 : Nat) ≠ 1 by decide), local?_apart _ (show (9 : Nat) ≠ 1 by decide), local?_apart _ (show (8 : Nat) ≠ 1 by decide),
        local?_apart _ (show (7 : Nat) ≠ 1 by decide), local?_apart _ (show (12 : Nat) ≠ 0 by decide), local?_apart _ (show (10 : Nat) ≠ 0 by decide), local?_apart _ (show (9 : Nat) ≠ 0 by decide),
        local?_apart _ (show (8 : Nat) ≠ 0 by decide), local?_apart _ (show (7 : Nat) ≠ 0 by decide), local?_apart _ (show (12 : Nat) ≠ 3 by decide), local?_apart _ (show (10 : Nat) ≠ 3 by decide),
        local?_apart _ (show (9 : Nat) ≠ 3 by decide), local?_apart _ (show (8 : Nat) ≠ 3 by decide), local?_apart _ (show (7 : Nat) ≠ 3 by decide), h0, h1, h3]
      rfl
    · show (match k.val.key? with | some k => (match M.prop σ₁ o k with | some p => (match Act.written σ₁ d p with | some p => Acted.ok (M.setProp σ₁ o k p) cx | none => _) | none => _) | none => _) = _
      rw [key_key]
      simp only [h, written_is hd]
  refine ⟨_, has.steps n%"ValidateAndApplyPropertyDescriptor" (by decide), rfl, rfl, .assert (at_ 0) (fun E _ => test_isA (eval_var rfl (key_there k)) (by cases k <;> rfl)) ?_⟩
  refine .no (at_ 1) (fun E _ => rfl) (.assert (at_ 12) (fun E _ => test_pred (vs := [.record d₀]) rfl ?_) (.no (at_ 13) (fun E _ => test_pred (vs := [.record d]) rfl ?_) ?_))
  · show Except.ok (isFullyPopulated σ d₀) = _
    unfold isFullyPopulated
    simp only [h₀.enumerable, h₀.configurable, h₀.value, h₀.writable]
    have := h₀.value ▸ value_there v₀
    have there : Machine.isThere v₀.val = true := by
      have := v₀.isLanguageValue
      cases hv : v₀.val <;> first | rfl | (rw [hv] at this; cases this)
    rw [there]; simp [Machine.isThere]
  · show (Prim.allFieldsOf σ d).map (·.isEmpty) = _
    unfold Prim.allFieldsOf
    rw [hd.asked]
    show Except.ok (M.fields σ d).isEmpty = _
    cases hf : M.fields σ d with
    | nil => exact absurd (by rw [← hd.value, M.laws.fields_eq, hf]; rfl) (value_there v)
    | cons f fs => rfl
  refine .branch (at_ 15) (fun E _ => test_flag (b := c) (c := false) rfl h₀.configurable) (fun hc => ?_) fun _ => last rfl rfl rfl rfl rfl
  obtain rfl : c = false := by cases c <;> first | rfl | cases hc
  refine .no (at_ 16) (fun E _ => ?_) (.no (at_ 18) (fun E _ => ?_) (.gives (at_ 20) (vs := [.record d]) (fun E _ => rfl) (not_generic has hd.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_))
  · rcases hd.configurable with hc | hc
    · exact test_and (b := false) (b' := false) (test_hasnt rfl hc hd.asked) nofun fun _ => rfl
    · exact test_and (b := true) (b' := false) (test_has rfl hc nofun) (fun _ => test_flag (b := false) (c := true) rfl hc) nofun
  · rcases hd.enumerable with he | he
    · exact test_and (b := false) (b' := false) (test_hasnt rfl he hd.asked) nofun fun _ => rfl
    · refine test_and (b := true) (b' := false) (test_has rfl he nofun) (fun _ => test_not (b := true) ?_) nofun
      refine (test_is (v := .bool e) (w := .bool e) (eval_field rfl he nofun) (eval_field rfl h₀.enumerable nofun)).trans ?_
      cases e <;> rfl
  subst e; subst k'
  refine .yes (at_ 21) (fun E _ => rfl) (.gives (at_ 22) (vs := [.record d]) (fun E _ => rfl) (not_accessor has hd.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_)
  subst e; subst k'
  refine .gives (at_ 23) (vs := [.record d₀]) (fun E _ => rfl) (not_accessor has h₀.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_
  subst e; subst k'
  refine .no (at_ 24) (fun E _ => rfl) (.eval (at_ 27) (v := .bool false) (fun E _ => rfl) (.jump (at_ 28) (.no (at_ 30) (fun E _ => rfl) (.gives (at_ 32) (vs := [.record d₀]) (fun E _ => rfl)
    (not_accessor has h₀.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_))))
  subst e; subst k'
  exact .no (at_ 33) (fun E _ => rfl) (.no (at_ 39) (fun E _ => test_flag (b := true) (c := false) rfl h₀.writable) (last rfl rfl rfl rfl rfl))

/-- OrdinaryDefineOwnProperty (§10.1.6.1): the object has the property that the Property Descriptor makes, and nothing else has changed. -/
theorem defined {o : Ref} {k : Key M.toSorts} {d : Ref} {b : Bool} {p : Property M.toSorts} (plain : IsPlain σ o b) (h : Makes σ o k d b p) :
    EndsIn P H cx ag σ n%"OrdinaryDefineOwnProperty" [.obj o, k.val, .record d] fun x σ' => x = .normal (.bool true) ∧ Wrote [.prop o k p] σ σ' := by
  have at_ := has.fetch (a := n%"OrdinaryDefineOwnProperty") (by decide)
  refine ⟨_, has.steps n%"OrdinaryDefineOwnProperty" (by decide), rfl, rfl, .internal (at_ 0) (vs := [k.val]) (fun E _ => rfl) rfl (ordinary_is has.objects plain.get rfl)
    (own has.owning (there_of_kind plain.kind)) fun x σ₁ hx => ?_⟩
  cases h with
  | new hx' h hd =>
    subst hx'
    rw [h] at hx
    obtain ⟨adds, rfl⟩ := hx
    refine .unwrap (at_ 1) rfl (.gives (at_ 2) (vs := [.obj o]) (fun E _ => rfl) (is_extensible has (plain.keeps adds.keeps)) fun x σ₂ ⟨e, k'⟩ => ?_)
    subst e; subst k'
    refine .unwrap (at_ 3) rfl (.gives (at_ 4) (vs := [.obj o, k.val, .bool true, .record d, .undefined]) (fun E _ => rfl) (applied_new has (hd.keeps adds.keeps)) fun x σ₁ ⟨e, k'⟩ => ?_)
    subst e; subst k'
    exact .ret (at_ 5) (fun E _ => rfl) ⟨rfl, .one adds (.prop ..) plain.kind⟩
  | old h hd =>
    rw [h] at hx
    obtain ⟨adds, d₀, rfl, h₀⟩ := hx
    refine .unwrap (at_ 1) rfl (.gives (at_ 2) (vs := [.obj o]) (fun E _ => rfl) (is_extensible has (plain.keeps adds.keeps)) fun x σ₂ ⟨e, k'⟩ => ?_)
    subst e; subst k'
    refine .unwrap (at_ 3) rfl (.gives (at_ 4) (vs := [.obj o, k.val, .bool b, .record d, .record d₀]) (fun E _ => rfl)
      (applied_old has ((kept_prop adds.keeps (there_of_kind plain.kind) k).trans h) (hd.keeps adds.keeps) (full_of h₀)) fun x σ₂ ⟨e, k'⟩ => ?_)
    subst e; subst k'
    exact .ret (at_ 5) (fun E _ => rfl) ⟨rfl, .one adds (.prop ..) plain.kind⟩

/-- [[DefineOwnProperty]] of an ordinary object (§10.1.6). -/
theorem defines {o : Ref} {k : Key M.toSorts} {d : Ref} {b : Bool} {p : Property M.toSorts} (plain : IsPlain σ o b) (h : Makes σ o k d b p) :
    EndsIn P H cx ag σ n%"ordinary object.[[DefineOwnProperty]]" [.obj o, k.val, .record d] fun x σ' => x = .normal (.bool true) ∧ Wrote [.prop o k p] σ σ' := by
  have at_ := has.fetch (a := n%"ordinary object.[[DefineOwnProperty]]") (by decide)
  refine ⟨_, has.steps n%"ordinary object.[[DefineOwnProperty]]" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.obj o, k.val, .record d]) (fun E _ => rfl) (defined has plain h) fun x σ₁ ⟨e, hk⟩ => ?_⟩
  subst e
  exact .unwrap (at_ 1) rfl (.ret (at_ 2) (fun E _ => rfl) ⟨rfl, hk⟩)

omit has in
/-- What the [[DefineOwnProperty]] of an object does for the property `p`: with any Property Descriptor that makes this property, and from any store that only got more, it returns *true* and makes the changes `ws`. An
ordinary object has the property then, and nothing else has changed (`Takes.defines`). A new element of an Array can change its length, too. An Array copies the Property Descriptor of its length (§10.4.2.4), so
no field may be in it twice. -/
def Defines (P : Machine.Program) (H : HostOps M) (σ : M.Store) (o : Ref) (k : Key M.toSorts) (b : Bool) (p : Property M.toSorts) (ws : List (Write M)) : Prop :=
  ∀ (cx : List Ref) (ag : Ref) (τ : M.Store) (d : Ref), Adds σ τ → Makes τ o k d b p → ((M.fields τ d).map (·.1)).Nodup → ∃ a, (∀ E : Env M, E.prog = P → internalMethodOf E τ o n%"DefineOwnProperty" = .alg a) ∧
    EndsIn P H cx ag τ a [.obj o, k.val, .record d] fun x σ' => x = .normal (.bool true) ∧ Wrote ws τ σ'

omit has in
theorem present_names : ∀ fs : List (Name × Value M), ((present fs).map (·.1)).Sublist (fs.map (·.1))
  | [] => .slnil
  | (f, v) :: fs => by
    unfold present
    cases v.isAbsent with
    | true => exact (present_names fs).cons _
    | false => exact (present_names fs).cons_cons _

omit has in
/-- A new Record has no field twice when it's made with none twice. -/
theorem once_made (σ : M.Store) (kind : Name) (fs : List (Name × Value M)) (once : (fs.map (·.1)).Nodup) : ((M.fields (M.alloc σ kind fs).2 (M.alloc σ kind fs).1).map (·.1)).Nodup := by
  rw [show M.fields (M.alloc σ kind fs).2 (M.alloc σ kind fs).1 = present fs from (congrArg Contents.fields (M.laws.alloc_contents σ kind fs _)).trans (congrArg Contents.fields (ite_eq_left rfl))]
  exact once.sublist (present_names fs)

omit has in
theorem Defines.after {o : Ref} {k : Key M.toSorts} {b : Bool} {p : Property M.toSorts} {ws : List (Write M)} (h : Defines P H σ o k b p ws) (adds : Adds σ σ₁) : Defines P H σ₁ o k b p ws :=
  fun cx ag τ d h' => h cx ag τ d (adds.trans h')

/-- CreateDataProperty (§7.3.5) of a property that the object hasn't yet. -/
theorem creates {o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {ws : List (Write M)} (plain : IsPlain σ o true) (defining : Defines P H σ o k true (.data v true true true) ws) (h : M.prop σ o k = none) :
    EndsIn P H cx ag σ n%"CreateDataProperty" [.obj o, k.val, v.val] fun x σ' => x = .normal (.bool true) ∧ Wrote ws σ σ' := by
  have at_ := has.fetch (a := n%"CreateDataProperty") (by decide)
  have full := made_full σ v true true true
  have adds : Adds σ (M.alloc σ n%"Property Descriptor" [(n%"Value", v.val), (n%"Writable", .bool true), (n%"Enumerable", .bool true), (n%"Configurable", .bool true)]).2 := .record .none _ _
  have hk := adds.keeps
  obtain ⟨a, method, inner⟩ := defining cx ag _ _ adds (.new rfl ((kept_prop hk plain.there k).trans h) full) (once_made _ _ _ (by simp only [List.map_cons, List.map_nil]; decide))
  refine ⟨_, has.steps n%"CreateDataProperty" (by decide), rfl, rfl, .eval (at_ 0) (fun E _ => eval_record (vs := [v.val, .bool true, .bool true, .bool true]) rfl
    (evalAll_cons (eval_var rfl (value_there v)) rfl)) (.internal (at_ 1) (vs := [k.val, _]) (fun E _ => rfl) rfl method inner fun x σ₁ ⟨e, wrote⟩ => ?_)⟩
  subst e
  exact .unwrap (at_ 2) rfl (.ret (at_ 3) (fun E _ => rfl) ⟨rfl, wrote.after_adds adds⟩)

/-! ## [[Set]] -/

omit has in
/-- What a [[Set]] that made these changes returns, and how it leaves the store. -/
def Left (σ : M.Store) (ws : List (Write M)) (x : Value M) (σ' : M.Store) : Prop := x = .normal (.bool true) ∧ Wrote ws σ σ'

omit has in
theorem Left.after {ws : List (Write M)} {x : Value M} (h : Left σ₁ ws x σ₂) (adds : Adds σ σ₁) : Left σ ws x σ₂ := ⟨h.1, h.2.after_adds adds⟩

/-- An object that a property can be written to: its internal methods are the ordinary ones. -/
structure Takes (σ : M.Store) (o : Ref) (extensible : Bool) : Prop extends IsPlain σ o extensible where
  defining : hasOrdinary σ o n%"DefineOwnProperty" = true

omit has in
theorem Takes.keeps {o : Ref} {b : Bool} (h : Takes σ o b) (hk : Keeps σ σ') : Takes σ' o b := ⟨h.toIsPlain.keeps hk, (hasOrdinary_same (kept_field hk h.there _)).trans h.defining⟩

/-- Its [[DefineOwnProperty]] writes that property, and nothing else. -/
theorem takes_defines {o : Ref} {k : Key M.toSorts} {b : Bool} {p : Property M.toSorts} (h : Takes σ o b) : Defines P H σ o k b p [.prop o k p] := fun _ _ _ _ adds makes _ =>
  have h := h.keeps adds.keeps
  ⟨_, ordinary_is has.objects h.defining rfl, defines has h.toIsPlain makes⟩

/-- OrdinarySetWithOwnDescriptor (§10.1.9.2) from its step 2 on, when the property that was found is a writable data property. -/
theorem sets_own {o : Ref} {k : Key M.toSorts} {v v₄ : LanguageValue M.toSorts} {p : Property M.toSorts} {ws : List (Write M)} {b e₄ c₄ : Bool} {d : Ref} {L : Locals M}
    (plain : IsPlain σ o b) (defining : Defines P H σ o k b p ws) (h : Sets σ o k v b p) (hd : IsFull σ d v₄ true e₄ c₄) (hs : L.size = 11) (h1 : local? L 1 = k.val) (h2 : local? L 2 = v.val)
    (h3 : local? L 3 = .obj o) (h4 : local? L 4 = .record d) : Ends P H cx ag K σ n%"OrdinarySetWithOwnDescriptor" 8 L (Left σ ws) := by
  have at_ := has.fetch (a := n%"OrdinarySetWithOwnDescriptor") (by decide)
  refine .gives (at_ 8) (vs := [.record d]) (fun E _ => args_var h4 rfl) (is_data has hd.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_
  subst e; replace k' := k'.symm; subst k'
  refine .yes (at_ 9) (fun E _ => Dates.test_bool (b := true) (by locals)) (.no (at_ 10) (fun E _ => test_flag (b := true) (c := false) (by locals) hd.writable)
    (.no (at_ 12) (fun E _ => test_not (b := true) (test_isA (eval_var (v := .obj o) (by locals) nofun) rfl)) (.internal (at_ 14) (vs := [k.val]) (fun E _ => args_var (by locals) (args_var (by locals) rfl)) rfl
      (ordinary_is has.objects plain.get rfl) (own has.owning plain.there) fun x σ₂ hx => ?_)))
  cases h with
  | new hx' h =>
    subst hx'
    rw [h] at hx
    obtain ⟨adds, rfl⟩ := hx
    have h' := (kept_prop adds.keeps plain.there k).trans h
    refine .unwrap (v := .undefined) (at_ 15) (by locals) (.yes (at_ 16) (fun E _ => test_is (v := .undefined) (w := .undefined) (eval_var (by locals) nofun) rfl) (.assert (at_ 17) (fun E _ => ?_)
      (.gives (at_ 18) (vs := [.obj o, k.val, v.val]) (fun E _ => args_var (by locals) (args_var (by locals) (args_var (by locals) rfl))) (creates has (plain.keeps adds.keeps) (defining.after adds) h') fun x σ₃ ⟨e, hk⟩ => ?_)))
    · refine test_not (b := false) (test_pred (evalAll_two (eval_var (v := .obj o) (by locals) nofun) (eval_var (v := k.val) (by locals) (key_there k))) ?_)
      show (match k.val.key? with | some k => Except.ok (M.prop σ₂ o k).isSome | none => _) = _
      rw [key_key]; show Except.ok (M.prop σ₂ o k).isSome = _; rw [h']; rfl
    subst e
    exact .unwrap (v := .bool true) (at_ 19) (by locals) (.ret (at_ 20) (fun E _ => eval_completion (by locals)) ⟨rfl, hk.after_adds adds⟩)
  | @old v₀ e c h =>
    rw [h] at hx
    obtain ⟨adds, d₆, rfl, h₆⟩ := hx
    have h₆ := full_of h₆
    refine .unwrap (v := .record d₆) (at_ 15) (by locals) (.no (at_ 16) (fun E _ => test_is (v := .record d₆) (w := .undefined) (eval_var (by locals) nofun) rfl)
      (.gives (at_ 21) (vs := [.record d₆]) (fun E _ => args_var (by locals) rfl) (not_accessor has h₆.toIsData) fun x σ₃ ⟨e', k'⟩ => ?_))
    subst e'; subst k'
    have adds₂ : Adds σ (M.alloc σ₃ n%"Property Descriptor" [(n%"Value", v.val)]).2 := .record adds _ _
    obtain ⟨a, method, inner⟩ := defining cx ag _ _ adds₂ (.old ((kept_prop adds₂.keeps plain.there k).trans h) (made_change σ₃ v e c)) (once_made _ _ _ (by simp only [List.map_cons, List.map_nil]; decide))
    refine .no (at_ 22) (fun E _ => Dates.test_bool (b := false) (by locals)) (.no (at_ 24) (fun E _ => test_flag (b := true) (c := false) (by locals) h₆.writable) (.eval (at_ 26)
      (fun E _ => eval_record (vs := [v.val]) rfl (evalAll_cons (eval_var (by locals) (value_there v)) rfl)) (.internal (at_ 27) (vs := [k.val, _]) (fun E _ => args_var (by locals) (args_var (by locals)
        (args_var (by locals) rfl))) rfl method inner fun x σ₅ ⟨e', wrote⟩ => ?_)))
    subst e'
    exact .unwrap (v := .bool true) (at_ 28) (by locals) (.ret (at_ 29) (fun E _ => eval_completion (by locals)) ⟨rfl, wrote.after_adds adds₂⟩)

/-- §10.1.1 -/
theorem prototype_of {c : Ref} {v : Value M} (h : M.field σ c n%"Prototype" = v) (hv : v = .null ∨ ∃ c', v = .obj c') :
    EndsIn P H cx ag σ n%"ordinary object.[[GetPrototypeOf]]" [.obj c] fun x σ' => x = .normal v ∧ σ' = σ := by
  have at₁ := has.fetch (a := n%"ordinary object.[[GetPrototypeOf]]") (by decide)
  have at₂ := has.fetch (a := n%"OrdinaryGetPrototypeOf") (by decide)
  refine ⟨_, has.steps n%"ordinary object.[[GetPrototypeOf]]" (by decide), rfl, rfl, .gives (at₁ 0) (vs := [.obj c]) (Q₁ := fun x σ' => x = v ∧ σ' = σ) (fun E _ => rfl)
    ⟨_, has.steps n%"OrdinaryGetPrototypeOf" (by decide), rfl, rfl, .ret (at₂ 0) (fun E _ => eval_slot rfl h (by rcases hv with rfl | ⟨_, rfl⟩ <;> nofun)) ⟨rfl, rfl⟩⟩ fun x σ₁ ⟨e, k'⟩ => ?_⟩
  subst e; subst k'
  exact .ret (at₁ 1) (fun E _ => by rcases hv with rfl | ⟨_, rfl⟩ <;> rfl) ⟨rfl, rfl⟩

/-- spec 025 FR5 (§10.1.9): **`c.[[Set]](k, v, o)` makes the changes that the [[DefineOwnProperty]] of `o` makes for one property, and everything else is as it was**, for every String and Symbol `k`, whatever
properties the two objects have. `p` is the property that `o` has after that: the one that was there with this value, or a new one (`Sets`). From `c` on up nothing keeps it from being written (`isFreeAbove`). For an
ordinary object `o` it's one change, `.prop o k p` (`takes_defines`). -/
theorem sets {o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {p : Property M.toSorts} {b : Bool} {ws : List (Write M)} :
    ∀ (fuel : Nat) {σ : M.Store} (c : Ref), IsPlain σ o b → Defines P H σ o k b p ws → Sets σ o k v b p → isFreeAbove σ k fuel (.obj c) = true →
      EndsIn P H cx ag σ n%"ordinary object.[[Set]]" [.obj c, k.val, v.val, .obj o] (Left σ ws)
  | 0, _, _, _, _, _, hf => by unfold isFreeAbove at hf; cases hf
  | fuel + 1, σ, c, plain, defining, h, hf => by
    have at₁ := has.fetch (a := n%"ordinary object.[[Set]]") (by decide)
    have at₂ := has.fetch (a := n%"OrdinarySet") (by decide)
    have at₃ := has.fetch (a := n%"OrdinarySetWithOwnDescriptor") (by decide)
    have there := there_of_free hf
    unfold isFreeAbove at hf
    split at hf
    case h_2 => cases hf
    next hm =>
    rw [Bool.and_eq_true] at hm
    refine ⟨_, has.steps n%"ordinary object.[[Set]]" (by decide), rfl, rfl, .gives (at₁ 0) (vs := [.obj c, k.val, v.val, .obj o]) (Q₁ := Left σ ws) (fun E _ => rfl) ?_
      fun x σ₁ ⟨e, hk⟩ => ?_⟩
    case refine_2 => subst e; exact .unwrap (at₁ 1) rfl (.ret (at₁ 2) (fun E _ => rfl) ⟨rfl, hk⟩)
    refine ⟨_, has.steps n%"OrdinarySet" (by decide), rfl, rfl, .internal (at₂ 0) (vs := [k.val]) (fun E _ => rfl) rfl (ordinary_is has.objects hm.2 rfl) (own has.owning there) fun x σ₁ hx => ?_⟩
    split at hf
    · next v₄ w₄ e₄ c₄ hp =>
      obtain rfl : w₄ = true := hf
      rw [hp] at hx
      obtain ⟨adds, d, rfl, hd⟩ := hx
      refine .unwrap (at₂ 1) rfl (.gives (at₂ 2) (vs := [.obj c, k.val, v.val, .obj o, .record d]) (Q₁ := Left σ ws) (fun E _ => rfl)
        ⟨_, has.steps n%"OrdinarySetWithOwnDescriptor" (by decide), rfl, rfl, .no (at₃ 0) (fun E _ => rfl) (.imp (sets_own has (plain.keeps adds.keeps) (defining.after adds) (h.alike plain.there (alike_of_keeps adds.keeps))
          (full_of hd) rfl rfl rfl rfl rfl) fun x σ₂ left => left.after adds)⟩ fun x σ₂ ⟨e, hk₂⟩ => ?_)
      subst e
      exact .unwrap (at₂ 3) rfl (.ret (at₂ 4) (fun E _ => rfl) ⟨rfl, hk₂⟩)
    · cases hf
    · next hp =>
      split at hf
      case h_2 => cases hf
      next hg =>
      rw [hp] at hx
      obtain ⟨adds, rfl⟩ := hx
      have h' := h.alike plain.there (alike_of_keeps adds.keeps)
      have hg' : hasOrdinary σ₁ c n%"GetPrototypeOf" = true := (hasOrdinary_same (kept_field adds.keeps there _)).trans hg
      have same : M.field σ₁ c n%"Prototype" = M.field σ c n%"Prototype" := kept_field adds.keeps there _
      have proto : M.field σ c n%"Prototype" = .null ∨ ∃ c', M.field σ c n%"Prototype" = .obj c' := by
        cases hv : M.field σ c n%"Prototype" with
        | null => exact .inl rfl
        | obj c' => exact .inr ⟨c', rfl⟩
        | _ => rw [hv] at hf; cases fuel <;> (unfold isFreeAbove at hf; cases hf)
      refine .unwrap (at₂ 1) rfl (.gives (at₂ 2) (vs := [.obj c, k.val, v.val, .obj o, .undefined]) (Q₁ := Left σ ws) (fun E _ => rfl)
        ⟨_, has.steps n%"OrdinarySetWithOwnDescriptor" (by decide), rfl, rfl, .yes (at₃ 0) (fun E _ => rfl) (.internal (at₃ 1) (vs := []) (fun E _ => rfl) rfl (ordinary_is has.objects hg' rfl)
          (prototype_of has same proto) fun x σ₂ ⟨e, k'⟩ => ?_)⟩ fun x σ₂ ⟨e, hk₂⟩ => ?_)
      case refine_2 => subst e; exact .unwrap (at₂ 3) rfl (.ret (at₂ 4) (fun E _ => rfl) ⟨rfl, hk₂⟩)
      subst e; replace k' := k'.symm; subst k'
      refine .unwrap (at₃ 2) rfl ?_
      rcases proto with hv | ⟨c', hv⟩
      · rw [hv]
        have adds₂ : Adds σ (M.alloc σ₁ n%"Property Descriptor" [(n%"Value", (LanguageValue.undefined : LanguageValue M.toSorts).val), (n%"Writable", .bool true), (n%"Enumerable", .bool true),
          (n%"Configurable", .bool true)]).2 := .record adds _ _
        refine .no (at₃ 3) (fun E _ => rfl) (.eval (at₃ 7) (fun E _ => eval_record (vs := [.undefined, .bool true, .bool true, .bool true]) rfl rfl) (.imp (sets_own has (plain.keeps adds₂.keeps) (defining.after adds₂)
          (h.alike plain.there (alike_of_keeps adds₂.keeps)) (made_full σ₁ .undefined true true true) rfl rfl rfl rfl rfl) fun x σ₂ left => left.after adds₂))
      · rw [hv] at hf ⊢
        obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := by cases fuel with
          | zero => unfold isFreeAbove at hf; cases hf
          | succ n => exact ⟨n, rfl⟩
        have hf' : isFreeAbove σ₁ k (fuel + 1) (.obj c') = true := isFreeAbove_alike (alike_of_keeps adds.keeps) _ _ hf
        have method : hasOrdinary σ₁ c' n%"Set" = true := by
          have hf := hf'
          unfold isFreeAbove at hf
          split at hf
          · next hm => rw [Bool.and_eq_true] at hm; exact hm.1
          · cases hf
        refine .yes (at₃ 3) (fun E _ => rfl) (.internal (at₃ 4) (vs := [k.val, v.val, .obj o]) (fun E _ => rfl) rfl (ordinary_is has.objects method rfl) (sets (fuel + 1) c' (plain.keeps adds.keeps) (defining.after adds) h' hf')
          fun x σ₃ left => ?_)
        obtain ⟨rfl, hk₃⟩ := left.after adds
        exact .unwrap (at₃ 5) rfl (.ret (at₃ 6) (fun E _ => rfl) ⟨rfl, hk₃⟩)

end

end Facts.Setting
