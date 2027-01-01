import Ecma.Machine.Shortcut
import Facts.Memory.Acts

/-!
# Answers without the steps go no further either

`answer_goes`: what a shortcut answers, and the store after it, have only what the steps would get to (spec 026 FR2).
-/

namespace Facts.Memory.Reach

open Ecma Ecma.Machine

variable {M : Model} {G : Reach M} {σ τ : M.Store}

/-- An answer, if there is one, and the store after it. -/
def Answers (G : Reach M) (σ : M.Store) (r : Option (Value M) × M.Store) : Prop := G.Good r.2 ∧ G.Later σ r.2 ∧ ∀ v, r.1 = some v → G.In r.2 v

theorem Answers.none (hσ : G.Good σ) : G.Answers σ (none, σ) := ⟨hσ, .refl σ, fun _ h => nomatch h⟩

theorem Answers.same {v : Value M} (hσ : G.Good σ) (hv : G.In σ v) : G.Answers σ (some v, σ) := ⟨hσ, .refl σ, fun _ h => by cases h; exact hv⟩

theorem Answers.goes {v : Value M} (h : G.Goes σ τ) (hv : G.In τ v) : G.Answers σ (some v, τ) := ⟨h.1, h.2, fun _ h => by cases h; exact hv⟩

theorem normal_in {v : Value M} (h : G.In σ v) : G.In σ (Val.normal v) := by
  unfold Val.normal; rw [in_completion]; exact ⟨h, by rw [in_enum]; trivial⟩

theorem unused_in : G.In σ (Val.normal (.enum n%"unused") : Value M) := normal_in (by rw [in_enum]; trivial)

/-! ## Variables -/

theorem environmentOf_has {name : M.Str} (hσ : G.Good σ) : ∀ {fuel : Nat} {env : Value M} {r : Ref}, G.In σ env → environmentOf σ name fuel env = some r → G.Has σ r
  | 0, _, _, _, h => by unfold environmentOf at h; cases h
  | fuel + 1, env, r, he, h => by
    cases env with
    | record r' =>
      rw [in_record] at he
      unfold environmentOf at h
      split at h
      · split at h
        · cases h; exact he
        · exact environmentOf_has hσ (field_in hσ he) h
      · cases h
    | _ => cases h

theorem newReference_goes {env : Value M} {name : M.Str} {strict : Bool} (hσ : G.Good σ) (he : G.In σ env) : G.Answers σ (newReference σ env name strict) := by
  unfold newReference
  split
  · next r h =>
    have hr := environmentOf_has hσ he h
    have h₁ := alloc_goes (G := G) (k := n%"Reference Record") (fs := referenceTo r name strict) hσ (by
      unfold referenceTo
      simp only [in_cons, in_field, in_record, in_str, in_bool, in_enum, in_nil, and_true]
      exact hr)
    exact .goes h₁.1 (normal_in (by rw [in_record]; exact h₁.2))
  · exact .none hσ

theorem variableOf_has {ref env : Ref} {n : M.Str} {b : Binding M.toSorts} (hσ : G.Good σ) (hr : G.Has σ ref) (h : variableOf σ ref = some (env, n, b)) : G.Has σ env ∧ G.In σ b := by
  unfold variableOf at h
  split at h
  · next hb _ _ =>
    have he := field_in (f := n%"Base") hσ hr
    rw [hb, in_record] at he
    split at h
    · next hb => cases h; exact ⟨he, binding_in hσ he hb⟩
    · cases h
  · cases h

/-! ## Properties -/

theorem keyOfValue_in {v : Value M} {k : Key M.toSorts} {b : Bool} (hv : G.In σ v) (h : Machine.keyOf v = some (k, b)) : G.In σ k := by
  unfold Machine.keyOf at h
  split at h
  · split at h
    · cases h; rw [in_key]; exact in_str.mpr trivial
    · cases h
  · split at h
    · next hk => cases h; exact Reach.key_in hv hk
    · cases h

theorem propertySet_in {o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {p : Ecma.Property M.toSorts} (hv : G.In σ v) (h : propertySet σ o k v = some p) : G.In σ p := by
  unfold propertySet at h
  split at h
  · split at h
    · cases h; rw [in_data]; exact hv
    · cases h
    · split at h
      · cases h; rw [in_data]; exact hv
      · cases h
  · cases h

theorem grown_in {index : Math} {length : M.Number} {w e : Bool} {p : Ecma.Property M.toSorts} (h : grown index length w e = some (some p)) : G.In σ p := by
  unfold grown at h
  split at h
  · cases h
  · cases h; rw [in_data]; exact in_num.mpr trivial
  · cases h

theorem lengthWith_in {index : Math} {q p : Ecma.Property M.toSorts} (h : lengthWith index q = some (some p)) : G.In σ p := by
  unfold lengthWith at h
  split at h
  · split at h
    · exact grown_in h
    · cases h
  · cases h

theorem lengthSet_in {P : Program} {o : Ref} {k : Key M.toSorts} {p : Ecma.Property M.toSorts} (h : lengthSet P σ o k = some (some p)) : G.In σ p := by
  unfold lengthSet at h
  split at h
  · cases h
  · split at h
    · unfold lengthAt at h
      split at h
      · cases h
      · cases h
      · split at h
        · exact lengthWith_in h
        · cases h
    · cases h
    · cases h
  · cases h

theorem writeBoth_goes {o : Ref} {k : Key M.toSorts} {p : Ecma.Property M.toSorts} {length : Option (Ecma.Property M.toSorts)} (hσ : G.Good σ) (ho : G.Has σ o) (hk : G.In σ k) (hp : G.In σ p)
    (hl : ∀ q, length = some q → G.In σ q) : G.Goes σ (writeBoth σ o k p length) := by
  have h₁ := setProp_goes hσ ho hk hp
  cases length with
  | none => exact h₁
  | some q =>
    have h₂ := setProp_goes (k := lengthKey (M := M)) h₁.1 (h₁.2.has ho) (by rw [in_key]; exact in_str.mpr trivial) (h₁.2.in (hl q rfl))
    exact ⟨h₂.1, h₁.2.trans h₂.2⟩

theorem propertyPut_in {P : Program} {ref o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {isNew : Bool} {p : Ecma.Property M.toSorts} {length : Option (Ecma.Property M.toSorts)}
    (hσ : G.Good σ) (hr : G.Has σ ref) (hv : G.In σ v) (h : propertyPut P σ ref v = some (o, k, isNew, p, length)) :
    G.Has σ o ∧ G.In σ k ∧ G.In σ p ∧ ∀ q, length = some q → G.In σ q := by
  unfold propertyPut at h
  split at h
  · next hb hk _ =>
    have ho := field_in (f := n%"Base") hσ hr
    rw [hb, in_obj] at ho
    split at h
    · split at h
      · next hp hl =>
        cases h
        exact ⟨ho, keyOfValue_in (field_in hσ hr) hk, propertySet_in hv hp, fun q hq => by rw [hq] at hl; exact lengthSet_in hl⟩
      · cases h
    · cases h
  · cases h

theorem keepKey_goes {ref : Ref} {k : Key M.toSorts} {b : Bool} (hσ : G.Good σ) (hr : G.Has σ ref) (hk : G.In σ k) : G.Goes σ (keepKey σ ref k b) := by
  cases b with
  | true => exact setField_goes hσ hr hk
  | false => exact ⟨hσ, .refl σ⟩

/-! ## The turns of a loop -/

theorem numbersLess_in {x y : M.Number} : G.In σ (numbersLess x y) := by
  unfold numbersLess; split
  · rw [in_undefined]; trivial
  · rw [in_bool]; trivial

theorem valuesIn_in {r : Ref} (hσ : G.Good σ) (hr : G.Has σ r) : ∀ {ns : List (Value M)} {bs : List (M.Str × LanguageValue M.toSorts)}, valuesIn σ r ns = some bs → ∀ b ∈ bs, G.In σ b.2
  | [], bs, h, b, hb => by unfold valuesIn at h; cases h; cases hb
  | n :: ns, bs, h, b, hb => by
    unfold valuesIn at h
    split at h
    · next heq => cases heq
    · next heq =>
      cases heq
      split at h
      · next hv hs =>
        cases h
        rcases List.mem_cons.1 hb with rfl | hb
        · have := binding_in hσ hr hv; rw [in_direct] at this; exact this
        · exact valuesIn_in hσ hr hs b hb
      · cases h
    · cases h

theorem newEnvironment_goes {b : Bool} {outer : Value M} (hσ : G.Good σ) (ho : G.In σ outer) :
    G.Goes σ (newEnvironment b σ outer).2 ∧ G.Has (newEnvironment b σ outer).2 (newEnvironment b σ outer).1 := by
  have h₁ := alloc_goes (G := G) (k := n%"Declarative Environment Record") (fs := []) hσ (by rw [in_nil]; trivial)
  have h₂ := setField_goes (G := G) (f := n%"OuterEnv") h₁.1.1 h₁.2 (h₁.1.2.in ho)
  have h₁₂ := h₁.1.2.trans h₂.2
  cases b with
  | false => exact ⟨⟨h₂.1, h₁₂⟩, h₂.2.has h₁.2⟩
  | true =>
    have h₃ := alloc_goes (G := G) (k := n%"List") (fs := []) h₂.1 (by rw [in_nil]; trivial)
    have h₄ := setElems_goes (G := G) (vs := []) h₃.1.1 h₃.2 (by rw [in_nil]; trivial)
    have hl := h₃.1.2.trans h₄.2
    have h₅ := setField_goes (G := G) (f := n%"DisposableResourceStack") (v := .list _) h₄.1 (hl.has (h₂.2.has h₁.2)) (by rw [in_listRef]; exact h₄.2.has h₃.2)
    exact ⟨⟨h₅.1, (h₁₂.trans hl).trans h₅.2⟩, h₅.2.has (hl.has (h₂.2.has h₁.2))⟩

theorem makeVariables_goes {r : Ref} : ∀ {bs : List (M.Str × LanguageValue M.toSorts)} {σ : M.Store}, G.Good σ → G.Has σ r → (∀ b ∈ bs, G.In σ b.2) → G.Goes σ (makeVariables r bs σ)
  | [], σ, hσ, _, _ => ⟨hσ, .refl σ⟩
  | (n, v) :: bs, σ, hσ, hr, hb => by
    have h₁ := setBinding_goes (G := G) (n := n) (b := .uninitialized true false false) hσ hr (by rw [in_uninitialized]; trivial)
    have h₂ := setBinding_goes (G := G) (n := n) (b := .direct v true false false) h₁.1 (h₁.2.has hr) (by rw [in_direct]; exact h₁.2.in (hb _ (.head _)))
    have hl := h₁.2.trans h₂.2
    have h₃ := makeVariables_goes (bs := bs) h₂.1 (hl.has hr) fun b h => hl.in (hb b (.tail _ h))
    exact ⟨h₃.1, hl.trans h₃.2⟩

theorem startTurn_goes {P : Program} {context outer : Ref} {bs : List (M.Str × LanguageValue M.toSorts)} (hσ : G.Good σ) (hc : G.Has σ context) (ho : G.Has σ outer) (hb : ∀ b ∈ bs, G.In σ b.2) :
    G.Goes σ (startTurn P σ context outer bs) := by
  unfold startTurn
  have h₁ := newEnvironment_goes (G := G) (b := hasResources P) (outer := .record outer) hσ (by rw [in_record]; exact ho)
  have h₂ := makeVariables_goes (G := G) (bs := bs) h₁.1.1 h₁.2 fun b h => h₁.1.2.in (hb b h)
  have hl := h₁.1.2.trans h₂.2
  have h₃ := setField_goes (G := G) (f := n%"LexicalEnvironment") (v := .record (newEnvironment (hasResources P) σ (.record outer)).1) h₂.1 (hl.has hc) (by rw [in_record]; exact h₂.2.has h₁.2)
  exact ⟨h₃.1, hl.trans h₃.2⟩

theorem nextTurn_in {context names outer : Ref} {bs : List (M.Str × LanguageValue M.toSorts)} (hσ : G.Good σ) (hc : G.Has σ context) (h : nextTurn σ context names = some (bs, outer)) :
    G.Has σ outer ∧ ∀ b ∈ bs, G.In σ b.2 := by
  unfold nextTurn at h
  split at h
  · next last hl =>
    have hr := field_in (f := n%"LexicalEnvironment") hσ hc
    rw [hl, in_record] at hr
    split at h
    · split at h
      · next hv ho =>
        split at h
        · cases h
          have := field_in (f := n%"OuterEnv") hσ hr
          rw [ho, in_record] at this
          exact ⟨this, valuesIn_in hσ hr hv⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## The arguments object -/

theorem argumentProps_in : ∀ {vs : List (Value M)} {i : Nat} {ps : List (Key M.toSorts × Ecma.Property M.toSorts)}, G.In σ vs → argumentProps i vs = some ps → G.In σ ps
  | [], _, _, _, h => by unfold argumentProps at h; cases h; rw [in_nil]; trivial
  | v :: vs, i, ps, hv, h => by
    rw [in_cons] at hv
    unfold argumentProps at h
    split at h
    · next w qs hw hq =>
      unfold argumentFor at h
      split at h
      · cases h
        rw [in_cons, in_pair, in_data]
        exact ⟨⟨by rw [in_key]; exact in_str.mpr trivial, language_in hv.1 hw⟩, argumentProps_in hv.2 hq⟩
      · cases h
    · cases h

/-- All that `make` puts into the new objects. -/
structure MappedIn (G : Reach M) (σ : M.Store) (x : Mapped M) : Prop where
  realm : G.Has σ x.realm
  objectPrototype : G.Has σ x.objectPrototype
  functionPrototype : G.Has σ x.functionPrototype
  env : G.Has σ x.env
  props : G.In σ x.props

theorem MappedIn.later {x : Mapped M} (h : G.MappedIn σ x) (hl : G.Later σ τ) : G.MappedIn τ x :=
  ⟨hl.has h.realm, hl.has h.objectPrototype, hl.has h.functionPrototype, hl.has h.env, hl.in h.props⟩

theorem mappedOf_in {P : Program} {context ag func t env : Ref} {formals : ParseNode} {values : List (Value M)} {x : Mapped M} (hσ : G.Good σ) (hc : G.Has σ context) (ha : G.Has σ ag)
    (hf : G.Has σ func) (he : G.Has σ env) (hv : G.In σ values) (h : mappedOf P context ag σ func t formals values env = some x) : G.MappedIn σ x := by
  unfold mappedOf at h
  split at h
  · split at h
    · next realm iterator names ps hr hi _ hp =>
      have hr' := field_in (f := n%"Realm") hσ hc
      rw [hr, in_record] at hr'
      have hi' := field_in (f := n%"Symbol.iterator") hσ ha
      rw [hi, in_sym] at hi'
      split at h
      · next intrinsics hs =>
        have hs' := field_in (f := n%"Intrinsics") hσ hr'
        rw [hs, in_record] at hs'
        split at h
        · next op fp valuesOf call mapped ho hq hw _ _ =>
          cases h
          have ho' := field_in (f := n%"Object.prototype") hσ hs'
          rw [ho, in_obj] at ho'
          have hq' := field_in (f := n%"Function.prototype") hσ hs'
          rw [hq, in_obj] at hq'
          refine ⟨hr', ho', hq', he, ?_⟩
          rw [in_append]
          refine ⟨argumentProps_in hv hp, ?_⟩
          simp only [in_cons, in_nil, and_true, in_pair, in_data]
          exact ⟨⟨by rw [in_key]; exact in_str.mpr trivial, in_num.mpr trivial⟩, ⟨by rw [in_key]; exact in_sym.mpr hi', language_in (field_in hσ hs') hw⟩,
            by rw [in_key]; exact in_str.mpr trivial, in_obj.mpr hf⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem makeAccessor_goes {x : Mapped M} {behaviour : AlgId} {count : Nat} {name : M.Str} (hσ : G.Good σ) (hx : G.MappedIn σ x) :
    G.Goes σ (x.makeAccessor behaviour count name σ).2 ∧ G.Has (x.makeAccessor behaviour count name σ).2 (x.makeAccessor behaviour count name σ).1 := by
  have h₁ := alloc_goes (G := G) (k := n%"List") (fs := []) hσ (by rw [in_nil]; trivial)
  have hx₁ := hx.later h₁.1.2
  have h₂ := alloc_goes (G := G) (k := n%"Object") (fs := x.accessorFields behaviour name (M.alloc σ n%"List" []).1) h₁.1.1 (by
    unfold Mapped.accessorFields
    simp only [in_cons, in_nil, and_true, in_field, in_obj, in_bool, in_record, in_str, in_closure, in_alg, in_listRef, true_and]
    exact ⟨hx₁.functionPrototype, hx₁.realm, hx₁.env, h₁.2⟩)
  have h₃ := setProps_goes (G := G) (ps := accessorProps count) h₂.1.1 h₂.2 (by
    unfold accessorProps
    simp only [in_cons, in_nil, and_true, in_pair, in_data]
    exact ⟨⟨by rw [in_key]; exact in_str.mpr trivial, in_num.mpr trivial⟩, by rw [in_key]; exact in_str.mpr trivial, in_str.mpr trivial⟩)
  exact ⟨⟨h₃.1, (h₁.1.2.trans h₂.1.2).trans h₃.2⟩, h₃.2.has h₂.2⟩

theorem makeAccessors_goes {x : Mapped M} : ∀ {ks : List (M.Str × M.Str)} {σ : M.Store}, G.Good σ → G.MappedIn σ x →
    G.Goes σ (x.makeAccessors ks σ).2 ∧ G.In (x.makeAccessors ks σ).2 (x.makeAccessors ks σ).1
  | [], σ, hσ, _ => ⟨⟨hσ, .refl σ⟩, by unfold Mapped.makeAccessors; rw [in_nil]; trivial⟩
  | (k, name) :: ks, σ, hσ, hx => by
    have h₁ := makeAccessor_goes (behaviour := n%"MakeArgGetter#01") (count := 0) (name := name) hσ hx
    have h₂ := makeAccessor_goes (behaviour := n%"MakeArgSetter#01") (count := 1) (name := name) h₁.1.1 (hx.later h₁.1.2)
    have hl := h₁.1.2.trans h₂.1.2
    have h₃ := makeAccessors_goes (ks := ks) h₂.1.1 (hx.later hl)
    unfold Mapped.makeAccessors
    refine ⟨⟨h₃.1.1, hl.trans h₃.1.2⟩, ?_⟩
    simp only
    rw [in_cons, in_pair, in_accessor]
    exact ⟨⟨by rw [in_key]; exact in_str.mpr trivial, in_obj.mpr (h₃.1.2.has (h₂.1.2.has h₁.2)), in_obj.mpr (h₃.1.2.has h₂.2)⟩, h₃.2⟩

theorem make_goes {x : Mapped M} (hσ : G.Good σ) (hx : G.MappedIn σ x) : G.Goes σ (x.make σ).2 ∧ G.Has (x.make σ).2 (x.make σ).1 := by
  have h₁ := makeAccessors_goes (x := x) (ks := x.mapped) hσ hx
  have h₂ := alloc_goes (G := G) (k := n%"List") (fs := []) h₁.1.1 (by rw [in_nil]; trivial)
  have h₃ := alloc_goes (G := G) (k := n%"Object") (fs := [(n%"Prototype", .null), (n%"Extensible", .bool true), (n%"PrivateElements", .list _)]) h₂.1.1 (by
    simp only [in_cons, in_nil, and_true, in_field, in_null, in_bool, in_listRef, true_and]; exact h₂.2)
  have h₄ := setProps_goes (G := G) h₃.1.1 h₃.2 ((h₂.1.2.trans h₃.1.2).in h₁.2)
  have h₅ := alloc_goes (G := G) (k := n%"List") (fs := []) h₄.1 (by rw [in_nil]; trivial)
  have hl := (((h₁.1.2.trans h₂.1.2).trans h₃.1.2).trans h₄.2).trans h₅.1.2
  have h₆ := alloc_goes (G := G) (k := n%"Object") (fs := x.fields _ _) h₅.1.1 (by
    unfold Mapped.fields
    simp only [in_cons, in_nil, and_true, in_field, in_obj, in_bool, in_listRef, in_alg, true_and]
    exact ⟨hl.has hx.objectPrototype, h₅.1.2.has (h₄.2.has h₃.2), h₅.2⟩)
  have h₇ := setProps_goes (G := G) h₆.1.1 h₆.2 ((hl.trans h₆.1.2).in hx.props)
  exact ⟨⟨h₇.1, (hl.trans h₆.1.2).trans h₇.2⟩, h₇.2.has h₆.2⟩

/-! ## Asking -/

/-- spec 026 FR2: what a shortcut answers comes from its operands. -/
theorem answer_goes {s : Shortcut} {P : Program} {cx : List Ref} {ag : Ref} {args : List (Value M)} (hσ : G.Good σ) (hc : G.All σ cx) (hag : G.Has σ ag) (ha : G.In σ args) :
    G.Answers σ (s.answer P cx ag args σ) := by
  unfold Shortcut.answer
  cases s with
  | identifierName =>
    have name {v : Value M} : G.Answers σ (nameOfNode σ v, σ) := ⟨hσ, .refl σ, fun w h => by
      unfold nameOfNode at h
      split at h
      · split at h
        · cases h; rw [in_str]; trivial
        · cases h
      · cases h⟩
    simp only
    split
    · exact name
    · exact name
    · exact .none hσ
  | tailPosition => simp only; split <;> first | (split <;> first | exact .none hσ | exact .same hσ (by rw [in_bool]; trivial)) | exact .none hσ
  | dateUntil =>
    simp only
    split
    · next unit =>
      split
      · next a b _ _ _ =>
        have h₁ := alloc_goes (G := G) (k := n%"Date Duration Record") (fs := (a.countTo unit b).fields) hσ (by
          unfold IsoDate.Count.fields; simp only [in_cons, in_nil, and_true, in_field, in_math])
        exact .goes h₁.1 (by rw [in_record]; exact h₁.2)
      · exact .none hσ
    · exact .none hσ
  | identifierReference => simp only; split <;> first | (rw [in_cons] at ha; exact newReference_goes hσ ha.1) | exact .none hσ
  | evaluateIdentifier =>
    simp only
    split
    · rw [all_cons] at hc
      split
      · exact newReference_goes hσ (field_in hσ hc.1)
      · exact .none hσ
    · exact .none hσ
  | getValue =>
    simp only
    split
    · rw [in_cons, in_record] at ha
      split
      · next h => have := (variableOf_has hσ ha.1 h).2; rw [in_direct] at this; exact .same hσ (normal_in this)
      · exact .none hσ
    · rw [in_cons] at ha
      split
      · exact .same hσ (normal_in ha.1)
      · exact .none hσ
    · exact .none hσ
  | putValue =>
    simp only
    split
    · rw [in_cons, in_record, in_cons] at ha
      split
      · next hv hw => exact .goes (setBinding_goes hσ (variableOf_has hσ ha.1 hv).1 (by rw [in_direct]; exact language_in ha.2.1 hw)) unused_in
      · next hw =>
        split
        · next isNew _ _ hp =>
          have h := propertyPut_in hσ ha.1 (language_in ha.2.1 hw) hp
          have h₁ := keepKey_goes (b := isNew) hσ ha.1 h.2.1
          have h₂ := writeBoth_goes h₁.1 (h₁.2.has h.1) (h₁.2.in h.2.1) (h₁.2.in h.2.2.1) fun q hq => h₁.2.in (h.2.2.2 q hq)
          exact .goes ⟨h₂.1, h₁.2.trans h₂.2⟩ unused_in
        · exact .none hσ
      · exact .none hσ
    · exact .none hσ
  | setProperty =>
    simp only
    split
    · rw [in_cons, in_obj, in_cons, in_cons] at ha
      split
      · next hk hv =>
        split
        · next hp hl => exact .goes (writeBoth_goes hσ ha.1 (key_in ha.2.1 hk) (propertySet_in (language_in ha.2.2.1 hv) hp) fun q hq => by rw [hq] at hl; exact lengthSet_in hl) (normal_in (by rw [in_bool]; trivial))
        · exact .none hσ
      · exact .none hσ
    · exact .none hσ
  | less => simp only; split <;> first | exact .same hσ (normal_in numbersLess_in) | exact .none hσ
  | numeric => simp only; split <;> first | exact .same hσ (normal_in (by rw [in_num]; trivial)) | exact .none hσ
  | addNumbers => simp only; split <;> first | exact .same hσ (by rw [in_num]; trivial) | exact .none hσ
  | copyVariables =>
    simp only
    split
    · rw [all_cons] at hc
      split
      · exact .same hσ unused_in
      · split
        · next h => have := nextTurn_in hσ hc.1 h; exact .goes (startTurn_goes hσ hc.1 this.1 this.2) unused_in
        · exact .none hσ
    · exact .none hσ
  | indexNumber => simp only; split <;> first | (split <;> first | exact .same hσ (normal_in (by rw [in_num]; trivial)) | exact .none hσ) | exact .none hσ
  | codePoints =>
    simp only
    split
    · split
      · have h₁ := alloc_goes (G := G) (k := n%"List") (fs := []) hσ (by rw [in_nil]; trivial)
        have h₂ (ns : List Nat) := setElems_goes (G := G) (vs := ns.map Machine.Prim.nat) h₁.1.1 h₁.2 (by rw [in_map]; intro _ _; rw [in_nat]; trivial)
        exact .goes ⟨(h₂ _).1, h₁.1.2.trans (h₂ _).2⟩ (by rw [in_listRef]; exact (h₂ _).2.has h₁.2)
      · exact .none hσ
    · exact .none hσ
  | stringIndex => simp only; split <;> first | (split <;> first | exact .same hσ (by rw [in_nat]; trivial) | exact .none hσ) | exact .none hσ
  | mappedArguments =>
    simp only
    split
    · rw [all_cons] at hc
      rw [in_cons, in_obj, in_cons, in_cons, in_listRef, in_cons, in_record] at ha
      split
      · next h =>
        have h₁ := make_goes hσ (mappedOf_in hσ hc.1 hag ha.1 ha.2.2.2.1 (elems_in hσ ha.2.2.1) h)
        exact .goes h₁.1 (by rw [in_obj]; exact h₁.2)
      · exact .none hσ
    · exact .none hσ
  | hexDigits => simp only; split <;> first | (split <;> first | exact .same hσ (by rw [in_nat]; trivial) | exact .none hσ) | exact .none hσ
  | jsonValue =>
    simp only
    split
    · refine ⟨hσ, .refl σ, fun v h => ?_⟩
      rw [in_cons, in_node] at ha
      unfold shallowestValue at h
      repeat' split at h
      all_goals cases h
      next found _ =>
      cases found with
      | none => exact in_enum.mpr trivial
      | some n => exact in_node.mpr ha.1
    · exact .none hσ

end Facts.Memory.Reach
