import Facts.EscapeRound
import Facts.IndexNumber
import Facts.IndexText
import Facts.Elements
import Facts.Indices
import Facts.Setting

/-!
# Writing to an Array of any length

An Array has a [[DefineOwnProperty]] of its own (§10.4.2.1): a new element changes the length too, and a new length is checked. Here is what it does, for an Array with any elements, in the form
that `Facts.Setting` asks for (`Defines`): which changes are made, and that else only new Lists and Records come (spec 025 FR5, spec 031 FR10).

- a name that is neither *"length"* nor an index: this property (`defines_other`)
- an index below the length: this property (`defines_element`)
- an index from the length on: this property and then the length (`defines_next`)
- *"length"*, when it gets no smaller: the length (`defines_length`)
-/

namespace Facts.Elements

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties Facts.Own Facts.Setting
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_record evalAll_two evalAll_cons eval_var test_is test_not test_and test_bool evalArgs_one eval_prim view_int math_int)
open EcmaEngine.ShortcutCorrect.Keys (HasKeys)
open Facts.EscapeRound (num most view_num num_next num_less num_is num_same)

/-- The algorithms that write to an Array, beside those that write to an ordinary object. -/
def arraying : List AlgId := [n%"Array exotic object.[[DefineOwnProperty]]", n%"ArraySetLength"]

/-- A program has them as ES2026 has them, and the algorithms that they call. Its parser reads the text of an index as that number. -/
structure HasArrays (P : Machine.Program) : Prop where
  steps : ∀ a ∈ arraying, P.def? a = (Es2026.def? a).map Def.plain
  writing : HasWriting P
  keys : HasKeys P
  reads : IndexText.ReadsIndices P.parser

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ₂ τ : M.Store} {K : List (Frame M.toSorts) → Prop} {o : Ref}

theorem HasArrays.fetch (has : HasArrays P) {a : AlgId} (ha : a ∈ arraying) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

/-- An Array: its [[DefineOwnProperty]] is the Array's own, and so much of its length is known, which can be written. -/
structure IsArray (σ : M.Store) (o : Ref) (n : Nat) (extensible : Bool) : Prop extends Properties.IsPlain σ o extensible where
  array : M.field σ o n%"DefineOwnProperty" = .alg n%"Array exotic object.[[DefineOwnProperty]]"
  length : M.prop σ o (lengthKey (M := M)) = some (.data (.num (num M n)) true false false)
  few : n ≤ 4294967295

theorem IsArray.keeps {n : Nat} {b : Bool} (h : IsArray σ o n b) (hk : Keeps σ σ₁) : IsArray σ₁ o n b :=
  ⟨h.toIsPlain.keeps hk, (kept_field hk h.there _).trans h.array, (kept_prop hk h.there _).trans h.length, h.few⟩

theorem IsArray.method {n : Nat} {b : Bool} (h : IsArray σ o n b) (E : Env M) : internalMethodOf E σ o n%"DefineOwnProperty" = .alg n%"Array exotic object.[[DefineOwnProperty]]" := by
  unfold internalMethodOf; rw [h.array]

/-- "`a` ≥ `b`" of two numbers that are no greater than 2^53. -/
theorem reaches_num {i n : Nat} (hi : i ≤ most) (hn : n ≤ most) : reaches (num M i) (num M n) = decide (n ≤ i) := by
  have nan (i : Nat) (hi : i ≤ most) : M.numIs (num M i) M.numNaN = false := by rw [Numbers.numIs_of_view (view_num hi) M.laws.numView_nan]; rfl
  unfold reaches
  rw [nan i hi, nan n hn, num_less hi hn, Bool.or_self, Bool.not_false, Bool.true_and]
  by_cases h : n ≤ i
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem few_most {n : Nat} (h : n ≤ 4294967295) : n ≤ most := by unfold most; omega

/-- The test of the steps for an integral Number that isn't negative. -/
theorem int_num {n : Nat} (h : n ≤ most) : Prim.intOfNum (num M n) = some (.ofNat n) := by
  unfold Prim.intOfNum num
  rw [math_int (M := M) (n := (n : Int)) (by unfold most at h; omega)]; rfl

section
variable (has : HasArrays P)
include has

/-- spec 025 FR5 (§10.4.2.1, step 3): **a name that is neither *"length"* nor an index becomes a property of the Array, and its length stays.** -/
theorem defines_other {k : Key M.toSorts} {b : Bool} {p : Property M.toSorts} {n : Nat} (h : IsArray σ o n b) (ne : M.keyIs k (lengthKey (M := M)) = false)
    (no : ∀ s, k = .str s → Prim.arrayIndex? s = none) : Defines P H σ o k b p [.prop o k p] := fun cx ag τ d adds makes _ => by
  have h := h.keeps adds.keeps
  have at_ := has.fetch (a := n%"Array exotic object.[[DefineOwnProperty]]") (by decide)
  refine ⟨_, fun E _ => h.method E, _, has.steps n%"Array exotic object.[[DefineOwnProperty]]" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => ?_) (.no (at_ 4) (fun E _ => test_isA (eval_var rfl (key_there k)) ?_)
    (.gives (at_ 26) (vs := [.obj o, k.val, .record d]) (fun E _ => rfl) (defined has.writing h.toIsPlain makes) fun x σ₁ ⟨e, wrote⟩ => ?_))⟩
  · refine (test_is (v := k.val) (w := .str (M.strLit u%"length")) (eval_var rfl (key_there k)) rfl).trans (congrArg (Res.ok · τ) ?_)
    cases k with
    | str s => exact ne
    | sym r => rfl
  · cases k with
    | str s => show (Prim.arrayIndex? s).isSome = false; rw [no s rfl]; rfl
    | sym r => rfl
  · subst e
    exact .unwrap (at_ 27) rfl (.ret (at_ 28) (fun E _ => rfl) ⟨rfl, wrote⟩)

/-- The property that an Array's length is. -/
def lengthIs (M : Model) (n : Nat) : Property M.toSorts := .data (.num (num M n)) true false false

/-- The changes that an Array with `n` elements gets with the property `p` under the index `i`: the length changes when the index isn't below it. -/
def atIndex (o : Ref) (n i : Nat) (s : M.Str) (p : Property M.toSorts) : List (Write M) :=
  .prop o (.str s) p :: if n ≤ i then [.prop o (lengthKey (M := M)) (lengthIs M (i + 1))] else []

/-- spec 025 FR5 (§10.4.2.1, step 2): **an index becomes a property of the Array, and the length becomes greater than it, if it isn't.** -/
theorem defines_index (bits : 64 ≤ M.limits.bigIntBits) {s : M.Str} {i : Nat} {b : Bool} {p : Property M.toSorts} {n : Nat} (h : IsArray σ o n b) (hi : Prim.arrayIndex? s = some i) :
    Defines P H σ o (.str s) b p (atIndex o n i s p) := fun cx ag τ d adds makes _ => by
  have h := h.keeps adds.keeps
  have less : i < 4294967295 := ((Ecma.Terms.indexBelow 10 4294967295 s i (by decide) (by decide) (by decide)).1 hi).2
  have hn := few_most h.few
  have hm : i ≤ most := few_most (by omega)
  have at_ := has.fetch (a := n%"Array exotic object.[[DefineOwnProperty]]") (by decide)
  refine ⟨_, fun E _ => h.method E, _, has.steps n%"Array exotic object.[[DefineOwnProperty]]" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => ?_) (.yes (at_ 4) (fun E _ => ?_)
    (.gives (at_ 5) (vs := [.obj o, (lengthKey (M := M)).val]) (fun E _ => rfl) (ordinary_some has.writing.owning h.there h.length) fun y σ₁ ⟨adds₁, d₃, e₃, hd⟩ => ?_))⟩
  · exact (test_is (v := .str s) (w := .str (M.strLit u%"length")) rfl rfl).trans (congrArg (Res.ok · τ) (length_apart hi))
  · show Res.ok (Prim.arrayIndex? s).isSome τ = _
    rw [hi]; rfl
  subst e₃
  have full₁ := full_of hd
  refine .assert (at_ 6) (fun E _ => rfl) (.gives (at_ 7) (vs := [.record d₃]) (fun E _ => rfl) (is_data has.writing full₁.toIsData) fun y σ₂ ⟨e', k'⟩ => ?_)
  subst e'; replace k' := k'.symm; subst k'
  refine .assert (at_ 8) (fun E _ => rfl) (.assert (at_ 9) (fun E _ => test_flag (b := false) (c := false) rfl full₁.configurable) (.eval (at_ 10) (v := .num (num M n))
    (fun E _ => eval_field rfl full₁.value nofun) (.assert (at_ 11) (fun E _ => ?_) ?_)))
  · show Res.ok (match Prim.intOfNum (num M n) with | some (.ofNat _) => true | _ => false) σ₁ = _
    rw [int_num hn]
  refine .gives (at_ 12) (vs := [.str s]) (fun E _ => rfl) (IndexNumber.index_of has.keys (IndexText.index_parsed has.reads bits hi)) fun y σ₃ ⟨adds₂, e'⟩ => ?_
  subst e'
  have full₃ := full₁.keeps adds₂.keeps
  have adds₃ := adds₁.trans adds₂
  have h₃ := h.keeps adds₃.keeps
  have reach := reaches_num (M := M) hm hn
  refine .must (at_ 13) rfl (.no (at_ 14) (fun E _ => ?_) (.gives (at_ 16) (vs := [.obj o, .str s, .record d]) (fun E _ => rfl) (defined has.writing h₃.toIsPlain (makes.keeps h.there adds₃.keeps))
    fun y σ₄ ⟨e', wrote⟩ => ?_))
  · by_cases hr : n ≤ i
    · exact test_and (b := true) (b' := false) ((test_reaches (a := num M i) rfl rfl).trans (congrArg (Res.ok · σ₃) (reach.trans (decide_eq_true hr)))) (fun _ => test_flag (b := true) (c := false) rfl full₃.writable) nofun
    · exact test_and (b := false) (b' := false) ((test_reaches (a := num M i) rfl rfl).trans (congrArg (Res.ok · σ₃) (reach.trans (decide_eq_false hr)))) nofun fun _ => rfl
  subst e'
  refine .must (at_ 17) rfl (.no (at_ 18) (fun E _ => rfl) (.branch (at_ 20) (b := decide (n ≤ i)) (fun E _ => (test_reaches (a := num M i) rfl rfl).trans (congrArg (Res.ok · σ₄) reach)) (fun hr => ?_) fun hr => ?_))
  case refine_2 =>
    unfold atIndex
    rw [ite_eq_right (of_decide_eq_false hr)]
    exact .ret (at_ 25) (fun E _ => rfl) ⟨rfl, wrote.after_adds adds₃⟩
  -- the length is written with the same Property Descriptor, which has another value now
  have apart : d₃ ≠ o := by rintro rfl; exact h.there hd.new
  have there₃ : There σ₃ d₃ := there_of_kind (by rw [full₃.kind]; exact nofun)
  have at_d : M.contents σ₄ d₃ = M.contents σ₃ d₃ := (wrote.contents h₃.kind there₃).trans (ite_eq_right apart)
  have at_o : M.contents σ₄ o = (Write.prop o (.str s) p).after σ₃ (M.contents σ₃ o) := (wrote.contents h₃.kind h₃.there).trans (ite_eq_left rfl)
  have field_d (f : Name) : M.field σ₄ d₃ f = M.field σ₃ d₃ f := by rw [M.laws.fields_eq, M.laws.fields_eq]; exact congrArg (fun c => (find? f (Contents.fields c)).getD .absent) at_d
  have full₄ := full₃.same (congrArg Contents.kind at_d) field_d
  have field_o (f : Name) : M.field σ₄ o f = M.field σ₃ o f := by rw [M.laws.fields_eq, M.laws.fields_eq]; exact congrArg (fun c => (find? f (Contents.fields c)).getD .absent) at_o
  have plain₄ := h₃.toIsPlain.same (congrArg Contents.kind at_o) field_o
  have kind₄ : M.kind σ₄ d₃ ≠ none := by rw [full₄.kind]; exact nofun
  let v : LanguageValue M.toSorts := .num (num M (i + 1))
  have same_o : M.contents (M.setField σ₄ d₃ n%"Value" v.val) o = M.contents σ₄ o := by rw [M.laws.setField_eq σ₄ d₃ _ _ kind₄ o, ite_eq_right (Ne.symm apart)]
  have plain₅ : Properties.IsPlain (M.setField σ₄ d₃ n%"Value" v.val) o b :=
    plain₄.same (congrArg Contents.kind same_o) fun f => by rw [M.laws.fields_eq, M.laws.fields_eq, show M.fields (M.setField σ₄ d₃ n%"Value" v.val) o = M.fields σ₄ o from congrArg Contents.fields same_o]
  have old : M.prop (M.setField σ₄ d₃ n%"Value" v.val) o (lengthKey (M := M)) = some (.data (.num (num M n)) true false false) := by
    rw [show M.prop (M.setField σ₄ d₃ n%"Value" v.val) o = M.prop σ₄ o from congrArg Contents.prop same_o, show M.prop σ₄ o (lengthKey (M := M)) = (if M.keyIs (lengthKey (M := M)) (.str s) then some p else M.prop σ₃ o (lengthKey (M := M))) from
      congrFun (congrArg Contents.prop at_o) _]
    have : M.keyIs (lengthKey (M := M)) (.str s) = false := by
      have ne := length_apart hi
      show M.strIs (M.strLit u%"length") s = false
      replace ne : M.strIs s (M.strLit u%"length") = false := ne
      rw [← Bool.not_eq_true, M.laws.strIs_iff] at ne ⊢
      exact fun e => ne e.symm
    rw [this]; exact h₃.length
  have sum : M.numAdd (num M i) (M.numOf (.int 1)) = num M (i + 1) := num_next (by unfold most; omega)
  refine .put (at_ 21) (r := d₃) (v := v.val) (fun E _ => ?_) (.gives (at_ 22) (vs := [.obj o, (lengthKey (M := M)).val, .record d₃]) (fun E _ => rfl)
    (defined has.writing plain₅ (.old old (full₄.revalued v).change)) fun z σ₅ ⟨e', wrote₅⟩ => ?_)
  · refine evalAll_two rfl ?_
    show Res.ok (Val.num (M.numAdd (num M i) (M.numOf (.int 1)))) σ₄ = _
    rw [sum]; rfl
  subst e'
  refine .must (at_ 23) rfl (.assert (at_ 24) (fun E _ => rfl) (.ret (at_ 25) (fun E _ => rfl) ⟨rfl, ?_⟩))
  unfold atIndex
  rw [ite_eq_left (of_decide_eq_true hr)]
  exact (Wrote.fresh (wrote.after_adds adds₃) (.field d₃ n%"Value" v.val) hd.new kind₄).trans wrote₅

/-- An index below the length: this property alone. -/
theorem defines_element (bits : 64 ≤ M.limits.bigIntBits) {s : M.Str} {i : Nat} {b : Bool} {p : Property M.toSorts} {n : Nat} (h : IsArray σ o n b) (hi : Prim.arrayIndex? s = some i) (less : i < n) :
    Defines P H σ o (.str s) b p [.prop o (.str s) p] := by
  have given := defines_index (H := H) has bits (b := b) (p := p) h hi
  unfold atIndex at given
  rwa [ite_eq_right (Nat.not_le_of_lt less)] at given

/-- An index from the length on: this property, and then the length, which is greater by one than the index. -/
theorem defines_next (bits : 64 ≤ M.limits.bigIntBits) {s : M.Str} {i : Nat} {b : Bool} {p : Property M.toSorts} {n : Nat} (h : IsArray σ o n b) (hi : Prim.arrayIndex? s = some i) (le : n ≤ i) :
    Defines P H σ o (.str s) b p [.prop o (.str s) p, .prop o (lengthKey (M := M)) (lengthIs M (i + 1))] := by
  have given := defines_index (H := H) has bits (b := b) (p := p) h hi
  unfold atIndex at given
  rwa [ite_eq_left le] at given

/-! ### The length (§10.4.2.4) -/

omit has in
/-- A Property Descriptor that gets another value says what it said, but for the value. -/
theorem revalued {d : Ref} {v : LanguageValue M.toSorts} {e c : Bool} (h : IsChange σ d v e c) (v' : LanguageValue M.toSorts) : IsChange (M.setField σ d n%"Value" v'.val) d v' e c := by
  have hk : M.kind σ d ≠ none := by rw [h.kind]; exact nofun
  have at_ (f : Name) := M.laws.field_setField σ d n%"Value" f v'.val hk
  have other {f : Name} (hf : f ≠ n%"Value") := (at_ f).trans (ite_eq_right hf)
  exact ⟨⟨(kind_setField hk ..).trans h.kind, (other (by decide)).trans h.get, (other (by decide)).trans h.set, (other (by decide)).trans h.asked, (at_ _).trans (ite_eq_left rfl)⟩,
    h.writable.imp (other (by decide)).trans (other (by decide)).trans, h.enumerable.imp (other (by decide)).trans (other (by decide)).trans,
    h.configurable.imp (other (by decide)).trans (other (by decide)).trans⟩

omit has in
/-- A copy of a Property Descriptor says the same. -/
theorem copied {d : Ref} {v : LanguageValue M.toSorts} {e c : Bool} (h : IsChange σ d v e c) (once : ((M.fields σ d).map (·.1)).Nodup) :
    IsChange (M.alloc σ n%"Property Descriptor" (M.fields σ d)).2 (M.alloc σ n%"Property Descriptor" (M.fields σ d)).1 v e c := by
  have made := (M.laws.alloc_contents σ n%"Property Descriptor" (M.fields σ d) _).trans (ite_eq_left rfl)
  have same (f : Name) : M.field (M.alloc σ n%"Property Descriptor" (M.fields σ d)).2 (M.alloc σ n%"Property Descriptor" (M.fields σ d)).1 f = M.field σ d f := by
    rw [M.laws.fields_eq, M.laws.fields_eq, ← find?_present f _ once]
    exact congrArg (fun fs => (find? f fs).getD .absent) (congrArg Contents.fields made)
  exact ⟨⟨congrArg Contents.kind made, (same _).trans h.get, (same _).trans h.set, (same _).trans h.asked, (same _).trans h.value⟩, h.writable.imp (same _).trans (same _).trans,
    h.enumerable.imp (same _).trans (same _).trans, h.configurable.imp (same _).trans (same _).trans⟩

/-- ArraySetLength (§10.4.2.4), when the length gets no smaller: no element goes, and the length is the new one. -/
theorem sets_length (bits : 64 ≤ M.limits.bigIntBits) {b : Bool} {n m : Nat} (h : IsArray σ o n b) (le : n ≤ m) (few : m ≤ 4294967295) {d : Ref} (hd : IsChange σ d (.num (num M m)) false false)
    (once : ((M.fields σ d).map (·.1)).Nodup) :
    EndsIn P H cx ag σ n%"ArraySetLength" [.obj o, .record d] fun x σ' => x = .normal (.bool true) ∧ Wrote [.prop o (lengthKey (M := M)) (lengthIs M m)] σ σ' := by
  have at_ := has.fetch (a := n%"ArraySetLength") (by decide)
  have hm := few_most few
  have hn := few_most h.few
  have less : m < 4294967296 := by omega
  let d₂ := (M.alloc σ n%"Property Descriptor" (M.fields σ d)).1
  let σ₁ := (M.alloc σ n%"Property Descriptor" (M.fields σ d)).2
  have adds₁ : Adds σ σ₁ := .record .none _ _
  have new : M.contents σ d₂ = .none M.toSorts := M.laws.alloc_new ..
  have hd₂ : IsChange σ₁ d₂ (.num (num M m)) false false := copied hd once
  refine ⟨_, has.steps n%"ArraySetLength" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_not (b := true) (test_has rfl hd.value nofun)) (.eval (at_ 4) (v := .record d₂) (σ' := σ₁) (fun E _ => ?_) ?_)⟩
  · rw [eval_prim (vs := [.record d]) rfl]
    show (match M.kind σ d with | some k => _ | none => _) = _
    rw [hd.kind]
  -- the new length, as a 32-bit number and as a Number
  have value {τ : M.Store} (adds : Adds σ τ) : M.field τ d n%"Value" = .num (num M m) := (kept_field adds.keeps hd.there _).trans hd.value
  refine .gives (at_ 5) (vs := [.num (num M m)]) (fun E _ => evalArgs_one (eval_field rfl (value adds₁) nofun) rfl) (IndexNumber.uint32_of_number has.keys bits less) fun y σ₂ ⟨adds₂, e⟩ => ?_
  subst e
  have hd₃ := hd₂.keeps adds₂.keeps
  have adds₂ := adds₁.trans adds₂
  refine .unwrap (at_ 6) rfl (.gives (at_ 7) (vs := [.num (num M m)]) (fun E _ => evalArgs_one (eval_field rfl (value adds₂) nofun) rfl) (Q₁ := fun v σ' => v = .normal (.num (num M m)) ∧ σ' = σ₂) ?_ fun y σ₃ ⟨e, k⟩ => ?_)
  · have at_ := has.keys.fetch (a := n%"ToNumber") (by decide)
    exact ⟨_, has.keys.steps n%"ToNumber" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => rfl) (.ret (at_ 1) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩
  subst e; subst k
  have same : compared .valueZero (Val.num (num M m) : Value M) (.num (num M m)) = true := by
    show (true && (M.numIs (num M m) (num M m) || _)) = true
    rw [num_is hm hm, decide_eq_true rfl]; rfl
  refine .unwrap (at_ 8) rfl (.no (at_ 9) (fun E _ => ?_) ?_)
  · refine (test_is (v := .bool true) (w := .bool false) ?_ rfl).trans rfl
    show Res.ok (Val.bool (compared .valueZero (Val.num (M.numOf (.int m))) (.num (num M m)))) σ₃ = _
    rw [show Val.num (M.numOf (.int m)) = (Val.num (num M m) : Value M) from rfl, same]
  -- the copy gets the new length
  have kind₃ : M.kind σ₃ d₂ ≠ none := by rw [hd₃.kind]; exact nofun
  refine .put (at_ 11) (r := d₂) (v := .num (num M m)) (fun E _ => rfl) ?_
  let σ₄ := M.setField σ₃ d₂ n%"Value" (.num (num M m))
  have hd₄ : IsChange σ₄ d₂ (.num (num M m)) false false := revalued hd₃ (.num (num M m))
  have adds₄ : Adds σ σ₄ := adds₂.field new kind₃ _ _
  have h₄ := h.keeps adds₄.keeps
  -- what the length was
  refine .gives (at_ 12) (vs := [.obj o, (lengthKey (M := M)).val]) (fun E _ => rfl) (ordinary_some has.writing.owning h₄.there h₄.length) fun y σ₅ ⟨adds₅, d₅, e, desc⟩ => ?_
  subst e
  have full := full_of desc
  refine .assert (at_ 13) (fun E _ => rfl) (.gives (at_ 14) (vs := [.record d₅]) (fun E _ => rfl) (is_data has.writing full.toIsData) fun y σ₆ ⟨e, k⟩ => ?_)
  subst e; replace k := k.symm; subst k
  refine .assert (at_ 15) (fun E _ => rfl) (.assert (at_ 16) (fun E _ => test_flag (b := false) (c := false) rfl full.configurable) (.eval (at_ 17) (v := .num (num M n)) (fun E _ => eval_field rfl full.value nofun)
    (.yes (at_ 18) (fun E _ => (test_reaches (a := num M m) (b := num M n) rfl rfl).trans (congrArg (Res.ok · σ₅) ((reaches_num hm hn).trans (decide_eq_true le)))) ?_)))
  have h₅ := h₄.keeps adds₅.keeps
  refine .gives (at_ 19) (vs := [.obj o, (lengthKey (M := M)).val, .record d₂]) (fun E _ => rfl) (defined has.writing h₅.toIsPlain (.old h₅.length (hd₄.keeps adds₅.keeps))) fun z σ₆ ⟨e, wrote⟩ => ?_
  subst e
  exact .must (at_ 20) rfl (.ret (at_ 21) (fun E _ => rfl) ⟨rfl, wrote.after_adds (adds₄.trans adds₅)⟩)

/-- spec 025 FR5 (§10.4.2.1, step 1): ***"length"* becomes this number when that's not less than it was**, and no element goes. -/
theorem defines_length (bits : 64 ≤ M.limits.bigIntBits) {b : Bool} {n m : Nat} (h : IsArray σ o n b) (le : n ≤ m) (few : m ≤ 4294967295) :
    Defines P H σ o (lengthKey (M := M)) b (lengthIs M m) [.prop o (lengthKey (M := M)) (lengthIs M m)] := fun cx ag τ d adds makes once => by
  have h := h.keeps adds.keeps
  have at_ := has.fetch (a := n%"Array exotic object.[[DefineOwnProperty]]") (by decide)
  have hd : IsChange τ d (.num (num M m)) false false := by
    unfold lengthIs at makes
    cases makes with
    | new _ h' _ => rw [h.length] at h'; cases h'
    | old _ hd => exact hd
  refine ⟨_, fun E _ => h.method E, _, has.steps n%"Array exotic object.[[DefineOwnProperty]]" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => ?_)
    (.gives (at_ 1) (vs := [.obj o, .record d]) (fun E _ => rfl) (sets_length has bits h le few hd once) fun x σ₁ ⟨e, wrote⟩ => ?_)⟩
  · refine (test_is (v := .str (M.strLit u%"length")) (w := .str (M.strLit u%"length")) rfl rfl).trans (congrArg (Res.ok · τ) ?_)
    exact (M.laws.strIs_iff _ _).2 rfl
  · subst e
    exact .unwrap (at_ 2) rfl (.ret (at_ 3) (fun E _ => rfl) ⟨rfl, wrote⟩)

end

end Facts.Elements
