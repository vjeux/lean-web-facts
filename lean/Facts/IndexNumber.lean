import EcmaEngine.KeyCorrect
import Facts.Grows

/-!
# ToUint32 of the text of an index

An Array asks ToUint32 (§7.1.7) which index a name is. That parses the name as a |StringNumericLiteral| (§7.1.4.1) and adds up its digits. lean-web says what comes out. Here is besides that
only new Lists and Records are left behind (`Adds`), so whoever goes on from there knows all of the store that was there before.
-/

namespace Facts.IndexNumber

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Keys EcmaEngine.ShortcutCorrect.Points
open EcmaEngine.ShortcutCorrect.Dates (eval_field test_is test_compare test_not test_or test_and eval_var evalArgs_one evalArgs_two eval_prim eval_add eval_mul eval_pow eval_modulo eval_record evalAll_cons
  field_new view_int math_int)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' : M.Store} {cx : List Ref} {ag : Ref} {K : List (Frame M.toSorts) → Prop}

/-! ## The value of the digits -/

/-- An operation over a Parse Node gives this value, and changes nothing. -/
def Says (P : Machine.Program) (H : HostOps M) (op : Name) (n : ParseNode) (v : Value M) : Prop :=
  ∀ (σ : M.Store) (t : Ref), Does P H σ op t n fun w σ' => w = v ∧ σ' = σ

section
variable (names : HasNames P)
include names

theorem digit_says {table : List (Name × Nat)} (say : (table.all fun (alt, n) => saysNumber alt n) = true) {i a p x y d : Nat} {s : Bool} {ks cs : List ParseNode}
    (h : find? a table = some d) : Says P H n%"MV" (.node i a p s x y ks cs) (Prim.nat d) := by
  have say := List.all_eq_true.1 say _ (mem_of_find? h)
  simp only [saysNumber, Bool.and_eq_true, List.contains_iff_mem] at say
  obtain ⟨ha, say⟩ := say
  split at say
  case h_2 => cases say
  next proc o hr =>
  simp only [Bool.and_eq_true, List.contains_iff_mem] at say
  obtain ⟨hp, say⟩ := say
  unfold isNumber at say
  split at say
  case h_2 => cases say
  next q hq =>
  split at say
  case h_2 => cases say
  next st m hparams hcode =>
  simp only [Bool.and_eq_true, Nat.beq_eq] at say
  obtain ⟨rfl, hid⟩ := say
  obtain ⟨table, ht, hf, _⟩ := names.rule (by decide) ha hr
  have hd : P.def? proc = some (.proc { q with shortcut := none }) := by rw [names.steps proc hp, hq]; rfl
  intro σ t
  refine ⟨rfl, table, _, _, _, [.node t (.node i a p s x y ks cs)], ht, findRule_own hf rfl, hd, ?_, rfl, ?_⟩
  · show bindArgs false q.params _ σ = _; rw [hparams]; rfl
  · show Returns P H σ q.id 0 _ _
    rw [hid]
    refine .ret (p := st) (e := .lit (.math (.ofNat m) 1)) ?_ (fun _ => rfl) (.refl _) ⟨rfl, rfl⟩
    unfold Machine.fetch
    rw [hd]
    show nth? q.code.toList 0 = _
    rw [hcode]; rfl

/-- MV of |DecimalDigits| (§12.9.3.1). -/
theorem decimal_says : ∀ (n : ParseNode) (v : Nat), decimalOf n = some v → (∃ i a p s x y ks, n = .node i a p s x y ks []) ∧ Says P H n%"MV" n (Prim.nat v)
  | .node i a p s x y [d] [], v, h => by
    refine ⟨⟨_, _, _, _, _, _, _, rfl⟩, ?_⟩
    unfold decimalOf at h
    split at h
    · next hb =>
      obtain rfl := Nat.eq_of_beq_eq_true hb
      obtain ⟨_, _, _, _, _, _, _, _, rfl, hd⟩ := digit_of h
      exact fun σ t => does_only names (by decide) (by decide) rfl (.inl rfl) (digit_says names decimals_say hd σ t)
    · cases h
  | .node i a p s x y [ds, d] [], v, h => by
    refine ⟨⟨_, _, _, _, _, _, _, rfl⟩, ?_⟩
    unfold decimalOf at h
    split at h
    · next n m hb hn hm =>
      cases h
      obtain rfl := Nat.eq_of_beq_eq_true hb
      obtain ⟨⟨_, _, _, _, _, _, _, rfl⟩, ih₁⟩ := decimal_says ds n hn
      obtain ⟨_, _, _, _, _, _, _, _, rfl, hd⟩ := digit_of hm
      intro σ t
      have at_ := names.fetch (a := n%"MV@DecimalDigits.2") (by decide)
      refine does_rule names (proc := n%"MV@DecimalDigits.2") (kids := [0, 1]) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl ?_
      refine .sdo (at_ 0) rfl (ih₁ σ t) fun v σ₁ _ ⟨e, k⟩ => ?_
      subst e; subst k
      refine .eval (at_ 1) (fun E => rfl) (.refl _) (.sdo (at_ 2) rfl (digit_says names decimals_say hd σ₁ t) fun v σ₂ _ ⟨e, k⟩ => ?_)
      subst e; subst k
      exact .ret (at_ 3) (fun E => rfl) (.refl _) ⟨rfl, rfl⟩
    · cases h
  | .absent, _, h | .term _ _, _, h | .node _ _ _ _ _ _ [] _, _, h | .node _ _ _ _ _ _ [_] (_ :: _), _, h | .node _ _ _ _ _ _ [_, _] (_ :: _), _, h |
    .node _ _ _ _ _ _ (_ :: _ :: _ :: _) _, _, h => by unfold decimalOf at h; cases h

end

section
variable (has : HasKeys P)
include has

/-- StringNumericValue of decimal digits (§7.1.4.1.2). -/
theorem whole_says (bits : 64 ≤ M.limits.bigIntBits) {n : ParseNode} {v : Nat} (h : wholeOf n = some v) (hv : v < 4294967296) (σ : M.Store) (t : Ref) :
    Does P H σ n%"StringNumericValue" t n fun w σ' => w = .num (M.numOf (.int v)) ∧ σ' = σ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ds, h, rfl⟩ := whole_is h
  have at_ := has.names.fetch (a := n%"StringNumericValue@StrUnsignedDecimalLiteral.4") (by decide)
  have digits := decimal_says (H := H) has.names ds v h
  obtain ⟨⟨_, _, _, _, _, _, _, rfl⟩, digits⟩ := digits
  have rounded (σ : M.Store) : Returns P H σ n%"RoundMVResult" 0 (initialLocals [Dates.int v] 4) fun w σ' => w = .num (M.numOf (.int v)) ∧ σ' = σ := by
    have at_ := has.fetch (a := n%"RoundMVResult") (by decide)
    refine .yes (at_ 0) (fun E => ?_) (.ret (at_ 1) (fun E => rfl) (.refl _) ⟨rfl, rfl⟩)
    obtain ⟨b, hb, hx⟩ := DecimalCorrect.hasAtMostDigits_spec (a := .int v) (q := (v : Int)) rfl (count := 20) (by decide)
    have few : b = true := hx.2 ⟨v, 0, by rw [Rat.zpow_zero, Rat.mul_one], by rw [Int.natAbs_natCast]; exact Nat.lt_trans hv (by decide)⟩
    show Res.ofExcept σ (match (Math.int v).hasAtMostDigits 20 with | some b => .ok b | none => badTest) = _
    rw [hb, few]; rfl
  have unsigned (σ : M.Store) {i₄ p₄ x₄ y₄ : Nat} {s₄ : Bool} {i₅ a₅ p₅ x₅ y₅ : Nat} {s₅ : Bool} {ks₅ : List ParseNode}
      (digits : Says P H n%"MV" (.node i₅ a₅ p₅ s₅ x₅ y₅ ks₅ []) (Prim.nat v)) :
      Does P H σ n%"StringNumericValue" t (.node i₄ n%"StrUnsignedDecimalLiteral.4" p₄ s₄ x₄ y₄ [.node i₅ a₅ p₅ s₅ x₅ y₅ ks₅ [], .absent] []) fun w σ' => w = .num (M.numOf (.int v)) ∧ σ' = σ := by
    refine does_rule has.names (proc := n%"StringNumericValue@StrUnsignedDecimalLiteral.4") (kids := [0, 1]) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl ?_
    refine .sdo (at_ 0) rfl (digits σ t) fun w σ₁ _ ⟨e, k⟩ => ?_
    subst e; subst k
    refine .no (at_ 1) (fun E => rfl) (.eval (at_ 4) (v := Dates.int 0) (fun E => rfl) (.refl _) ?_)
    refine .call (at_ 5) (vs := [Dates.int v]) (fun E => ?_) (has.steps n%"RoundMVResult" (by decide)) rfl ⟨rfl, rounded σ₁⟩ fun w σ₂ _ ⟨e, k⟩ => ?_
    · refine evalArgs_one ?_ rfl
      have : (Dates.int (v : Int) : Value M) = Dates.int ((v : Int) * 10 ^ 0) := by rw [Int.pow_zero, Int.mul_one]
      rw [this]
      exact eval_mul rfl (eval_pow (a := 10) (n := 0) (by decide) bits rfl rfl)
    · subst e; subst k
      exact .ret (at_ 6) (fun E => rfl) (.refl _) ⟨rfl, rfl⟩
  have at₂ := has.names.fetch (a := n%"StringNumericValue@StringNumericLiteral.2") (by decide)
  refine does_rule has.names (proc := n%"StringNumericValue@StringNumericLiteral.2") (kids := [1]) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl ?_
  refine .sdo (at₂ 0) rfl (does_only has.names (by decide) (by decide) rfl (.inl rfl) (does_only has.names (by decide) (by decide) rfl (.inl rfl) (unsigned σ digits))) fun w σ₁ _ ⟨e, k⟩ => ?_
  subst e; subst k
  exact .ret (at₂ 1) (fun E => rfl) (.refl _) ⟨rfl, rfl⟩

/-! ## The code points of digits (§11.1.5) -/

/-- CodePointAt (§11.1.4) of a code unit that is no half of a code point. -/
theorem unit_at {s : M.Str} {i u : Nat} (h : (M.strUnits s)[i]? = some u) (small : u < 0xD800) : EndsIn P H cx ag σ n%"CodePointAt" [.str s, Prim.nat i] fun v σ' =>
    Adds σ σ' ∧ ∃ r, v = .record r ∧ M.field σ' r n%"CodePoint" = Prim.nat u ∧ M.field σ' r n%"CodeUnitCount" = Prim.nat 1 := by
  have at_ := has.points.fetch (a := n%"CodePointAt") (by decide)
  have lt : i < (M.strUnits s).length := (List.getElem?_eq_some_iff.1 h).1
  have lead : isLeading u = false := Bool.eq_false_iff.2 fun h => by have : u / 1024 = 54 := Nat.eq_of_beq_eq_true h; omega
  have trail : isTrailing u = false := Bool.eq_false_iff.2 fun h => by have : u / 1024 = 55 := Nat.eq_of_beq_eq_true h; omega
  refine ⟨_, has.points n%"CodePointAt" (by decide), rfl, rfl, .eval (at_ 0) (v := Prim.nat (M.strLength s)) (fun E _ => rfl) (.assert (at_ 1) (fun E _ => ?_) ?_)⟩
  · refine test_and (b := true) (b' := true) (σ₁ := σ) (σ₂ := σ) ?_ (fun _ => ?_) nofun
    · exact (test_compare .ge (a := i) (b := 0) rfl rfl).trans (congrArg (Res.ok · σ) (decide_eq_true (by omega)))
    · exact (test_compare .lt (a := i) (b := M.strLength s) rfl rfl).trans (congrArg (Res.ok · σ) (decide_eq_true (by rw [M.laws.strLength_eq]; omega)))
  refine .eval (at_ 2) (v := Prim.nat u) (σ' := σ) (fun E _ => ?_) (.eval (at_ 3) (v := Prim.nat u) (σ' := σ) (fun E _ => rfl) ?_)
  · show (match M.strUnit s i with | some u => Prim.pure (Prim.nat u) σ | none => _) = _
    rw [M.laws.strUnit_eq, h]; rfl
  refine .yes (at_ 4) (fun E _ => test_not (b := false) (test_unit rfl ?_)) (.ret (at_ 5) (fun E _ => eval_record (vs := [Prim.nat u, Prim.nat 1, .bool false]) rfl rfl) ⟨.record .none _ _, _, rfl,
    field_new (names := [n%"CodePoint", n%"CodeUnitCount", n%"IsUnpairedSurrogate"]) (vs := [Prim.nat u, Prim.nat 1, .bool false]) (by decide) (Nat.le_refl 3) _,
    field_new (names := [n%"CodePoint", n%"CodeUnitCount", n%"IsUnpairedSurrogate"]) (vs := [Prim.nat u, Prim.nat 1, .bool false]) (by decide) (Nat.le_refl 3) _⟩)
  have h₁ := leading_is (σ := σ) E u
  have h₂ := trailing_is (σ := σ) E u
  rw [lead] at h₁; rw [trail] at h₂
  show (match isA E σ (.kind .leadingSurrogate) (Prim.nat u) with | true => true | false => match isA E σ (.kind .trailingSurrogate) (Prim.nat u) with | true => true | false => false) = _
  rw [h₁, h₂]

/-- The loop of StringToCodePoints over code units that are no halves: the List `r` has those before the place `i`. Nothing was at `r` in the store `σ₀` that it began with. -/
theorem units_loop {σ₀ : M.Store} {s : M.Str} {r : Ref} (small : ∀ u ∈ M.strUnits s, u < 0xD800) (new : M.contents σ₀ r = .none M.toSorts) :
    ∀ (left i : Nat) (σ : M.Store) (L : Locals M), i + left = (M.strUnits s).length → Adds σ₀ σ → M.kind σ r ≠ none → M.elems σ r = ((M.strUnits s).take i).map Prim.nat →
      L.size = 6 → local? L 0 = .str s → local? L 1 = .list r → local? L 2 = Prim.nat (M.strLength s) → local? L 3 = Prim.nat i →
      Ends P H cx ag K σ n%"StringToCodePoints" 3 L fun v σ' => Adds σ₀ σ' ∧ v = .list r ∧ M.kind σ' r ≠ none ∧ M.elems σ' r = (M.strUnits s).map Prim.nat
  | left, i, σ, L, hi, adds, there, he, hs, h0, h1, h2, h3 => by
    have at_ := has.points.fetch (a := n%"StringToCodePoints") (by decide)
    have asks : ∀ E : Env M, test E L (.compare .lt (.var 3) (.var 2)) σ = .ok (decide (i < (M.strUnits s).length)) σ := fun E =>
      (test_compare .lt (a := i) (b := M.strLength s) (eval_var h3 nofun) (eval_var h2 nofun)).trans (congrArg (Res.ok · σ) (by rw [M.laws.strLength_eq, decide_eq_decide]; omega))
    cases left with
    | zero =>
      refine .no (at_ 3) (fun E _ => (asks E).trans (by rw [decide_eq_false (by omega)])) (.ret (at_ 8) (fun E _ => eval_var h1 nofun) ⟨adds, rfl, there, ?_⟩)
      rw [he, List.take_of_length_le (by omega)]
    | succ left =>
      have less : i < (M.strUnits s).length := by omega
      have unit := List.getElem?_eq_getElem less
      refine .yes (at_ 3) (fun E _ => (asks E).trans (by rw [decide_eq_true less])) (.gives (at_ 4) (vs := [.str s, Prim.nat i]) (fun E _ => ?_) (unit_at has unit (small _ (List.getElem_mem less)))
        fun v σ₁ ⟨adds₁, d, e, hc, hn⟩ => ?_)
      · show prependTo (local? L 0) (prependTo (local? L 3) (.ok [] σ)) = _
        rw [h0, h3]; rfl
      subst e
      have same := adds₁.keeps r (there_of_kind there)
      have there₁ : M.kind σ₁ r ≠ none := by rw [show M.kind σ₁ r = M.kind σ r from congrArg Contents.kind same]; exact there
      have pushed := M.laws.push_eq σ₁ r (Prim.nat (M.strUnits s)[i]) there₁
      have h1' : local? (setLocal L 4 (.record d)) 1 = .list r := (local?_apart _ (by decide)).trans h1
      have h4 : local? (setLocal L 4 (.record d)) 4 = .record d := local?_same _ (by rw [hs]; decide)
      refine .act (at_ 5) (vs := [Prim.nat (M.strUnits s)[i], .list r]) (σ' := M.push σ₁ r (Prim.nat (M.strUnits s)[i])) (fun E _ => ?_) (fun E _ => rfl) ?_
      · refine evalArgs_one (eval_field (eval_var h4 nofun) hc nofun) ?_
        show prependTo (local? (setLocal L 4 (.record d)) 1) (.ok [] σ₁) = _
        rw [h1']; rfl
      have hd' : M.field (M.push σ₁ r (Prim.nat (M.strUnits s)[i])) d n%"CodeUnitCount" = Prim.nat 1 := by
        have : M.fields (M.push σ₁ r (Prim.nat (M.strUnits s)[i])) d = M.fields σ₁ d := by
          show (M.contents _ d).fields = _
          rw [pushed d]; split
          · next e => subst e; rfl
          · rfl
        rw [M.laws.fields_eq, this, ← M.laws.fields_eq]; exact hn
      refine .eval (at_ 6) (v := Prim.nat (i + 1)) (σ' := M.push σ₁ r (Prim.nat (M.strUnits s)[i])) (fun E _ => ?_) (.loop (at_ 7) ?_)
      · exact eval_add (a := i) (b := (1 : Nat)) (eval_var ((local?_apart _ (by decide)).trans h3) nofun) (eval_field (eval_var h4 nofun) hd' nofun)
      refine units_loop small new left (i + 1) _ _ (by omega) ((adds.trans adds₁).element new there₁ _) ?_ ?_ (by rw [size_setLocal, size_setLocal, hs]) ?_ ?_ ?_ ?_
      · show (M.contents _ r).kind ≠ none
        rw [pushed r, ite_eq_left rfl]; exact there₁
      · show (M.contents _ r).elems = _
        rw [pushed r, ite_eq_left rfl, List.take_succ_eq_append_getElem less, List.map_append, ← he]
        exact congrArg (· ++ [Prim.nat (M.strUnits s)[i]]) (congrArg Contents.elems same)
      · exact (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h0)
      · exact (local?_apart _ (by decide)).trans h1'
      · exact (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h2)
      · exact local?_same _ (by rw [size_setLocal, hs]; decide)

/-- StringToCodePoints (§11.1.5) of code units that are no halves: these code units. -/
theorem units_of {s : M.Str} (small : ∀ u ∈ M.strUnits s, u < 0xD800) :
    EndsIn P H cx ag σ n%"StringToCodePoints" [.str s] fun v σ' => Adds σ σ' ∧ ∃ r, v = .list r ∧ M.kind σ' r ≠ none ∧ M.elems σ' r = (M.strUnits s).map Prim.nat := by
  have at_ := has.points.fetch (a := n%"StringToCodePoints") (by decide)
  obtain ⟨r, σ₁, h₁, l₁⟩ := newList_makes σ ([] : List (Value M))
  have made := (l₁.2 r).trans (ite_eq_left rfl)
  refine ⟨_, has.points n%"StringToCodePoints" (by decide), rfl, rfl, .eval (at_ 0) (v := .list r) (σ' := σ₁) (fun E _ => h₁) (.eval (at_ 1) (v := Prim.nat (M.strLength s)) (fun E _ => rfl)
    (.eval (at_ 2) (v := Prim.nat 0) (fun E _ => rfl) ?_))⟩
  exact (units_loop (K := anywhere) has small l₁.1 (M.strUnits s).length 0 σ₁ _ (Nat.zero_add _) (.one h₁) (by show (M.contents σ₁ r).kind ≠ none; rw [made]; exact nofun)
    (by show (M.contents σ₁ r).elems = _; rw [made]; rfl) rfl rfl rfl rfl rfl).imp fun v σ' ⟨adds, e, there, he⟩ => ⟨adds, r, e, there, he⟩

/-! ## The number (§7.1.4, §7.1.7) -/

/-- ParseText (§11.1.6) of an array index, which the parser finds to be decimal digits. -/
theorem parses {s : M.Str} {i n : Nat} {root : ParseNode} (hi : Prim.arrayIndex? s = some i) (hp : P.parser.parse n%"StringNumericLiteral" 0 false (M.strUnits s) = .ok root)
    (hw : wholeOf root = some n) :
    Ends P H cx ag (noStrictEval P) σ n%"ParseText" 0 (initialLocals [.str s, .enum n%"StringNumericLiteral"] 8) fun v σ' => Adds σ σ' ∧ ∃ t, v = .node t root := by
  have at_ := has.fetch (a := n%"ParseText") (by decide)
  have digits := digits_of_index hi
  obtain ⟨same₁, same₂⟩ := encode_digits _ digits
  refine .yes (at_ 0) (fun E _ => rfl) (.gives (at_ 1) (vs := [.str s]) (fun E _ => rfl) (units_of has fun u hu => by have := digits u hu; omega) fun v σ₁ ⟨adds, r, e, _, hl⟩ => ?_)
  subst e
  let t := (M.alloc σ₁ n%"Source Text" [(n%"Text", .text (M.strOfUnits (M.strUnits s)))]).1
  let σ₂ := (M.alloc σ₁ n%"Source Text" [(n%"Text", .text (M.strOfUnits (M.strUnits s)))]).2
  let σ₃ := M.setField σ₂ t n%"Root" (.node t root)
  have new : M.contents σ₁ t = .none M.toSorts := M.laws.alloc_new ..
  have made : M.contents σ₂ t = { Contents.none M.toSorts with kind := some n%"Source Text", fields := present [(n%"Text", .text (M.strOfUnits (M.strUnits s)))] } := by
    rw [M.laws.alloc_contents ..]; exact ite_eq_left rfl
  have adds₃ : Adds σ₁ σ₃ := .field (.record .none _ _) new (by rw [show M.kind σ₂ t = _ from congrArg Contents.kind made]; exact nofun) _ _
  refine .eval (at_ 2) (v := .node t root) (σ' := σ₃) (fun E hE => ?_) ?_
  · show (match Prim.codePointsVal σ₁ (.list r) with
      | some cps => match isUnitPattern n%"StringNumericLiteral" || Prim.codePointsOf (Prim.encode cps) == cps with
        | true => parseText E (M.strOfUnits (Prim.encode cps)) n%"StringNumericLiteral" σ₁
        | false => _
      | none => _) = _
    rw [show Prim.codePointsVal σ₁ (.list r) = some (M.strUnits s) from (congrArg Prim.unitsOfVals hl).trans (unitsOfVals_nat _)]
    simp only [same₁, same₂, beq_self_eq_true, Bool.or_true]
    unfold parseText
    rw [M.laws.strUnits_of _ (M.laws.strUnits_lt s), hE.prog, show isStrictEval P E.callers = false from hE.callers]
    show (match P.parser.parse n%"StringNumericLiteral" 0 false (M.strUnits s) with | .ok root => _ | .error (.syntaxError _) => _ | .error (.unsupported what) => _ | .error .limit => _) = _
    rw [hp]
  refine .no (at_ 3) (fun E _ => rfl) (.eval (at_ 6) (v := .rest []) (σ' := σ₃) (fun E hE => ?_) ?_)
  · show Res.ok (Val.rest (earlyErrorClosures E.prog t (root.earlyErrorNodes false []))) σ₃ = _
    rw [hE.prog, no_errors_in_whole has t hw]
  obtain ⟨r₂, σ₄, h₄, l₄⟩ := newList_makes σ₃ ([] : List (Value M))
  refine .eval (at_ 7) (v := .list r₂) (σ' := σ₄) (fun E _ => h₄) (.past (at_ 8) rfl (.yes (at_ 13) (fun E _ => ?_) (.jump (at_ 14) (.eval (at_ 16) (v := .node t root) (σ' := σ₄) (fun E _ => rfl)
    (.yes (at_ 17) (fun E _ => rfl) (.ret (at_ 18) (σ' := σ₄) (fun E _ => rfl) ⟨(adds.trans adds₃).trans (.one h₄), t, rfl⟩))))))
  show Res.ok (Nat.beq (M.length σ₄ r₂) 0) σ₄ = _
  rw [M.laws.length_eq, (IsList.of l₄).2]; rfl

/-- StringToNumber (§7.1.4.1.1) of an array index. -/
theorem number_of {s : M.Str} {i n : Nat} {root : ParseNode} (bits : 64 ≤ M.limits.bigIntBits) (hi : Prim.arrayIndex? s = some i)
    (hp : P.parser.parse n%"StringNumericLiteral" 0 false (M.strUnits s) = .ok root) (hw : wholeOf root = some n) (hn : n < 4294967296) :
    EndsIn P H cx ag σ n%"StringToNumber" [.str s] fun v σ' => Adds σ σ' ∧ v = .num (M.numOf (.int n)) := by
  have at_ := has.fetch (a := n%"StringToNumber") (by decide)
  refine ⟨_, has.steps n%"StringToNumber" (by decide), rfl, rfl, .call (K' := noStrictEval P) (at_ 0) (vs := [.str s, .enum n%"StringNumericLiteral"]) (fun E _ => rfl)
    (has.steps n%"ParseText" (by decide)) rfl rfl (fun _ _ _ => rfl) (parses has hi hp hw) fun v σ₁ ⟨adds, t, e⟩ => ?_⟩
  subst e
  refine .no (at_ 1) (fun E _ => rfl) (.sdo (at_ 3) (n := root) rfl (whole_says has bits hw hn σ₁ t) fun v σ₂ _ ⟨e, k⟩ => ?_)
  subst e; subst k
  exact .ret (at_ 4) (fun E _ => rfl) ⟨adds, rfl⟩

/-- ToNumber (§7.1.4) of an array index. -/
theorem to_number {s : M.Str} {i n : Nat} {root : ParseNode} (bits : 64 ≤ M.limits.bigIntBits) (hi : Prim.arrayIndex? s = some i)
    (hp : P.parser.parse n%"StringNumericLiteral" 0 false (M.strUnits s) = .ok root) (hw : wholeOf root = some n) (hn : n < 4294967296) :
    EndsIn P H cx ag σ n%"ToNumber" [.str s] fun v σ' => Adds σ σ' ∧ v = .normal (.num (M.numOf (.int n))) := by
  have at_ := has.fetch (a := n%"ToNumber") (by decide)
  refine ⟨_, has.steps n%"ToNumber" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => rfl) (.no (at_ 2) (fun E _ => rfl) (.no (at_ 4) (fun E _ => rfl) (.no (at_ 6) (fun E _ => rfl)
    (.no (at_ 8) (fun E _ => rfl) (.yes (at_ 10) (fun E _ => rfl) (.gives (at_ 11) (fun E _ => rfl) (number_of has bits hi hp hw hn) fun v σ₁ ⟨adds, e⟩ => ?_))))))⟩
  subst e
  exact .ret (at_ 12) (fun E _ => rfl) ⟨adds, rfl⟩

/-- ToUint32 (§7.1.7), when ToNumber gives a number that it has: this number. -/
theorem to_uint32 {v : Value M} {n : Nat} (bits : 64 ≤ M.limits.bigIntBits) (hn : n < 4294967296)
    (number : ∀ {cx : List Ref} {ag : Ref} {σ : M.Store}, EndsIn P H cx ag σ n%"ToNumber" [v] fun w σ' => Adds σ σ' ∧ w = .normal (.num (M.numOf (.int n)))) (there : v ≠ .absent) :
    EndsIn P H cx ag σ n%"ToUint32" [v] fun w σ' => Adds σ σ' ∧ w = .normal (.num (M.numOf (.int n))) := by
  have at_ := has.fetch (a := n%"ToUint32") (by decide)
  have small : (n : Int).natAbs ≤ 2 ^ 53 := by rw [Int.natAbs_natCast]; exact Nat.le_trans (Nat.le_of_lt hn) (by decide)
  refine ⟨_, has.steps n%"ToUint32" (by decide), rfl, rfl, .gives (at_ 0) (vs := [v]) (fun E _ => evalArgs_one (eval_var rfl there) rfl) number fun w σ₁ ⟨adds, e⟩ => ?_⟩
  subst e
  refine .unwrap (at_ 1) rfl (.branch (at_ 2) (b := isZero (M.numOf (.int n))) (fun E _ => ?_) (fun zero => ?_) fun _ => ?_)
  · refine (test_or (b := false) (b' := isZero (M.numOf (.int n))) (test_not (b := true) ?_) ?_).trans (by rw [Bool.false_or])
    · show Res.ofExcept σ₁ (match M.numView (M.numOf (.int n)) with | .real _ | .negZero => Except.ok true | _ => _) = _
      rw [view_int small]; rfl
    · exact congrArg (Res.ok · σ₁) (isAmong_zeros _)
  · have : (n : Int) = 0 := by
      unfold isZero at zero
      rw [Bool.or_eq_true, M.laws.numIs_iff, M.laws.numIs_iff, view_int small, view_int (n := 0) (by decide), M.laws.numView_negZero] at zero
      rcases zero with zero | zero
      · injection zero with zero; exact Rat.intCast_inj.1 zero
      · cases zero
    exact .ret (at_ 3) (fun E _ => rfl) ⟨adds, by rw [this]; rfl⟩
  · refine .eval (at_ 4) (v := Dates.int n) (σ' := σ₁) (fun E _ => ?_) (.eval (at_ 5) (v := Dates.int n) (σ' := σ₁) (fun E _ => ?_) (.ret (at_ 6) (σ' := σ₁) (fun E _ => rfl) ⟨adds, rfl⟩))
    · have whole : eval E (setLocal (setLocal (initialLocals [v] 5) 4 (.normal (.num (M.numOf (.int n))))) 1 (.num (M.numOf (.int n)))) (.prim .toMath [.var 1]) σ₁ = .ok (Dates.int n) σ₁ := by
        show Prim.defined (M.numMath (M.numOf (.int n))) σ₁ = _
        rw [math_int small]; rfl
      rw [eval_prim (evalArgs_one whole rfl)]; rfl
    · refine (eval_modulo (a := n) (b := 4294967296) (by decide) rfl (eval_pow (a := 2) (n := 32) (by decide) bits rfl rfl)).trans ?_
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]

/-- ToUint32 (§7.1.7) of the text of an array index, as the program's parser finds it. -/
theorem index_of {s : M.Str} {n : Nat} (h : parsedIndex P s = some n) : EndsIn P H cx ag σ n%"ToUint32" [.str s] fun v σ' => Adds σ σ' ∧ v = .normal (.num (M.numOf (.int n))) := by
  obtain ⟨bits, hn, i, root, hi, hp, hw⟩ := parsedIndex_is h
  exact to_uint32 has bits hn (to_number has bits hi hp hw hn) nofun

/-- ToUint32 (§7.1.7) of a Number that is one of its results: that Number. -/
theorem uint32_of_number (bits : 64 ≤ M.limits.bigIntBits) {n : Nat} (hn : n < 4294967296) :
    EndsIn P H cx ag σ n%"ToUint32" [.num (M.numOf (.int n))] fun v σ' => Adds σ σ' ∧ v = .normal (.num (M.numOf (.int n))) := by
  refine to_uint32 has bits hn (fun {cx ag σ} => ?_) nofun
  have at_ := has.fetch (a := n%"ToNumber") (by decide)
  exact ⟨_, has.steps n%"ToNumber" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => rfl) (.ret (at_ 1) (fun E _ => rfl) ⟨.none, rfl⟩)⟩

end

end Facts.IndexNumber
