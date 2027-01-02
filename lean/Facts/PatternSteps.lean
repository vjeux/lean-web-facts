import Ecma.Gen.Es2026.AnnexB.Program
import Facts.CodePoints
import Facts.Matching
import Facts.Pattern

/-!
# The standard's closures do what `Pattern.run` says

The standard compiles a pattern to closures that call each other, and that go back where one way leads nowhere (§22.2.2). `Shape` says which closure stands for which `Pattern`, and `runs` is the theorem: a
call of such a closure at a place of a text, with a continuation that does what `k` says, gives what `Pattern.run` gives with `k`. That is so for every text and for every continuation, since a closure only
hands its continuation on. Nothing is left behind but new Lists and Records.
-/

namespace Facts.PatternSteps

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Dates Facts.Matching

/-- The algorithms of these closures. -/
def compiled : List AlgId := [n%"MatchSequence#01", n%"MatchSequence#01#01", n%"EmptyMatcher#01", n%"CharacterSetMatcher#01", n%"Canonicalize", n%"HasEitherUnicodeFlag", n%"MatchTwoAlternatives#01",
  n%"CompileAssertion@Assertion.1#01", n%"CompileAssertion@Assertion.2#01", n%"RepeatMatcher", n%"RepeatMatcher#01", n%"CodePointsToString", n%"UTF16EncodeCodePoint"]

/-- The closure of a quantifier. With Annex B the grammar has other alternatives there, and so it has another name. -/
def repeating : List AlgId := [n%"CompileSubpattern@Term.3#01", n%"CompileSubpattern@Term.6#01"]

literal_program Steps := lower Ecma.Gen.Es2026.program parser for compiled
literal_program Plain := lower Ecma.Gen.Es2026.program parser for [n%"CompileSubpattern@Term.3#01"]
literal_program AnnexB := lower Ecma.Gen.Es2026.AnnexB.program parser for [n%"CompileSubpattern@Term.6#01"]

/-- A program has these steps as the standard has them. -/
def HasPatterns (P : Machine.Program) : Prop := ∀ a ∈ compiled, P.def? a = (Steps.def? a).map Def.plain

/-- And under this name those of a quantifier. -/
def Repeats (P : Machine.Program) (name : AlgId) : Prop :=
  (name = n%"CompileSubpattern@Term.3#01" ∧ P.def? name = (Plain.def? name).map Def.plain) ∨ (name = n%"CompileSubpattern@Term.6#01" ∧ P.def? name = (AnnexB.def? name).map Def.plain)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' : M.Store} {cx : List Ref} {ag : Ref}

theorem HasPatterns.encoding (has : HasPatterns P) : CodePoints.HasEncoding P := fun a ha => by
  rw [has a (by revert ha; revert a; decide)]
  rcases List.mem_cons.1 ha with rfl | ha
  · rfl
  · rw [List.mem_singleton.1 ha]; rfl

theorem HasPatterns.fetch (has : HasPatterns P) {a : AlgId} (ha : a ∈ compiled) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Steps a pc := fetch_same (has a ha) pc

/-! ## What a matcher gets and gives -/

/-- A RegExp Record (§22.2.2.1) of a pattern without the flags `m`, `s`, `u` and `v`, and without groups that are remembered. Small letters can count as large ones. -/
structure IsRecord (σ : M.Store) (rer : Ref) (ignoreCase : Bool) : Prop where
  ignoreCase : M.field σ rer n%"IgnoreCase" = .bool ignoreCase
  multiline : M.field σ rer n%"Multiline" = .bool false
  unicode : M.field σ rer n%"Unicode" = .bool false
  unicodeSets : M.field σ rer n%"UnicodeSets" = .bool false
  groups : M.field σ rer n%"CapturingGroupsCount" = Prim.nat 0

theorem IsRecord.keeps {rer : Ref} {i : Bool} (h : IsRecord σ rer i) (hk : Keeps σ σ') : IsRecord σ' rer i :=
  ⟨hk.field h.ignoreCase nofun, hk.field h.multiline nofun, hk.field h.unicode nofun, hk.field h.unicodeSets nofun, hk.field h.groups nofun⟩

/-- The text that is looked at: the List of its code units. -/
structure IsInput (σ : M.Store) (input : Ref) (us : List Nat) : Prop where
  elems : M.elems σ input = us.map Prim.nat
  there : M.contents σ input ≠ .none M.toSorts

theorem IsInput.keeps {input : Ref} {us : List Nat} (h : IsInput σ input us) (hk : Keeps σ σ') : IsInput σ' input us :=
  ⟨(congrArg Contents.elems (hk input h.there)).trans h.elems, by rw [hk input h.there]; exact h.there⟩

/-- A MatchState (§22.2.2.1) at a place of the text, without captures. It and the List of its captures have been made since the store was `σ₀`. -/
structure IsAt (σ₀ σ : M.Store) (v : Value M) (input : Ref) (i : Nat) : Prop where
  state : ∃ r caps, v = .record r ∧ M.contents σ r = stateOf input i caps ∧ M.contents σ caps = listOf [] ∧ M.contents σ₀ r = .none M.toSorts ∧ M.contents σ₀ caps = .none M.toSorts

theorem IsAt.keeps {σ₀ : M.Store} {v : Value M} {input : Ref} {i : Nat} (h : IsAt σ₀ σ v input i) (hk : Keeps σ σ') : IsAt σ₀ σ' v input i := by
  obtain ⟨r, caps, e, hr, hc, new⟩ := h.state
  refine ⟨r, caps, e, (hk r ?_).trans hr, (hk caps ?_).trans hc, new⟩
  · rw [hr]; exact fun e => nomatch congrArg Contents.kind e
  · rw [hc]; exact fun e => nomatch congrArg Contents.kind e

/-- What is new since a later store is new since an earlier one, too. -/
theorem IsAt.before {σ₀ σ₁ : M.Store} {v : Value M} {input : Ref} {i : Nat} (h : IsAt σ₁ σ v input i) (adds : Adds σ₀ σ₁) : IsAt σ₀ σ v input i := by
  obtain ⟨r, caps, e, hr, hc, newR, newC⟩ := h.state
  exact ⟨r, caps, e, hr, hc, adds.empty newR, adds.empty newC⟩

/-- What a matcher returns: *failure*, or a MatchState at the place where the match ends. -/
def Says (σ₀ σ : M.Store) (input : Ref) (v : Value M) : Option Nat → Prop
  | none => v = .enum n%"failure"
  | some e => IsAt σ₀ σ v input e

theorem Says.keeps {σ₀ : M.Store} {v : Value M} {input : Ref} {e : Option Nat} (h : Says σ₀ σ input v e) (hk : Keeps σ σ') : Says σ₀ σ' input v e := by
  cases e with
  | none => exact h
  | some e => exact IsAt.keeps h hk

theorem Says.there {σ₀ : M.Store} {v : Value M} {input : Ref} {e : Option Nat} (h : Says σ₀ σ input v e) : v ≠ .absent := by
  cases e with
  | none => rw [show v = _ from h]; exact nofun
  | some e => obtain ⟨_, _, e, _⟩ := (show IsAt σ₀ σ v input e from h).state; rw [e]; exact nofun

/-- A closure with one parameter, the continuation of a matcher: for each place from `from_` on it gives what `k` says, whenever it is called. -/
def Goes (P : Machine.Program) (H : HostOps M) (cx : List Ref) (ag : Ref) (σ₀ σ : M.Store) (input : Ref) (us : List Nat) (from_ : Nat) (c : Value M) (k : Nat → Option Nat) : Prop :=
  ∃ b caps, c = .closure b caps ∧ ∀ τ, Adds σ τ → ∀ (y : Value M) (j : Nat), from_ ≤ j → j ≤ us.length → IsAt σ₀ τ y input j →
    ClosureEnds P H cx ag τ b (caps ++ [y]) fun v σ' => Adds τ σ' ∧ Says σ₀ σ' input v (k j)

theorem Goes.later {σ₀ : M.Store} {input : Ref} {us : List Nat} {a b : Nat} {c : Value M} {k : Nat → Option Nat} (h : Goes P H cx ag σ₀ σ input us a c k) (adds : Adds σ σ') (le : a ≤ b) :
    Goes P H cx ag σ₀ σ' input us b c k := by
  obtain ⟨f, caps, e, h⟩ := h
  exact ⟨f, caps, e, fun τ ht y j hj hl hy => h τ (adds.trans ht) y j (Nat.le_trans le hj) hl hy⟩

/-- A closure with two parameters, a matcher: at each place it gives what `m` says, with whatever continuation. -/
def Matches (P : Machine.Program) (H : HostOps M) (cx : List Ref) (ag : Ref) (σ : M.Store) (input : Ref) (us : List Nat) (f : Value M) (m : Nat → (Nat → Option Nat) → Option Nat) : Prop :=
  ∃ b caps, f = .closure b caps ∧ ∀ τ, Adds σ τ → ∀ (x : Value M) (i : Nat) (c : Value M) (k : Nat → Option Nat), i ≤ us.length → IsAt σ τ x input i → Goes P H cx ag σ τ input us i c k →
    ClosureEnds P H cx ag τ b (caps ++ [x, c]) fun v σ' => Adds τ σ' ∧ Says σ σ' input v (m i k)

/-- The fields of a MatchState. -/
theorem state_field {r caps input : Ref} {i : Nat} (h : M.contents σ r = stateOf input i caps) (f : Name) :
    M.field σ r f = (find? f [(n%"Input", .list input), (n%"EndIndex", Prim.nat i), (n%"Captures", .list caps)]).getD .absent := by
  rw [M.laws.fields_eq, show M.fields σ r = [(n%"Input", .list input), (n%"EndIndex", Prim.nat i), (n%"Captures", .list caps)] from congrArg Contents.fields h]

/-- An assertion that a value is a MatchState. -/
theorem is_at {σ₀ : M.Store} {E : Env M} {L : Locals M} {x : Nat} {v : Value M} {input : Ref} {i : Nat} (hx : local? L x = v) (h : IsAt σ₀ σ v input i) : test E L (.isA (.var x) (.record n%"MatchState")) σ = .ok true σ := by
  obtain ⟨r, caps, e, hr, _⟩ := h.state
  exact is_state (hx.trans e) (congrArg Contents.kind hr)

/-- An assertion that a value is a closure. -/
theorem is_closure {E : Env M} {L : Locals M} {x : Nat} {b : AlgId} {caps : List (Value M)} (hx : local? L x = .closure b caps) : test E L (.isA (.var x) (.kind .closure)) σ = .ok true σ := by
  show isAOf E _ (readLocal (local? L x) σ) = _
  rw [hx]; rfl

/-! ## The simple ones -/

section
variable (has : HasPatterns P) {input : Ref} {us : List Nat}
include has

/-- EmptyMatcher (§22.2.2.3.2) goes on at the same place. -/
theorem empty_matches : Matches P H cx ag σ input us (.closure n%"EmptyMatcher#01" []) (Pattern.run M.unicode us .empty) := by
  refine ⟨_, _, rfl, fun τ ht x i c k hi hx hc => ?_⟩
  obtain ⟨b, caps, rfl, hc⟩ := hc
  have at_ := has.fetch (a := n%"EmptyMatcher#01") (by decide)
  refine ⟨_, has n%"EmptyMatcher#01" (by decide), rfl, rfl, rfl, .assert (at_ 0) (fun E _ => is_at rfl hx) (.assert (at_ 1) (fun E _ => is_closure rfl) ?_)⟩
  refine ends_value (b := b) (caps := caps) (at_ 2) (vs := [x]) (fun E _ => rfl) (hc τ .none x i (Nat.le_refl _) hi hx) fun v σ' ⟨adds, hv⟩ => ?_
  exact .ret (at_ 3) (fun E _ => eval_var (local?_same _ (Nat.le_refl _)) hv.there) ⟨adds, hv⟩

/-- MatchSequence (§22.2.2.3.4) with the direction forward: the second one goes on where the first one has come to. -/
theorem seq_matches {f g : Value M} {a b : Nat → (Nat → Option Nat) → Option Nat} (hf : Matches P H cx ag σ input us f a) (hg : Matches P H cx ag σ input us g b) :
    Matches P H cx ag σ input us (.closure n%"MatchSequence#01" [f, g]) fun i k => a i fun j => b j k := by
  refine ⟨_, _, rfl, fun τ ht x i c k hi hx hc => ?_⟩
  obtain ⟨fb, fcaps, rfl, hf⟩ := hf
  obtain ⟨gb, gcaps, rfl, hg⟩ := hg
  obtain ⟨cb, ccaps, rfl, _⟩ := id hc
  have at_ := has.fetch (a := n%"MatchSequence#01") (by decide)
  have in_ := has.fetch (a := n%"MatchSequence#01#01") (by decide)
  refine ⟨_, has n%"MatchSequence#01" (by decide), rfl, rfl, rfl, .assert (at_ 0) (fun E _ => is_at rfl hx) (.assert (at_ 1) (fun E _ => is_closure rfl) ?_)⟩
  refine .eval (at_ 2) (v := .closure n%"MatchSequence#01#01" [.closure cb ccaps, .closure gb gcaps]) (σ' := τ) (fun E _ => rfl) ?_
  refine ends_value (b := fb) (caps := fcaps) (at_ 3) (vs := [x, .closure n%"MatchSequence#01#01" [.closure cb ccaps, .closure gb gcaps]]) (fun E _ => rfl) (hf τ ht x i _ (fun j => b j k) hi hx ?_)
    fun v σ' ⟨adds, hv⟩ => .ret (at_ 4) (fun E _ => eval_var (local?_same _ (Nat.le_refl _)) hv.there) ⟨adds, hv⟩
  -- the continuation in between
  refine ⟨_, _, rfl, fun υ hu y j hj hl hy => ⟨_, has n%"MatchSequence#01#01" (by decide), rfl, rfl, rfl, .assert (in_ 0) (fun E _ => is_at rfl hy) ?_⟩⟩
  exact ends_value (b := gb) (caps := gcaps) (in_ 1) (vs := [y, .closure cb ccaps]) (fun E _ => rfl) (hg υ (ht.trans hu) y j _ k hl hy (hc.later hu hj))
    fun v σ' ⟨adds, hv⟩ => .ret (in_ 2) (fun E _ => eval_var (local?_same _ (Nat.le_refl _)) hv.there) ⟨adds, hv⟩

omit has in
/-- Whether something is *failure*. -/
theorem test_failure {σ₀ : M.Store} {E : Env M} {L : Locals M} {x : Nat} {v : Value M} {e : Option Nat} (hx : local? L x = v) (h : Says σ₀ σ input v e) :
    test E L (.not (.is (.var x) (.lit (.enum n%"failure")))) σ = .ok e.isSome σ := by
  cases e with
  | none =>
    obtain rfl : v = .enum n%"failure" := h
    exact (test_not ((test_is (v := .enum n%"failure") (w := .enum n%"failure") (eval_var hx nofun) rfl).trans rfl)).trans rfl
  | some e =>
    obtain ⟨r, _, rfl, _⟩ := (show IsAt σ₀ σ v input e from h).state
    exact (test_not ((test_is (v := .record r) (w := .enum n%"failure") (eval_var hx nofun) rfl).trans rfl)).trans rfl

/-- MatchTwoAlternatives (§22.2.2.3.3): the second one is asked when the first one finds nothing. -/
theorem either_matches {f g : Value M} {a b : Nat → (Nat → Option Nat) → Option Nat} (hf : Matches P H cx ag σ input us f a) (hg : Matches P H cx ag σ input us g b) :
    Matches P H cx ag σ input us (.closure n%"MatchTwoAlternatives#01" [f, g]) fun i k => orElse (a i k) (b i k) := by
  refine ⟨_, _, rfl, fun τ ht x i c k hi hx hc => ?_⟩
  obtain ⟨fb, fcaps, rfl, hf⟩ := hf
  obtain ⟨gb, gcaps, rfl, hg⟩ := hg
  obtain ⟨cb, ccaps, rfl, _⟩ := id hc
  have at_ := has.fetch (a := n%"MatchTwoAlternatives#01") (by decide)
  refine ⟨_, has n%"MatchTwoAlternatives#01" (by decide), rfl, rfl, rfl, .assert (at_ 0) (fun E _ => is_at rfl hx) (.assert (at_ 1) (fun E _ => is_closure rfl) ?_)⟩
  refine ends_value (b := fb) (caps := fcaps) (at_ 2) (vs := [x, .closure cb ccaps]) (fun E _ => rfl) (hf τ ht x i _ k hi hx hc) fun v σ₁ ⟨adds, hv⟩ => ?_
  refine .branch (at_ 3) (fun E _ => test_failure (local?_same _ (show 4 < 6 by decide)) hv) (fun some_ => ?_) fun none_ => ?_
  · refine .ret (at_ 4) (fun E _ => eval_var (local?_same _ (show 4 < 6 by decide)) hv.there) ⟨adds, ?_⟩
    cases h : a i k with
    | none => rw [h] at some_; cases some_
    | some e => rw [h] at hv; show Says σ σ₁ input v (orElse (a i k) (b i k)); rw [h]; exact hv
  · cases h : a i k with
    | some e => rw [h] at none_; cases none_
    | none =>
      refine ends_value (b := gb) (caps := gcaps) (at_ 5) (vs := [x, .closure cb ccaps]) (fun E _ => rfl) (hg σ₁ (ht.trans adds) x i _ k hi (hx.keeps adds.keeps) (hc.later adds (Nat.le_refl _))) fun w σ₂ ⟨adds', hw⟩ => ?_
      exact .ret (at_ 6) (fun E _ => eval_var (local?_same _ (show 5 < 6 by decide)) hw.there) ⟨adds.trans adds', by show Says σ σ₂ input w (orElse (a i k) (b i k)); rw [h]; exact hw⟩

/-- `^` without the flag `m` (§22.2.2.4): it goes on at the beginning of the text only. -/
theorem start_matches {rer : Ref} {ignoreCase : Bool} (rec : IsRecord σ rer ignoreCase) : Matches P H cx ag σ input us (.closure n%"CompileAssertion@Assertion.1#01" [.record rer]) (Pattern.run M.unicode us .start) := by
  refine ⟨_, _, rfl, fun τ ht x i c k hi hx hc => ?_⟩
  obtain ⟨b, caps, rfl, hc⟩ := hc
  obtain ⟨r, cs, rfl, hr, hcs, newR, newC⟩ := id hx.state
  have field := state_field hr
  have at_ := has.fetch (a := n%"CompileAssertion@Assertion.1#01") (by decide)
  refine ⟨_, has n%"CompileAssertion@Assertion.1#01" (by decide), rfl, rfl, rfl, .assert (at_ 0) (fun E _ => is_at rfl hx) (.assert (at_ 1) (fun E _ => is_closure rfl) ?_)⟩
  refine .eval (at_ 2) (v := .list input) (σ' := τ) (fun E _ => eval_field rfl (field _) nofun) (.eval (at_ 3) (v := Prim.nat i) (σ' := τ) (fun E _ => eval_field rfl (field _) nofun) ?_)
  have question (E : Env M) (L : Locals M) (h0 : local? L 0 = .record rer) (h4 : local? L 4 = Prim.nat i) : test E L (.or [.compare .eq (.var 4) (.lit (.math 0 1)),
      .and [.is (.field (.var 0) n%"Multiline") (.lit (.bool true)), .pred .isMatchedBy [.index (.var 3) (.prim .sub [.var 4, .lit (.math 1 1)]), .lit (.nonterminal n%"LineTerminator")]]]) τ =
        .ok (decide (i = 0)) τ := by
    refine (test_or (b := decide (i = 0)) (b' := false) ?_ ?_).trans (by rw [Bool.or_false])
    · exact (test_compare .eq (a := i) (b := 0) (eval_var h4 nofun) rfl).trans (congrArg (Res.ok · τ) (decide_eq_decide.2 (by omega)))
    · exact test_and (b := false) (b' := false) ((test_is (v := .bool false) (w := .bool true) (eval_field (eval_var h0 nofun) (rec.keeps ht.keeps).multiline nofun) rfl).trans rfl) nofun fun _ => rfl
  refine .branch (at_ 4) (fun E _ => question E _ rfl rfl) (fun first => ?_) fun later => ?_
  · have e : i = 0 := of_decide_eq_true first
    refine ends_value (b := b) (caps := caps) (at_ 5) (vs := [.record r]) (fun E _ => rfl) (hc τ .none (.record r) i (Nat.le_refl _) hi hx) fun v σ' ⟨adds, hv⟩ => ?_
    exact .ret (at_ 6) (fun E _ => eval_var (local?_same _ (show 5 < 6 by decide)) hv.there) ⟨adds, by unfold Pattern.run; rw [ite_eq_left e]; exact hv⟩
  · exact .ret (at_ 7) (fun E _ => rfl) ⟨.none, by unfold Pattern.run; rw [ite_eq_right (of_decide_eq_false later)]; rfl⟩

/-- `$` without the flag `m` (§22.2.2.4): it goes on at the end of the text only. -/
theorem stop_matches {rer : Ref} {ignoreCase : Bool} (rec : IsRecord σ rer ignoreCase) (text : IsInput σ input us) :
    Matches P H cx ag σ input us (.closure n%"CompileAssertion@Assertion.2#01" [.record rer]) (Pattern.run M.unicode us .stop) := by
  refine ⟨_, _, rfl, fun τ ht x i c k hi hx hc => ?_⟩
  obtain ⟨b, caps, rfl, hc⟩ := hc
  obtain ⟨r, cs, rfl, hr, hcs, newR, newC⟩ := id hx.state
  have field := state_field hr
  have size : M.length τ input = us.length := by rw [M.laws.length_eq, (text.keeps ht.keeps).elems, List.length_map]
  have at_ := has.fetch (a := n%"CompileAssertion@Assertion.2#01") (by decide)
  refine ⟨_, has n%"CompileAssertion@Assertion.2#01" (by decide), rfl, rfl, rfl, .assert (at_ 0) (fun E _ => is_at rfl hx) (.assert (at_ 1) (fun E _ => is_closure rfl) ?_)⟩
  refine .eval (at_ 2) (v := .list input) (σ' := τ) (fun E _ => eval_field rfl (field _) nofun) (.eval (at_ 3) (v := Prim.nat i) (σ' := τ) (fun E _ => eval_field rfl (field _) nofun)
    (.eval (at_ 4) (v := Prim.nat us.length) (σ' := τ) (fun E _ => ?_) ?_))
  · show Res.ok (Prim.nat (M.length τ input)) τ = _
    rw [size]
  have question (E : Env M) (L : Locals M) (h0 : local? L 0 = .record rer) (h4 : local? L 4 = Prim.nat i) (h5 : local? L 5 = Prim.nat us.length) : test E L (.or [.compare .eq (.var 4) (.var 5),
      .and [.is (.field (.var 0) n%"Multiline") (.lit (.bool true)), .pred .isMatchedBy [.index (.var 3) (.var 4), .lit (.nonterminal n%"LineTerminator")]]]) τ = .ok (decide (i = us.length)) τ := by
    refine (test_or (b := decide (i = us.length)) (b' := false) ?_ ?_).trans (by rw [Bool.or_false])
    · exact (test_compare .eq (a := i) (b := us.length) (eval_var h4 nofun) (eval_var h5 nofun)).trans (congrArg (Res.ok · τ) (decide_eq_decide.2 (by omega)))
    · exact test_and (b := false) (b' := false) ((test_is (v := .bool false) (w := .bool true) (eval_field (eval_var h0 nofun) (rec.keeps ht.keeps).multiline nofun) rfl).trans rfl) nofun fun _ => rfl
  refine .branch (at_ 5) (fun E _ => question E _ rfl rfl rfl) (fun last => ?_) fun sooner => ?_
  · have e : i = us.length := of_decide_eq_true last
    refine ends_value (b := b) (caps := caps) (at_ 6) (vs := [.record r]) (fun E _ => rfl) (hc τ .none (.record r) i (Nat.le_refl _) hi hx) fun v σ' ⟨adds, hv⟩ => ?_
    exact .ret (at_ 7) (fun E _ => eval_var (local?_same _ (show 6 < 7 by decide)) hv.there) ⟨adds, by unfold Pattern.run; rw [ite_eq_left e]; exact hv⟩
  · exact .ret (at_ 8) (fun E _ => rfl) ⟨.none, by unfold Pattern.run; rw [ite_eq_right (of_decide_eq_false sooner)]; rfl⟩

/-! ## What is repeated -/

/-- How often something may be repeated at most, as a value. -/
def mostOf : Option Nat → Value M
  | some n => Prim.nat n
  | none => .math .posInf

/-- The continuation of a round (§22.2.2.3.1, step 2), which begins the next one. -/
def roundCloser (f : Value M) (min : Nat) (max : Option Nat) (greedy : Bool) (x c : Value M) (paren : Nat) : Value M :=
  .closure n%"RepeatMatcher#01" [f, Prim.nat min, mostOf max, .bool greedy, x, c, Prim.nat paren, Prim.nat 0]

/-- RepeatMatcher (§22.2.2.3.1), from a place at which so many rounds are left to go: as `repeated` says. -/
theorem repeat_ends {f : Value M} {m : Nat → (Nat → Option Nat) → Option Nat} {greedy : Bool} {paren : Nat} (hf : Matches P H cx ag σ input us f m) {c : Value M} {k : Nat → Option Nat} :
    ∀ (fuel : Nat) {min : Nat} {max : Option Nat} {i : Nat} {τ : M.Store} {x : Value M}, Adds σ τ → i ≤ us.length → min + (us.length - i) < fuel → IsAt σ τ x input i → Goes P H cx ag σ τ input us i c k →
      EndsIn P H cx ag τ n%"RepeatMatcher" [f, Prim.nat min, mostOf max, .bool greedy, x, c, Prim.nat paren, Prim.nat 0] fun v σ' => Adds τ σ' ∧ Says σ σ' input v (repeated m greedy k fuel min max i)
  | 0, min, max, i, τ, x, _, _, hfuel, _, _ => by omega
  | fuel + 1, min, max, i, τ, x, ht, hi, hfuel, hx, hc => by
    obtain ⟨fb, fcaps, rfl, hf'⟩ := id hf
    obtain ⟨cb, ccaps, rfl, hc'⟩ := id hc
    obtain ⟨r, cs, rfl, hr, hcs, newR, newC⟩ := id hx.state
    have at_ := has.fetch (a := n%"RepeatMatcher") (by decide)
    have in_ := has.fetch (a := n%"RepeatMatcher#01") (by decide)
    have field := state_field hr
    have var {σ : M.Store} {L : Locals M} {x : Nat} {v : Value M} (hx : local? L x = v) (hv : v ≠ .absent) (E : Env M) : eval E L (.var x) σ = .ok v σ := eval_var hx hv
    have same_zero (n : Nat) {σ : M.Store} {E : Env M} {L : Locals M} {x : Nat} (hx : local? L x = Prim.nat n) : test E L (.compare .eq (.var x) (.lit (.math 0 1))) σ = .ok (decide (n = 0)) σ :=
      (test_compare .eq (a := n) (b := 0) (eval_var hx nofun) rfl).trans (congrArg (Res.ok · σ) (decide_eq_decide.2 (by omega)))
    have max_there (max : Option Nat) : (mostOf max : Value M) ≠ .absent := by cases max <;> exact nofun
    -- whether nothing more may come
    have none_left {E : Env M} {L : Locals M} {max : Option Nat} {σ : M.Store} (hx : local? L 2 = mostOf max) : test E L (.compare .eq (.var 2) (.lit (.math 0 1))) σ = .ok (decide (max = some 0)) σ := by
      cases max with
      | some n => exact (same_zero n hx).trans (congrArg (Res.ok · σ) (decide_eq_decide.2 ⟨fun e => by rw [e], fun e => Option.some.inj e⟩))
      | none =>
        show aboutAll (compareTwo .eq) (evalAll E L [.var 2, .lit (.math 0 1)] σ) = _
        rw [evalAll_cons (eval_var hx nofun) (evalAll_cons rfl rfl)]; rfl
    refine ⟨_, has n%"RepeatMatcher" (by decide), rfl, rfl, ?_⟩
    by_cases done : max = some 0
    · -- it goes on behind all rounds
      refine .yes (at_ 0) (fun E _ => (none_left rfl).trans (congrArg (Res.ok · τ) (decide_eq_true done))) ?_
      refine ends_value (b := cb) (caps := ccaps) (at_ 1) (vs := [.record r]) (fun E _ => rfl) (hc' τ .none (.record r) i (Nat.le_refl _) hi hx) fun v σ' ⟨adds, hv⟩ => ?_
      exact .ret (at_ 2) (fun E _ => eval_var (local?_same _ (show 15 < 16 by decide)) hv.there) ⟨adds, by unfold repeated; rw [ite_eq_left done]; exact hv⟩
    have more : max ≠ some 0 := done
    -- the continuation of a round
    let d : Value M := roundCloser (.closure fb fcaps) min max greedy (.record r) (.closure cb ccaps) paren
    let again : Nat → Option Nat := fun j => if min = 0 ∧ j = i then none else repeated m greedy k fuel (min - 1) (max.map (· - 1)) j
    have round : Goes P H cx ag σ τ input us i d again := by
      refine ⟨_, _, rfl, fun υ hu y j hj hl hy => ⟨_, has n%"RepeatMatcher#01" (by decide), rfl, rfl, rfl, .assert (in_ 0) (fun E _ => is_at rfl hy) ?_⟩⟩
      obtain ⟨r', cs', rfl, hr', hcs', _, _⟩ := id hy.state
      have place := state_field hr'
      have begin_ : M.field υ r n%"EndIndex" = Prim.nat i := hu.keeps.field (field _) nofun
      refine .branch (in_ 1) (b := decide (min = 0 ∧ j = i)) (fun E _ => ?_) (fun nothing => ?_) fun something => ?_
      · refine (test_and (b := decide (min = 0)) (b' := decide (j = i)) (same_zero min rfl) (fun _ => ?_) fun _ => rfl).trans (congrArg (Res.ok · υ) (by rw [Bool.decide_and]))
        exact (test_compare .eq (a := j) (b := i) (eval_field rfl (place _) nofun) (eval_field rfl begin_ nofun)).trans (congrArg (Res.ok · υ) (decide_eq_decide.2 (by omega)))
      · exact .ret (in_ 2) (fun E _ => rfl) ⟨.none, by show Says σ υ input _ (again j); unfold again; rw [ite_eq_left (of_decide_eq_true nothing)]; rfl⟩
      have something : ¬ (min = 0 ∧ j = i) := of_decide_eq_false something
      have next (L : Locals M) (hs : L.size = 12) (h0 : local? L 0 = .closure fb fcaps) (h3 : local? L 3 = .bool greedy) (h5 : local? L 5 = .closure cb ccaps) (h6 : local? L 6 = Prim.nat paren)
          (h7 : local? L 7 = Prim.nat 0) (h8 : local? L 8 = .record r') (h9 : local? L 9 = Prim.nat (min - 1)) (h10 : local? L 10 = mostOf (max.map (· - 1))) :
          Ends P H cx ag anywhere υ n%"RepeatMatcher#01" 11 L fun v σ' => Adds υ σ' ∧ Says σ σ' input v (again j) := by
        refine .gives (in_ 11) (vs := [.closure fb fcaps, Prim.nat (min - 1), mostOf (max.map (· - 1)), .bool greedy, .record r', .closure cb ccaps, Prim.nat paren, Prim.nat 0])
          (fun E _ => args_var h0 (args_var h9 (args_var h10 (args_var h3 (args_var h8 (args_var h5 (args_var h6 (args_var h7 rfl))))))))
          (repeat_ends hf fuel (ht.trans hu) hl (by omega) hy (hc.later hu hj)) fun v σ' ⟨adds, hv⟩ => ?_
        refine .ret (in_ 12) (fun E _ => eval_var (local?_same _ (by rw [hs]; decide)) hv.there) ⟨adds, ?_⟩
        show Says σ σ' input v (again j); unfold again; rw [ite_eq_right something]; exact hv
      have most (L : Locals M) (hs : L.size = 12) (h0 : local? L 0 = .closure fb fcaps) (h2 : local? L 2 = mostOf max) (h3 : local? L 3 = .bool greedy) (h5 : local? L 5 = .closure cb ccaps)
          (h6 : local? L 6 = Prim.nat paren) (h7 : local? L 7 = Prim.nat 0) (h8 : local? L 8 = .record r') (h9 : local? L 9 = Prim.nat (min - 1)) :
          Ends P H cx ag anywhere υ n%"RepeatMatcher#01" 7 L fun v σ' => Adds υ σ' ∧ Says σ σ' input v (again j) := by
        cases max with
        | none =>
          refine .yes (in_ 7) (fun E _ => ?_) (.eval (in_ 8) (v := .math .posInf) (fun E _ => rfl) (.jump (in_ 9) (next _ (by rw [size_setLocal, hs]) (by locals) (by locals) (by locals) (by locals) (by locals)
            (by locals) (by locals) (local?_same _ (by rw [hs]; decide)))))
          show aboutAll (compareTwo .eq) (evalAll E L [.var 2, .lit (.infinity false)] υ) = _
          rw [evalAll_cons (eval_var h2 nofun) (evalAll_cons rfl rfl)]; rfl
        | some n =>
          have pos : n ≠ 0 := fun e => more (by rw [e])
          refine .no (in_ 7) (fun E _ => ?_) (.eval (in_ 10) (v := Prim.nat (n - 1)) (σ' := υ) (fun E _ => ?_) (next _ (by rw [size_setLocal, hs]) (by locals) (by locals) (by locals) (by locals) (by locals)
            (by locals) (by locals) (local?_same _ (by rw [hs]; decide))))
          · show aboutAll (compareTwo .eq) (evalAll E L [.var 2, .lit (.infinity false)] υ) = _
            rw [evalAll_cons (eval_var h2 nofun) (evalAll_cons rfl rfl)]; rfl
          · rw [eval_sub (a := n) (b := 1) (eval_var h2 nofun) rfl, show ((n : Nat) : Int) - 1 = ((n - 1 : Nat) : Int) by omega]; rfl
      refine .branch (in_ 3) (b := decide (min = 0)) (fun E _ => same_zero min rfl) (fun zero => ?_) fun pos => ?_
      · have e : min = 0 := of_decide_eq_true zero
        refine .eval (in_ 4) (v := Prim.nat 0) (fun E _ => rfl) (.jump (in_ 5) (most _ rfl rfl rfl rfl rfl rfl rfl rfl ?_))
        rw [e]; rfl
      · have e : min ≠ 0 := of_decide_eq_false pos
        refine .eval (in_ 6) (v := Prim.nat (min - 1)) (σ' := υ) (fun E _ => ?_) (most _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        rw [eval_sub (a := min) (b := 1) rfl rfl, show ((min : Nat) : Int) - 1 = ((min - 1 : Nat) : Int) by omega]; rfl
    refine .no (at_ 0) (fun E _ => (none_left rfl).trans (congrArg (Res.ok · τ) (decide_eq_false more))) ?_
    refine .eval (at_ 3) (v := d) (σ' := τ) (fun E _ => rfl) ?_
    -- the captures are a new List, and it is empty, too
    obtain ⟨cap, τ₁, copied, makes⟩ := extended_makes τ cs ([] : List (Value M))
    have adds₁ : Adds τ τ₁ := .copied .none copied
    have empty : M.contents τ₁ cap = listOf [] := by
      rw [makes.2 cap, ite_eq_left rfl, show M.elems τ cs = [] from congrArg Contents.elems hcs]; rfl
    refine .eval (at_ 4) (v := .list cap) (σ' := τ₁) (fun E _ => ?_) ?_
    · show runPrim .copy E (evalArgs E _ [.field (.var 4) n%"Captures"] τ) = _
      rw [evalArgs_one (v := .list cs) (eval_field (r := r) (e := .var 4) (f := n%"Captures") rfl (field _) nofun) rfl]; exact copied
    -- no capture is inside of what is repeated
    refine .eval (at_ 5) (v := .interval (paren + 1) 0 false) (σ' := τ₁) (fun E _ => ?_) ?_
    · have add (L : Locals M) (h6 : local? L 6 = Prim.nat paren) (h7 : local? L 7 = Prim.nat 0) :
          eval E L (.prim .integersFromTo [.prim .add [.var 6, .lit (.math 1 1)], .prim .add [.var 6, .var 7]]) τ₁ = .ok (.interval (paren + 1) 0 false) τ₁ := by
        rw [eval_prim (evalArgs_two (eval_add (a := paren) (b := 1) (eval_var h6 nofun) rfl) (eval_add (a := paren) (b := 0) (eval_var h6 nofun) (eval_var h7 nofun)))]
        show Prim.pure (.interval _ _ false) τ₁ = _
        rw [show ((paren : Int) + 0 - (paren + 1) + 1).toNat = 0 by omega]; rfl
      exact congrArg elementsOf (add _ rfl rfl)
    refine .past (at_ 6) rfl ?_
    have field₁ (f : Name) {v : Value M} (h : M.field τ r f = v) (hv : v ≠ .absent) : M.field τ₁ r f = v := adds₁.keeps.field h hv
    refine .eval (at_ 9) (v := .list input) (σ' := τ₁) (fun E _ => eval_field rfl (field₁ _ (field _) nofun) nofun) ?_
    refine .eval (at_ 10) (v := Prim.nat i) (σ' := τ₁) (fun E _ => eval_field rfl (field₁ _ (field _) nofun) nofun) ?_
    refine .eval (at_ 11) (fun E _ => eval_record (vs := [.list input, Prim.nat i, .list cap]) rfl (evalAll_cons rfl (evalAll_cons rfl (evalAll_cons rfl rfl)))) ?_
    generalize hy : M.alloc τ₁ n%"MatchState" ([n%"Input", n%"EndIndex", n%"Captures"].zip [.list input, Prim.nat i, .list cap]) = made
    have adds₂ : Adds τ made.2 := by rw [← hy]; exact adds₁.trans (.record .none _ _)
    have at_xr : IsAt σ made.2 (.record made.1) input i := by
      refine ⟨made.1, cap, rfl, ?_, ?_, (ht.trans adds₁).empty (by rw [← hy]; exact M.laws.alloc_new ..), ht.empty makes.1⟩
      · have := M.laws.alloc_contents τ₁ n%"MatchState" ([n%"Input", n%"EndIndex", n%"Captures"].zip [.list input, Prim.nat i, .list cap]) made.1
        rw [hy, ite_eq_left rfl] at this
        exact this
      · have keeps : Keeps τ₁ made.2 := by rw [← hy]; exact .alloc _ _ _
        exact (keeps cap (by rw [empty]; exact fun e => nomatch congrArg Contents.kind e)).trans empty
    -- a call of the matcher with that continuation
    have asks {K : List (Frame M.toSorts) → Prop} {Q : Value M → M.Store → Prop} {pc dst : Nat} {σ₂ : M.Store} {L : Locals M} {p : Notation.StepPath} (adds : Adds τ σ₂) (state : IsAt σ σ₂ (.record made.1) input i)
        (hf₁ : Machine.fetch P n%"RepeatMatcher" pc = some ⟨p, .call dst .value [.var 0, .var 13, .var 8]⟩) (h0 : local? L 0 = .closure fb fcaps) (h13 : local? L 13 = .record made.1) (h8 : local? L 8 = d)
        (next : ∀ v σ', Adds σ₂ σ' ∧ Says σ σ' input v (m i again) → Ends P H cx ag K σ' n%"RepeatMatcher" (pc + 1) (setLocal L dst v) Q) : Ends P H cx ag K σ₂ n%"RepeatMatcher" pc L Q :=
      ends_value (b := fb) (caps := fcaps) hf₁ (vs := [.record made.1, d]) (fun E _ => args_var h0 (args_var h13 (args_var h8 rfl)))
        (hf' σ₂ (ht.trans adds) (.record made.1) i d again hi state (round.later adds (Nat.le_refl _))) next
    -- and one of what comes behind all rounds
    have leaves {K : List (Frame M.toSorts) → Prop} {Q : Value M → M.Store → Prop} {pc dst : Nat} {σ₂ : M.Store} {L : Locals M} {p : Notation.StepPath} (adds : Adds τ σ₂)
        (hf₁ : Machine.fetch P n%"RepeatMatcher" pc = some ⟨p, .call dst .value [.var 5, .var 4]⟩) (h5 : local? L 5 = .closure cb ccaps) (h4 : local? L 4 = .record r)
        (next : ∀ v σ', Adds σ₂ σ' ∧ Says σ σ' input v (k i) → Ends P H cx ag K σ' n%"RepeatMatcher" (pc + 1) (setLocal L dst v) Q) : Ends P H cx ag K σ₂ n%"RepeatMatcher" pc L Q :=
      ends_value (b := cb) (caps := ccaps) hf₁ (vs := [.record r]) (fun E _ => args_var h5 (args_var h4 rfl)) (hc' σ₂ adds (.record r) i (Nat.le_refl _) hi (hx.keeps adds.keeps)) next
    have said : repeated m greedy k (fuel + 1) min max i = if min ≠ 0 then m i again else if greedy then orElse (m i again) (k i) else orElse (k i) (m i again) := by
      conv => lhs; unfold repeated
      rw [ite_eq_right more]
    generalize hL : (setLocal _ 13 _ : Locals M) = L
    have hs : L.size = 16 := by subst hL; rfl
    have h0 : local? L 0 = .closure fb fcaps := by subst hL; rfl
    have h1 : local? L 1 = Prim.nat min := by subst hL; rfl
    have h3 : local? L 3 = .bool greedy := by subst hL; rfl
    have h4 : local? L 4 = .record r := by subst hL; rfl
    have h5 : local? L 5 = .closure cb ccaps := by subst hL; rfl
    have h8 : local? L 8 = d := by subst hL; rfl
    have h13 : local? L 13 = .record made.1 := by subst hL; rfl
    refine .branch (at_ 12) (b := decide (min ≠ 0)) (fun E _ => ?_) (fun must => ?_) fun may => ?_
    · exact (test_compare .ne (a := min) (b := 0) (eval_var h1 nofun) rfl).trans (congrArg (Res.ok · made.2) (decide_eq_decide.2 (by omega)))
    · -- there has to be another round
      refine asks adds₂ at_xr (at_ 13) h0 h13 h8 fun v σ' ⟨adds, hv⟩ => .ret (at_ 14) (fun E _ => eval_var (local?_same _ (by rw [hs]; decide)) hv.there) ⟨adds₂.trans adds, ?_⟩
      rw [said, ite_eq_left (of_decide_eq_true must)]; exact hv
    have zero : ¬ min ≠ 0 := of_decide_eq_false may
    rw [ite_eq_right zero] at said
    cases greedy with
    | false =>
      -- as few rounds as possible
      refine .yes (at_ 15) (fun E _ => test_bool h3) (leaves adds₂ (at_ 16) h5 h4 fun v σ₂ ⟨adds, hv⟩ => ?_)
      refine .branch (at_ 17) (fun E _ => test_failure (local?_same _ (by rw [hs]; decide)) hv) (fun some_ => ?_) fun none_ => ?_
      · refine .ret (at_ 18) (fun E _ => eval_var (local?_same _ (by rw [hs]; decide)) hv.there) ⟨adds₂.trans adds, ?_⟩
        rw [said]
        cases h : k i with
        | none => rw [h] at some_; cases some_
        | some e => rw [h] at hv; exact hv
      · refine asks (adds₂.trans adds) (at_xr.keeps adds.keeps) (at_ 19) (by locals) (by locals) (by locals) fun w σ₃ ⟨adds', hw⟩ =>
          .ret (at_ 20) (fun E _ => eval_var (local?_same _ (by rw [size_setLocal, hs]; decide)) hw.there) ⟨(adds₂.trans adds).trans adds', ?_⟩
        rw [said]
        cases h : k i with
        | some e => rw [h] at none_; cases none_
        | none => exact hw
    | true =>
      refine .no (at_ 15) (fun E _ => test_bool h3) (asks adds₂ at_xr (at_ 21) h0 h13 h8 fun v σ₂ ⟨adds, hv⟩ => ?_)
      refine .branch (at_ 22) (fun E _ => test_failure (local?_same _ (by rw [hs]; decide)) hv) (fun some_ => ?_) fun none_ => ?_
      · refine .ret (at_ 23) (fun E _ => eval_var (local?_same _ (by rw [hs]; decide)) hv.there) ⟨adds₂.trans adds, ?_⟩
        rw [said]
        cases h : m i again with
        | none => rw [h] at some_; cases some_
        | some e => rw [h] at hv; exact hv
      · refine leaves (adds₂.trans adds) (at_ 24) (by locals) (by locals) fun w σ₃ ⟨adds', hw⟩ =>
          .ret (at_ 25) (fun E _ => eval_var (local?_same _ (by rw [size_setLocal, hs]; decide)) hw.there) ⟨(adds₂.trans adds).trans adds', ?_⟩
        rw [said]
        cases h : m i again with
        | some e => rw [h] at none_; cases none_
        | none => exact hw

/-! ## A character of a set -/

omit has in
theorem canonicalize_big (U : Unicode) (u : Nat) : Prim.canonicalize U false true u = match Prim.encode (U.upper u) with
    | [c] => if 128 ≤ u ∧ c < 128 then u else c
    | _ => u := by
  unfold Prim.canonicalize
  simp only
  split
  · next c h =>
    rw [h]
    simp only
    split
    · next hb => rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hb; rw [ite_eq_left hb]
    · next hb => rw [Bool.and_eq_false_iff] at hb; rw [ite_eq_right]; rintro ⟨h₁, h₂⟩; rcases hb with hb | hb
                 · rw [Nat.ble_eq.mpr h₁] at hb; cases hb
                 · rw [Nat.blt_eq.mpr h₂] at hb; cases hb
  · next no => split
               · next c h => exact absurd h (no c)
               · rfl

/-- What the engine has as large letters: code points, and not too many. -/
structure Engine (M : Model) : Prop where
  points : ∀ u ≤ 65535, ∀ c ∈ M.unicode.upper u, c ≤ 0x10FFFF
  few : ∀ u ≤ 65535, (Prim.encode (M.unicode.upper u)).length ≤ M.limits.stringLength
  room : 2 ≤ M.limits.stringLength

omit has in
theorem no_flag (has : HasPatterns P) {rer : Ref} {i : Bool} (h : IsRecord σ rer i) : EndsIn P H cx ag σ n%"HasEitherUnicodeFlag" [.record rer] fun v σ' => v = .bool false ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"HasEitherUnicodeFlag") (by decide)
  refine ⟨_, has n%"HasEitherUnicodeFlag" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => ?_) (.ret (at_ 2) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩
  refine (test_or (b := false) (b' := false) ?_ ?_).trans rfl
  · exact (test_is (v := .bool false) (w := .bool true) (eval_field rfl h.unicode nofun) rfl).trans rfl
  · exact (test_is (v := .bool false) (w := .bool true) (eval_field rfl h.unicodeSets nofun) rfl).trans rfl

omit has in
/-- Canonicalize (§22.2.2.7.3) without a flag for Unicode: the code unit itself, or its large letter. -/
theorem canonicalizes (has : HasPatterns P) (engine : Engine M) {rer : Ref} {ignoreCase : Bool} {u : Nat} (rec : IsRecord σ rer ignoreCase) (hu : u ≤ 65535) :
    EndsIn P H cx ag σ n%"Canonicalize" [.record rer, Prim.nat u] fun v σ' => Adds σ σ' ∧ v = Prim.nat (Prim.canonicalize M.unicode false ignoreCase u) := by
  have at_ := has.fetch (a := n%"Canonicalize") (by decide)
  refine ⟨_, has n%"Canonicalize" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.record rer]) (fun E _ => rfl) (no_flag has rec) fun v σ' ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .no (at_ 1) (fun E _ => test_and (b := false) (b' := false) rfl nofun fun _ => rfl) ?_
  cases ignoreCase with
  | false => exact .yes (at_ 5) (fun E _ => (test_is (v := .bool false) (w := .bool false) (eval_field rfl rec.ignoreCase nofun) rfl).trans rfl) (.ret (at_ 6) (fun E _ => rfl) ⟨.none, rfl⟩)
  | true =>
    refine .no (at_ 5) (fun E _ => (test_is (v := .bool true) (w := .bool false) (eval_field rfl rec.ignoreCase nofun) rfl).trans rfl) ?_
    refine .assert (at_ 7) (fun E _ => ?_) (.eval (at_ 8) (v := Prim.nat u) (σ' := σ') (fun E _ => rfl) ?_)
    · show Res.ok (Nat.ble 0 u && Nat.ble u 0xFFFF) σ' = _
      rw [Nat.ble_eq.mpr (Nat.zero_le u), Nat.ble_eq.mpr hu]; rfl
    -- the large letters, as a List
    obtain ⟨one, σ₁, h₁, l₁⟩ := newList_makes σ' ([Prim.nat u] : List (Value M))
    obtain ⟨big, σ₂, h₂, l₂⟩ := newList_makes σ₁ ((M.unicode.upper u).map Prim.nat : List (Value M))
    have adds : Adds σ' σ₂ := (Adds.one h₁).trans (.one h₂)
    refine .eval (at_ 9) (v := .list big) (σ' := σ₂) (fun E _ => ?_) ?_
    · have list (L : Locals M) (h2 : local? L 2 = Prim.nat u) : eval E L (.list [.var 2]) σ' = .ok (.list one) σ₁ := by
        show makeList (evalAll E L [.var 2] σ') = _
        rw [evalAll_cons (eval_var h2 nofun) rfl]; exact h₁
      show runPrim .toUppercase E (evalArgs E _ [.list [.var 2]] σ') = _
      rw [evalArgs_one (list _ rfl) rfl]
      show Prim.mapCodePoints M.unicode.toUppercase [.list one] σ₁ = _
      show (match Prim.unitsOfVals (M.elems σ₁ one) with | some cps => Prim.newList (Prim.nats (M.unicode.toUppercase cps)) σ₁ | none => _) = _
      rw [show M.elems σ₁ one = [Prim.nat u] from (IsList.of l₁).2]
      show Prim.newList (Prim.nats (M.unicode.toUppercase [u])) σ₁ = _
      rw [show M.unicode.toUppercase [u] = M.unicode.upper u from List.append_nil _]; exact h₂
    refine .gives (at_ 10) (vs := [.list big]) (fun E _ => rfl) (CodePoints.codes_string has.encoding (IsList.of l₂).2 (engine.points u hu) engine.room (engine.few u hu)) fun v σ₃ ⟨adds', s, e, hs⟩ => ?_
    subst e
    have all : Adds σ' σ₃ := adds.trans adds'
    have length : M.strLength s = (Prim.encode (M.unicode.upper u)).length := by rw [M.laws.strLength_eq, hs]
    rw [canonicalize_big]
    refine .branch (at_ 11) (b := decide ((Prim.encode (M.unicode.upper u)).length ≠ 1)) (fun E _ => ?_) (fun many => ?_) fun one => ?_
    · refine (test_compare .ne (a := (Prim.encode (M.unicode.upper u)).length) (b := 1) ?_ rfl).trans (congrArg (Res.ok · σ₃) (decide_eq_decide.2 (by omega)))
      rw [eval_prim (vs := [.str s]) (args_var (local?_same _ (show 4 < 7 by decide)) rfl)]
      show Prim.pure (Prim.nat (M.strLength s)) σ₃ = _
      rw [length]; rfl
    · refine .ret (at_ 12) (fun E _ => rfl) ⟨all, ?_⟩
      split
      · next c h => rw [h] at many; exact absurd rfl (of_decide_eq_true many)
      · rfl
    · obtain ⟨c, hc⟩ : ∃ c, Prim.encode (M.unicode.upper u) = [c] := by
        have h := of_decide_eq_false one
        cases he : Prim.encode (M.unicode.upper u) with
        | nil => rw [he] at h; exact absurd (by decide) h
        | cons c cs => cases cs with
          | nil => exact ⟨c, rfl⟩
          | cons => rw [he] at h; simp at h
      refine .eval (at_ 13) (v := Prim.nat c) (σ' := σ₃) (fun E _ => ?_) ?_
      · rw [eval_prim (vs := [.str s, Prim.nat 0]) (args_var (local?_same _ (show 4 < 7 by decide)) (evalArgs_one rfl rfl))]
        show (match M.strUnit s 0 with | some u => Prim.pure (Prim.nat u) σ₃ | none => _) = _
        rw [M.laws.strUnit_eq, hs, hc]; rfl
      rw [hc]
      simp only
      refine .branch (at_ 14) (b := decide (128 ≤ u ∧ c < 128)) (fun E _ => ?_) (fun yes => ?_) fun no => ?_
      · refine (test_and (b := decide (128 ≤ u)) (b' := decide (c < 128)) (σ₁ := σ₃) ?_ (fun _ => ?_) fun _ => rfl).trans (congrArg (Res.ok · σ₃) (by rw [Bool.decide_and]))
        · exact (test_compare .ge (a := u) (b := 128) rfl rfl).trans (congrArg (Res.ok · σ₃) (decide_eq_decide.2 (by omega)))
        · exact (test_compare .lt (a := c) (b := 128) rfl rfl).trans (congrArg (Res.ok · σ₃) (decide_eq_decide.2 (by omega)))
      · exact .ret (at_ 15) (fun E _ => rfl) ⟨all, by rw [ite_eq_left (of_decide_eq_true yes)]; rfl⟩
      · exact .ret (at_ 16) (fun E _ => rfl) ⟨all, by rw [ite_eq_right (of_decide_eq_false no)]; rfl⟩

/-- CharacterSetMatcher (§22.2.2.7.1) with the direction forward: it looks at one code unit, and goes on behind it. -/
theorem set_matches (engine : Engine M) {rer : Ref} {ignoreCase invert : Bool} {A : CharSet} (rec : IsRecord σ rer ignoreCase) (text : IsInput σ input us) (small : ∀ u ∈ us, u ≤ 65535) :
    Matches P H cx ag σ input us (.closure n%"CharacterSetMatcher#01" [.record rer, .charSet A, .bool invert, .enum n%"forward"]) (Pattern.run M.unicode us (.set A.chars invert ignoreCase)) := by
  refine ⟨_, _, rfl, fun τ ht x i c k hi hx hc => ?_⟩
  obtain ⟨cb, ccaps, rfl, hc'⟩ := id hc
  obtain ⟨r, cs, rfl, hr, hcs, newR, newC⟩ := id hx.state
  have field := state_field hr
  have isRec := rec.keeps ht.keeps
  have text := text.keeps ht.keeps
  have size : M.length τ input = us.length := by rw [M.laws.length_eq, text.elems, List.length_map]
  have at_ := has.fetch (a := n%"CharacterSetMatcher#01") (by decide)
  refine ⟨_, has n%"CharacterSetMatcher#01" (by decide), rfl, rfl, rfl, .assert (at_ 0) (fun E _ => is_at rfl hx) (.assert (at_ 1) (fun E _ => is_closure rfl)
    (.eval (at_ 2) (v := .list input) (σ' := τ) (fun E _ => eval_field rfl (field _) nofun) (.eval (at_ 3) (v := Prim.nat i) (σ' := τ) (fun E _ => eval_field rfl (field _) nofun)
      (.yes (at_ 4) (fun E _ => rfl) (.eval (at_ 5) (v := Prim.nat (i + 1)) (σ' := τ) (fun E _ => eval_add (a := i) (b := 1) rfl rfl) (.jump (at_ 6)
        (.eval (at_ 8) (v := Prim.nat us.length) (σ' := τ) (fun E _ => ?_) ?_)))))))⟩
  · show Res.ok (Prim.nat (M.length τ input)) τ = _
    rw [size]
  refine .no (at_ 9) (fun E _ => ?_) ?_
  · exact (test_compare .lt (a := (i + 1 : Nat)) (b := 0) rfl rfl).trans (congrArg (Res.ok · τ) (decide_eq_false (by omega)))
  refine .branch (at_ 12) (b := decide (us.length < i + 1)) (fun E _ => ?_) (fun hlt => ?_) fun hge => ?_
  · exact (test_compare .gt (a := (i + 1 : Nat)) (b := us.length) rfl rfl).trans (congrArg (Res.ok · τ) (decide_eq_decide.2 (by omega)))
  · -- the text has no code unit there
    refine .eval (at_ 13) (v := .bool true) (fun E _ => rfl) (.jump (at_ 14) (.yes (at_ 39) (fun E _ => rfl) (.ret (at_ 40) (fun E _ => rfl) ⟨.none, ?_⟩)))
    rw [set_end (by have := of_decide_eq_true hlt; omega)]; rfl
  have less : i < us.length := by have := of_decide_eq_false hge; omega
  obtain ⟨u, hu⟩ : ∃ u, us[i]? = some u := ⟨_, List.getElem?_eq_getElem less⟩
  have hsmall : u ≤ 65535 := small u (List.mem_of_getElem? hu)
  have elem : M.elem τ input i = some (Prim.nat u) := by rw [M.laws.elem_eq, text.elems, List.getElem?_map, hu]; rfl
  rw [set_at hu]
  -- with or without the question about a pair, which has the answer no here
  have rest : ∀ L : Locals M, L.size = 19 → local? L 0 = .record rer → local? L 1 = .charSet A → local? L 2 = .bool invert → local? L 4 = .record r →
      local? L 5 = .closure cb ccaps → local? L 6 = .list input → local? L 7 = Prim.nat i → local? L 8 = Prim.nat (i + 1) → local? L 18 = .bool false →
      Ends P H cx ag anywhere τ n%"CharacterSetMatcher#01" 39 L fun v σ' => Adds τ σ' ∧ Says σ σ' input v (if takes M.unicode A.chars invert ignoreCase u then k (i + 1) else none) := by
    intro L hs h0 h1 h2 h4 h5 h6 h7 h8 h18
    have var {σ : M.Store} {L : Locals M} {x : Nat} {v : Value M} (hx : local? L x = v) (hv : v ≠ .absent) (E : Env M) : eval E L (.var x) σ = .ok v σ := eval_var hx hv
    refine .no (at_ 39) (fun E _ => (test_is (v := .bool false) (w := .bool true) (var h18 nofun E) rfl).trans rfl) ?_
    refine .eval (at_ 41) (v := Prim.nat i) (σ' := τ) (fun E _ => ?_) (.eval (at_ 42) (v := Prim.nat u) (σ' := τ) (fun E _ => ?_) ?_)
    · rw [eval_prim (evalArgs_one (var h7 nofun E) (evalArgs_one (var h8 nofun E) rfl))]
      show Prim.pure (.math ((Math.int (i : Nat)).min (.int ((i + 1 : Nat) : Int)))) τ = _
      have lt : Math.lt (.int ((i + 1 : Nat) : Int)) (.int (i : Nat)) = false := by
        show Math.intLt ((i + 1 : Nat) : Int) (i : Nat) = _
        rw [Bool.eq_false_iff, Ne, Math.intLt_iff]; omega
      unfold Math.min; rw [lt]; rfl
    · show getElement _ (readLocal (local? _ 6) τ) = _
      rw [(local?_apart _ (by decide)).trans h6]
      show elementAt input (readLocal (local? _ 10) τ) = _
      rw [local?_same _ (by rw [hs]; decide)]
      show (match M.elem τ input i with | some v => Res.ok v τ | none => _) = _
      rw [elem]
    refine .gives (at_ 43) (vs := [.record rer, Prim.nat u]) (fun E _ => ?_) (canonicalizes has engine isRec hsmall) fun v σ₁ ⟨adds, e⟩ => ?_
    · exact args_var (by locals) (args_var (local?_same _ (by rw [size_setLocal, hs]; decide)) rfl)
    subst e
    have rec₁ := isRec.keeps adds.keeps
    have flags : Prim.flagsOf σ₁ rer = some (false, ignoreCase) := by unfold Prim.flagsOf; rw [rec₁.unicode, rec₁.unicodeSets, rec₁.ignoreCase]; rfl
    generalize hcanon : Prim.canonicalize M.unicode false ignoreCase u = w
    have takes_is : takes M.unicode A.chars invert ignoreCase u = (Prim.hasCanonical M.unicode false ignoreCase A.chars w != invert) := by unfold takes; rw [hcanon]
    generalize hfound : Prim.hasCanonical M.unicode false ignoreCase A.chars w = found at takes_is
    generalize hL : setLocal (setLocal (setLocal L 10 (Prim.nat i)) 11 (Prim.nat u)) 12 (Prim.nat w) = L₁
    have hs₁ : L₁.size = 19 := by rw [← hL, size_setLocal, size_setLocal, size_setLocal, hs]
    have g0 : local? L₁ 0 = .record rer := by subst hL; locals
    have g1 : local? L₁ 1 = .charSet A := by subst hL; locals
    have g2 : local? L₁ 2 = .bool invert := by subst hL; locals
    have g4 : local? L₁ 4 = .record r := by subst hL; locals
    have g5 : local? L₁ 5 = .closure cb ccaps := by subst hL; locals
    have g6 : local? L₁ 6 = .list input := by subst hL; locals
    have g8 : local? L₁ 8 = Prim.nat (i + 1) := by subst hL; locals
    have g12 : local? L₁ 12 = Prim.nat w := by subst hL; exact local?_same _ (by rw [size_setLocal, size_setLocal, hs]; decide)
    -- what comes of the answer
    have then_ : ∀ L₂ : Locals M, L₂.size = 19 → local? L₂ 2 = .bool invert → local? L₂ 4 = .record r → local? L₂ 5 = .closure cb ccaps → local? L₂ 6 = .list input → local? L₂ 8 = Prim.nat (i + 1) →
        local? L₂ 13 = .bool found → Ends P H cx ag anywhere σ₁ n%"CharacterSetMatcher#01" 48 L₂ fun v σ' => Adds τ σ' ∧ Says σ σ' input v (if takes M.unicode A.chars invert ignoreCase u then k (i + 1) else none) := by
      intro L₂ hs₂ k2 k4 k5 k6 k8 k13
      refine .branch (at_ 48) (b := !invert && !found) (fun E _ => ?_) (fun no => ?_) fun goes₁ => ?_
      · refine (test_and (b := !invert) (b' := !found) (σ₁ := σ₁) ?_ (fun _ => ?_) fun _ => rfl)
        · exact (test_bool k2).trans (by cases invert <;> rfl)
        · exact (test_bool k13).trans (by cases found <;> rfl)
      · refine .ret (at_ 49) (fun E _ => rfl) ⟨adds, ?_⟩
        rw [takes_is, show (found != invert) = false by revert no; cases invert <;> cases found <;> decide]; rfl
      refine .branch (at_ 50) (b := invert && found) (fun E _ => ?_) (fun no => ?_) fun goes₂ => ?_
      · refine (test_and (b := invert) (b' := found) (σ₁ := σ₁) ?_ (fun _ => ?_) fun _ => rfl)
        · exact (test_bool k2).trans (by cases invert <;> rfl)
        · exact (test_bool k13).trans (by cases found <;> rfl)
      · refine .ret (at_ 51) (fun E _ => rfl) ⟨adds, ?_⟩
        rw [takes_is, show (found != invert) = false by revert no; cases invert <;> cases found <;> decide]; rfl
      have taken : takes M.unicode A.chars invert ignoreCase u = true := by rw [takes_is]; revert goes₁ goes₂; cases invert <;> cases found <;> decide
      rw [taken, ite_eq_left rfl]
      have captures : M.field σ₁ r n%"Captures" = .list cs := adds.keeps.field (field _) nofun
      refine .eval (at_ 52) (v := .list cs) (σ' := σ₁) (fun E _ => eval_field (eval_var k4 nofun) captures nofun) ?_
      generalize hL₂ : setLocal L₂ 14 (.list cs) = L₃
      have hs₃ : L₃.size = 19 := by rw [← hL₂, size_setLocal, hs₂]
      have m5 : local? L₃ 5 = .closure cb ccaps := by subst hL₂; locals
      have m6 : local? L₃ 6 = .list input := by subst hL₂; locals
      have m8 : local? L₃ 8 = Prim.nat (i + 1) := by subst hL₂; locals
      have m14 : local? L₃ 14 = .list cs := by subst hL₂; exact local?_same _ (by rw [hs₂]; decide)
      refine .eval (at_ 53) (fun E _ => eval_record (vs := [.list input, Prim.nat (i + 1), .list cs]) rfl
        (evalAll_cons (eval_var m6 nofun) (evalAll_cons (eval_var m8 nofun) (evalAll_cons (eval_var m14 nofun) rfl)))) ?_
      generalize hy : M.alloc σ₁ n%"MatchState" ([n%"Input", n%"EndIndex", n%"Captures"].zip [.list input, Prim.nat (i + 1), .list cs]) = made
      have adds₂ : Adds σ₁ made.2 := by rw [← hy]; exact .record .none _ _
      have state : IsAt σ made.2 (.record made.1) input (i + 1) := by
        refine ⟨made.1, cs, rfl, ?_, ?_, (ht.trans adds).empty (by rw [← hy]; exact M.laws.alloc_new ..), newC⟩
        · have := M.laws.alloc_contents σ₁ n%"MatchState" ([n%"Input", n%"EndIndex", n%"Captures"].zip [.list input, Prim.nat (i + 1), .list cs]) made.1
          rw [hy, ite_eq_left rfl] at this
          exact this
        · exact ((adds.trans adds₂).keeps cs (by rw [hcs]; exact fun e => nomatch congrArg Contents.kind e)).trans hcs
      refine ends_value (b := cb) (caps := ccaps) (at_ 54) (vs := [.record made.1]) (fun E _ => args_var ((local?_apart _ (by decide)).trans m5) (args_var (local?_same _ (by rw [hs₃]; decide)) rfl))
        (hc' made.2 (adds.trans adds₂) (.record made.1) (i + 1) (Nat.le_succ i) less state) fun v σ' ⟨adds', hv⟩ => ?_
      exact .ret (at_ 55) (fun E _ => eval_var (local?_same _ (by rw [size_setLocal, hs₃]; decide)) hv.there) ⟨(adds.trans adds₂).trans adds', hv⟩
    refine .branch (at_ 44) (b := found) (fun E _ => ?_) (fun yes => ?_) fun no => ?_
    · show aboutAll (fun vs σ => predicate E σ .hasCanonical vs) (evalAll E L₁ [.var 1, .var 0, .var 12] σ₁) = _
      rw [evalAll_cons (eval_var g1 nofun) (evalAll_cons (eval_var g0 nofun) (evalAll_cons (eval_var g12 nofun) rfl))]
      show Res.ofExcept σ₁ (match Prim.flagsOf σ₁ rer with | some (unicode, ignoreCase) => .ok (Prim.hasCanonical M.unicode unicode ignoreCase A.chars w) | none => _) = _
      rw [flags]
      simp only [hfound]; rfl
    · exact .eval (at_ 45) (v := .bool true) (fun E _ => rfl) (.jump (at_ 46) (then_ _ (by rw [size_setLocal, hs₁]) (by locals) (by locals) (by locals) (by locals) (by locals)
        ((local?_same _ (by rw [hs₁]; decide)).trans (by rw [yes]))))
    · exact .eval (at_ 47) (v := .bool false) (fun E _ => rfl) (then_ _ (by rw [size_setLocal, hs₁]) (by locals) (by locals) (by locals) (by locals) (by locals)
        ((local?_same _ (by rw [hs₁]; decide)).trans (by rw [no])))
  have start : ∀ L : Locals M, L.size = 19 → local? L 0 = .record rer → local? L 1 = .charSet A → local? L 2 = .bool invert → local? L 4 = .record r →
      local? L 5 = .closure cb ccaps → local? L 6 = .list input → local? L 7 = Prim.nat i → local? L 8 = Prim.nat (i + 1) → local? L 17 = .bool false →
      Ends P H cx ag anywhere τ n%"CharacterSetMatcher#01" 35 L fun v σ' => Adds τ σ' ∧ Says σ σ' input v (if takes M.unicode A.chars invert ignoreCase u then k (i + 1) else none) := by
    intro L hs h0 h1 h2 h4 h5 h6 h7 h8 h17
    refine .no (at_ 35) (fun E _ => (test_is (v := .bool false) (w := .bool true) (eval_var h17 nofun) rfl).trans rfl) (.eval (at_ 38) (v := .bool false) (fun E _ => rfl) ?_)
    exact rest _ (by rw [size_setLocal, hs]) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals) (local?_same _ (by rw [hs]; decide))
  -- the question whether the place is inside of a pair: without a flag for Unicode that makes no difference
  refine .branch (at_ 15) (b := M.has n%"empty-match-inside-a-pair") (fun E _ => rfl) (fun _ => ?_) fun _ => ?_
  · refine .branch (at_ 16) (b := decide (0 < i)) (fun E _ => ?_) (fun pos => ?_) fun _ => ?_
    · exact (test_compare .gt (a := i) (b := 0) rfl rfl).trans (congrArg (Res.ok · τ) (decide_eq_decide.2 (by omega)))
    · have pos := of_decide_eq_true pos
      have at_i (E : Env M) (L : Locals M) (h6 : local? L 6 = .list input) (h7 : local? L 7 = Prim.nat i) : eval E L (.index (.var 6) (.var 7)) τ = .ok (Prim.nat u) τ := by
        show getElement _ (readLocal (local? L 6) τ) = _
        rw [h6]
        show elementAt input (readLocal (local? L 7) τ) = _
        rw [h7]
        show (match M.elem τ input i with | some v => Res.ok v τ | none => _) = _
        rw [elem]
      obtain ⟨w, hw⟩ : ∃ w, us[i - 1]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have before (E : Env M) (L : Locals M) (h6 : local? L 6 = .list input) (h7 : local? L 7 = Prim.nat i) :
          eval E L (.index (.var 6) (.prim .sub [.var 7, .lit (.math 1 1)])) τ = .ok (Prim.nat w) τ := by
        show getElement _ (readLocal (local? L 6) τ) = _
        rw [h6]
        show elementAt input (eval E L (.prim .sub [.var 7, .lit (.math 1 1)]) τ) = _
        rw [eval_sub (a := i) (b := 1) (eval_var h7 nofun) rfl, show ((i : Nat) : Int) - 1 = ((i - 1 : Nat) : Int) by omega]
        show (match M.elem τ input (i - 1) with | some v => Res.ok v τ | none => _) = _
        rw [M.laws.elem_eq, text.elems, List.getElem?_map, hw]; rfl
      have asks {E : Env M} {L : Locals M} {e : Exp} {t : Notation.Ty} {n : Nat} (he : eval E L e τ = .ok (Prim.nat n) τ) : test E L (.isA e t) τ = .ok (isA E τ t (Prim.nat n)) τ := by
        show isAOf E t (eval E L e τ) = _
        rw [he]; rfl
      refine .yes (at_ 17) (fun E _ => (test_compare .lt (a := i) (b := us.length) rfl rfl).trans (congrArg (Res.ok · τ) (decide_eq_true (by omega)))) ?_
      refine .branch (at_ 18) (b := Points.isTrailing u) (fun E _ => (asks (at_i E _ rfl rfl)).trans (congrArg (Res.ok · τ) (Points.trailing_is E u))) (fun _ => ?_) fun _ => ?_
      · refine .branch (at_ 19) (b := Points.isLeading w) (fun E _ => (asks (before E _ rfl rfl)).trans (congrArg (Res.ok · τ) (Points.leading_is E w))) (fun _ => ?_) fun _ => ?_
        · refine .gives (at_ 20) (vs := [.record rer]) (fun E _ => rfl) (no_flag has isRec) fun v σ' ⟨e, e'⟩ => ?_
          subst e; subst e'
          refine .no (at_ 21) (fun E _ => rfl) (.eval (at_ 24) (v := .bool false) (fun E _ => rfl) (.jump (at_ 25) (.jump (at_ 27) (.jump (at_ 29) (.jump (at_ 31) (.jump (at_ 33) ?_))))))
          exact start _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · exact .eval (at_ 26) (v := .bool false) (fun E _ => rfl) (.jump (at_ 27) (.jump (at_ 29) (.jump (at_ 31) (.jump (at_ 33) (start _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)))))
      · exact .eval (at_ 28) (v := .bool false) (fun E _ => rfl) (.jump (at_ 29) (.jump (at_ 31) (.jump (at_ 33) (start _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))))
    · exact .eval (at_ 32) (v := .bool false) (fun E _ => rfl) (.jump (at_ 33) (start _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
  · refine .eval (at_ 34) (v := .bool false) (fun E _ => rfl) ?_
    exact start _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## Whole patterns -/

omit has in
/-- The closure for a part of a pattern, as CompileSubpattern (§22.2.2.3) makes it. `q` is the Record of a quantifier. -/
inductive Shape (P : Machine.Program) (σ : M.Store) (rer : Ref) (ignoreCase : Bool) : Pattern → Value M → Prop where
  | empty : Shape P σ rer ignoreCase .empty (.closure n%"EmptyMatcher#01" [])
  | set (A : CharSet) (invert : Bool) : Shape P σ rer ignoreCase (.set A.chars invert ignoreCase) (.closure n%"CharacterSetMatcher#01" [.record rer, .charSet A, .bool invert, .enum n%"forward"])
  | start : Shape P σ rer ignoreCase .start (.closure n%"CompileAssertion@Assertion.1#01" [.record rer])
  | stop : Shape P σ rer ignoreCase .stop (.closure n%"CompileAssertion@Assertion.2#01" [.record rer])
  | seq {a b : Pattern} {f g : Value M} (ha : Shape P σ rer ignoreCase a f) (hb : Shape P σ rer ignoreCase b g) : Shape P σ rer ignoreCase (.seq a b) (.closure n%"MatchSequence#01" [f, g])
  | either {a b : Pattern} {f g : Value M} (ha : Shape P σ rer ignoreCase a f) (hb : Shape P σ rer ignoreCase b g) : Shape P σ rer ignoreCase (.either a b) (.closure n%"MatchTwoAlternatives#01" [f, g])
  | many {a : Pattern} {f : Value M} {q : Ref} {min paren : Nat} {max : Option Nat} {greedy : Bool} {name : AlgId} (ha : Shape P σ rer ignoreCase a f) (isMany : Repeats P name)
      (hmin : M.field σ q n%"Min" = Prim.nat min) (hmax : M.field σ q n%"Max" = mostOf max) (hgreedy : M.field σ q n%"Greedy" = .bool greedy) :
      Shape P σ rer ignoreCase (.many a min max greedy) (.closure name [f, .record q, Prim.nat paren, Prim.nat 0])

/-- CompileSubpattern of a quantifier (§22.2.2.3) asks RepeatMatcher. -/
theorem many_matches {f : Value M} {m : Nat → (Nat → Option Nat) → Option Nat} {q : Ref} {min paren : Nat} {max : Option Nat} {greedy : Bool} {name : AlgId} (isMany : Repeats P name)
    (hf : Matches P H cx ag σ input us f m) (hmin : M.field σ q n%"Min" = Prim.nat min) (hmax : M.field σ q n%"Max" = mostOf max) (hgreedy : M.field σ q n%"Greedy" = .bool greedy) :
    Matches P H cx ag σ input us (.closure name [f, .record q, Prim.nat paren, Prim.nat 0]) fun i k => repeated m greedy k (min + us.length + 1) min max i := by
  refine ⟨_, _, rfl, fun τ ht x i c k hi hx hc => ?_⟩
  obtain ⟨cb, ccaps, rfl, _⟩ := id hc
  have keeps := ht.keeps
  have body {p₀ p₁ p₂ p₃ : Notation.StepPath} {a : AlgId} (h₀ : Machine.fetch P a 0 = some ⟨p₀, .assert (.isA (.var 4) (.record n%"MatchState"))⟩)
      (h₁ : Machine.fetch P a 1 = some ⟨p₁, .assert (.isA (.var 5) (.kind .closure))⟩)
      (h₂ : Machine.fetch P a 2 = some ⟨p₂, .call 6 (.alg n%"RepeatMatcher") [.var 0, .field (.var 1) n%"Min", .field (.var 1) n%"Max", .field (.var 1) n%"Greedy", .var 4, .var 5, .var 2, .var 3]⟩)
      (h₃ : Machine.fetch P a 3 = some ⟨p₃, .ret (.var 6)⟩) :
      Ends P H cx ag anywhere τ a 0 (initialLocals ([f, .record q, Prim.nat paren, Prim.nat 0] ++ [x, .closure cb ccaps]) 7) fun v σ' =>
        Adds τ σ' ∧ Says σ σ' input v (repeated m greedy k (min + us.length + 1) min max i) := by
    refine .assert h₀ (fun E _ => is_at rfl hx) (.assert h₁ (fun E _ => is_closure rfl) ?_)
    have field {E : Env M} {L : Locals M} {g : Name} {v : Value M} {es : List Exp} {vs : List (Value M)} (h1 : local? L 1 = .record q) (hv : M.field σ q g = v) (hn : v ≠ .absent)
        (hs : evalArgs E L es τ = .ok vs τ) : evalArgs E L (.field (.var 1) g :: es) τ = .ok (v :: vs) τ := evalArgs_one (eval_field (eval_var h1 nofun) (keeps.field hv hn) hn) hs
    refine .gives h₂ (vs := [f, Prim.nat min, mostOf max, .bool greedy, x, .closure cb ccaps, Prim.nat paren, Prim.nat 0])
      (fun E _ => args_var rfl (field rfl hmin nofun (field rfl hmax (by cases max <;> exact nofun) (field rfl hgreedy nofun (args_var rfl (args_var rfl (args_var rfl (args_var rfl rfl))))))))
      (repeat_ends has hf (min + us.length + 1) ht hi (by omega) hx hc) fun v σ' ⟨adds, hv⟩ => ?_
    exact .ret h₃ (fun E _ => eval_var (local?_same _ (show 6 < 7 by decide)) hv.there) ⟨adds, hv⟩
  rcases isMany with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · have at_ (pc : Nat) : Machine.fetch P n%"CompileSubpattern@Term.3#01" pc = Machine.fetch Plain n%"CompileSubpattern@Term.3#01" pc := fetch_same hd pc
    exact ⟨_, hd, rfl, rfl, rfl, body (at_ 0) (at_ 1) (at_ 2) (at_ 3)⟩
  · have at_ (pc : Nat) : Machine.fetch P n%"CompileSubpattern@Term.6#01" pc = Machine.fetch AnnexB n%"CompileSubpattern@Term.6#01" pc := fetch_same hd pc
    exact ⟨_, hd, rfl, rfl, rfl, body (at_ 0) (at_ 1) (at_ 2) (at_ 3)⟩

/-- spec 025 FR5: a call of the closure for a pattern gives what `Pattern.run` gives, for every text, at every place, and with every continuation. -/
theorem runs (engine : Engine M) {rer : Ref} {ignoreCase : Bool} (rec_ : IsRecord σ rer ignoreCase) (text : IsInput σ input us) (small : ∀ u ∈ us, u ≤ 65535) {p : Pattern} {f : Value M}
    (shape : Shape P σ rer ignoreCase p f) : Matches P H cx ag σ input us f (p.run M.unicode us) := by
  induction shape with
  | empty => exact empty_matches has
  | set A invert => exact set_matches has engine rec_ text small
  | start => exact start_matches has rec_
  | stop => exact stop_matches has rec_ text
  | seq _ _ iha ihb => exact seq_matches (a := Pattern.run M.unicode us _) (b := Pattern.run M.unicode us _) has iha ihb
  | either _ _ iha ihb => exact either_matches (a := Pattern.run M.unicode us _) (b := Pattern.run M.unicode us _) has iha ihb
  | many _ isMany hmin hmax hgreedy ih => exact many_matches (m := Pattern.run M.unicode us _) has isMany ih hmin hmax hgreedy

end

end Facts.PatternSteps
