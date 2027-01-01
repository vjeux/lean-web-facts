import EcmaEngine.PointsCorrect
import Ecma.Lower.LoopCorrect
import Facts.Text

/-!
# A regular expression that is one set of characters

`/["'&<>]/.exec(text)` looks for the first code unit of the text that is in the set. The standard says it with closures that call each other (§22.2.2), once for each
place of the text, and with a loop around them (§22.2.7.2). A run with unknowns can't take these steps when nobody knows the text. So here is what the loop comes to for
every text: either no code unit is in the set, or the loop ends at the first one that is (spec 028 FR3).

It is about a pattern without flags that is one character class, as `/[<>]/`, `/\d/` or `/a/`. Every step of the algorithms is the standard's, and a program has to have
them so (`HasMatching`).
-/

namespace Facts.Matching

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Dates

/-- The algorithms that look for a character of a set. -/
def matching : List AlgId := [n%"RegExpBuiltinExec", n%"CompilePattern@Pattern.1#01", n%"CompilePattern@Pattern.1#01#01", n%"MatchSequence#01", n%"MatchSequence#01#01", n%"EmptyMatcher#01",
  n%"CharacterSetMatcher#01", n%"Canonicalize", n%"HasEitherUnicodeFlag", n%"AdvanceStringIndex"]

literal_program Steps := lower Ecma.Gen.Es2026.program parser for matching

/-- A program has these steps as the standard has them. -/
def HasMatching (P : Machine.Program) : Prop := ∀ a ∈ matching, P.def? a = (Steps.def? a).map Def.plain

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' : M.Store} {cx : List Ref} {ag : Ref}

theorem HasMatching.fetch (has : HasMatching P) {a : AlgId} (ha : a ∈ matching) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Steps a pc := fetch_same (has a ha) pc

/-! ## The parts of the matcher -/

/-- A RegExp Record (§22.2.2.1) of a pattern without flags: no case is ignored, and a character is a code unit. -/
structure IsPlainRecord (σ : M.Store) (rer : Ref) : Prop where
  ignoreCase : M.field σ rer n%"IgnoreCase" = .bool false
  unicode : M.field σ rer n%"Unicode" = .bool false
  unicodeSets : M.field σ rer n%"UnicodeSets" = .bool false
  groups : M.field σ rer n%"CapturingGroupsCount" = Prim.nat 0

theorem IsPlainRecord.keeps {rer : Ref} (h : IsPlainRecord σ rer) (hk : Keeps σ σ') : IsPlainRecord σ' rer :=
  ⟨hk.field h.ignoreCase nofun, hk.field h.unicode nofun, hk.field h.unicodeSets nofun, hk.field h.groups nofun⟩

/-- What calls the function that is the value of a local, with two arguments. -/
theorem value_call {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref} {K : List (Frame M.toSorts) → Prop} {a : AlgId} {pc : Nat} {p : Notation.StepPath}
    {L : Locals M} {Q Q₁ : Value M → M.Store → Prop} {d : Nat} {args : List Exp} {b : AlgId} {caps vs : List (Value M)} {q : Proc} (hf : Machine.fetch P a pc = some ⟨p, .call d .value args⟩)
    (ha : ∀ E, In P cx ag K E → evalArgs E L args σ = .ok (.closure b caps :: vs) σ) (hd : P.def? b = some (.proc q)) (plain : q.kind = .operation) (hs : q.shortcut = none)
    (hb : bindArgs false q.params (caps ++ vs) σ = .ok (caps ++ vs) σ) (inner : Ends P H cx ag anywhere σ q.id 0 (initialLocals (caps ++ vs) q.size) Q₁)
    (next : ∀ v σ', Q₁ v σ' → Ends P H cx ag K σ' a (pc + 1) (setLocal L d v) Q) : Ends P H cx ag K σ a pc L Q := by
  refine .calls hf ha rfl (fun E hE => ?_) hd hs hb (fun _ _ _ => trivial) inner next
  have hb : isBehaviour E.prog b = false := by unfold isBehaviour; rw [hE.prog, hd]; simp only [plain]
  show (match isBehaviour E.prog b with | true => _ | false => _) = _
  rw [hb]

/-- The steps of a closure with these values captured and these arguments end like this. -/
def ClosureEnds (P : Machine.Program) (H : HostOps M) (cx : List Ref) (ag : Ref) (σ : M.Store) (b : AlgId) (vs : List (Value M)) (Q : Value M → M.Store → Prop) : Prop :=
  ∃ q, P.def? b = some (.proc q) ∧ q.kind = .operation ∧ q.shortcut = none ∧ bindArgs false q.params vs σ = .ok vs σ ∧ Ends P H cx ag anywhere σ q.id 0 (initialLocals vs q.size) Q

theorem ends_value {K : List (Frame M.toSorts) → Prop} {a : AlgId} {pc : Nat} {p : Notation.StepPath} {L : Locals M} {Q Q₁ : Value M → M.Store → Prop} {d : Nat} {args : List Exp} {b : AlgId}
    {caps vs : List (Value M)} (hf : Machine.fetch P a pc = some ⟨p, .call d .value args⟩) (ha : ∀ E, In P cx ag K E → evalArgs E L args σ = .ok (.closure b caps :: vs) σ)
    (inner : ClosureEnds P H cx ag σ b (caps ++ vs) Q₁) (next : ∀ v σ', Q₁ v σ' → Ends P H cx ag K σ' a (pc + 1) (setLocal L d v) Q) : Ends P H cx ag K σ a pc L Q := by
  obtain ⟨q, hd, plain, hs, hb, h⟩ := inner
  exact value_call hf ha hd plain hs hb h next

/-- A MatchState (§22.2.2.1) at a place of the input. -/
structure IsState (σ : M.Store) (r input : Ref) (i : Nat) (caps : Ref) : Prop where
  kind : M.kind σ r = some n%"MatchState"
  input : M.field σ r n%"Input" = .list input
  place : M.field σ r n%"EndIndex" = Prim.nat i
  captures : M.field σ r n%"Captures" = .list caps

theorem IsState.keeps {r input caps : Ref} {i : Nat} (h : IsState σ r input i caps) (hk : Keeps σ σ') : IsState σ' r input i caps := by
  have there : M.contents σ r ≠ .none M.toSorts := there_of_field (by rw [h.input]; exact nofun)
  exact ⟨(congrArg Contents.kind (hk r there)).trans h.kind, hk.field h.input nofun, hk.field h.place nofun, hk.field h.captures nofun⟩

/-- A Record is one of its own schema. -/
theorem is_state {E : Env M} {L : Locals M} {x : Nat} {r : Ref} (hx : local? L x = .record r) (h : M.kind σ r = some n%"MatchState") : test E L (.isA (.var x) (.record n%"MatchState")) σ = .ok true σ := by
  show isAOf E _ (readLocal (local? L x) σ) = _
  rw [hx]
  show Res.ok (isRecordOf E σ n%"MatchState" (.record r)) σ = _
  unfold isRecordOf
  rw [h]; rfl

section
variable (has : HasMatching P)
include has

/-- HasEitherUnicodeFlag (§22.2.2.9.2) is *false* for a pattern without flags. -/
theorem no_unicode {rer : Ref} (h : IsPlainRecord σ rer) : EndsIn P H cx ag σ n%"HasEitherUnicodeFlag" [.record rer] fun v σ' => v = .bool false ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"HasEitherUnicodeFlag") (by decide)
  refine ⟨_, has n%"HasEitherUnicodeFlag" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => ?_) (.ret (at_ 2) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩
  refine (test_or (b := false) (b' := false) ?_ ?_).trans rfl
  · exact (test_is (v := .bool false) (w := .bool true) (eval_field rfl h.unicode nofun) rfl).trans rfl
  · exact (test_is (v := .bool false) (w := .bool true) (eval_field rfl h.unicodeSets nofun) rfl).trans rfl

/-- Canonicalize (§22.2.2.7.3) gives the code unit itself. -/
theorem itself {rer : Ref} {u : Nat} (h : IsPlainRecord σ rer) : EndsIn P H cx ag σ n%"Canonicalize" [.record rer, Prim.nat u] fun v σ' => v = Prim.nat u ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Canonicalize") (by decide)
  refine ⟨_, has n%"Canonicalize" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.record rer]) (fun E _ => rfl) (no_unicode has h) fun v σ' ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .no (at_ 1) (fun E _ => ?_) (.yes (at_ 5) (fun E _ => ?_) (.ret (at_ 6) (fun E _ => rfl) ⟨rfl, rfl⟩))
  · exact test_and (b := false) (b' := false) rfl nofun fun _ => rfl
  · exact (test_is (v := .bool false) (w := .bool false) (eval_field rfl h.ignoreCase nofun) rfl).trans rfl

/-- The continuation at the end of a pattern (§22.2.2.2, step 4) returns the MatchState. -/
theorem last_one {y input caps : Ref} {i : Nat} (h : IsState σ y input i caps) : ClosureEnds P H cx ag σ n%"CompilePattern@Pattern.1#01#01" [.record y] fun v σ' => v = .record y ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"CompilePattern@Pattern.1#01#01") (by decide)
  exact ⟨_, has n%"CompilePattern@Pattern.1#01#01" (by decide), rfl, rfl, rfl, .assert (at_ 0) (fun E _ => is_state rfl h.kind) (.ret (at_ 1) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩

end

/-- What the store has of a new MatchState. -/
def stateOf (input : Ref) (i : Nat) (caps : Ref) : Contents M.toSorts :=
  { Contents.none M.toSorts with kind := some n%"MatchState", fields := [(n%"Input", .list input), (n%"EndIndex", Prim.nat i), (n%"Captures", .list caps)] }

/-- What is found: nothing, or a new MatchState behind the code unit at this place. -/
def Found (σ σ' : M.Store) (A : Chars) (input caps : Ref) (us : List Nat) (i : Nat) (v : Value M) : Prop :=
  match us[i]? with
  | some u => match A.contains u with
    | true => ∃ y, v = .record y ∧ M.contents σ' y = stateOf input (i + 1) caps ∧ New σ y
    | false => v = .enum n%"failure"
  | none => v = .enum n%"failure"

theorem Found.there {A : Chars} {input caps : Ref} {us : List Nat} {i : Nat} {v : Value M} (h : Found σ σ' A input caps us i v) : v ≠ .absent := by
  unfold Found at h
  split at h
  · split at h
    · obtain ⟨_, rfl, _⟩ := h; exact nofun
    · rw [h]; exact nofun
  · rw [h]; exact nofun

/-- The same found from an earlier store: what is new is new there, too. -/
theorem Found.before {σ₀ : M.Store} {A : Chars} {input caps : Ref} {us : List Nat} {i : Nat} {v : Value M} (h : Found σ σ' A input caps us i v) (adds : Adds σ₀ σ) :
    Found σ₀ σ' A input caps us i v := by
  unfold Found at h ⊢
  split at h
  · split at h
    · obtain ⟨y, e, hy, new⟩ := h
      exact ⟨y, e, hy, new.before adds⟩
    · exact h
  · exact h

section
variable (has : HasMatching P)
include has

/-- CharacterSetMatcher (§22.2.2.7.1) of a set that isn't inverted, with the direction forward, and with the continuation at the end: it looks at one code unit. -/
theorem set_matcher {rer : Ref} {A : CharSet} {x input caps : Ref} {us : List Nat} {i : Nat} (h : IsPlainRecord σ rer) (hx : IsState σ x input i caps) (hi : M.elems σ input = us.map Prim.nat)
    (hl : M.contents σ input ≠ .none M.toSorts) (le : i ≤ us.length) :
    ClosureEnds P H cx ag σ n%"CharacterSetMatcher#01" [.record rer, .charSet A, .bool false, .enum n%"forward", .record x, .closure n%"CompilePattern@Pattern.1#01#01" []] fun v σ' =>
      Adds σ σ' ∧ Found σ σ' A.chars input caps us i v := by
  have at_ := has.fetch (a := n%"CharacterSetMatcher#01") (by decide)
  have size : M.length σ input = us.length := by rw [M.laws.length_eq, hi, List.length_map]
  refine ⟨_, has n%"CharacterSetMatcher#01" (by decide), rfl, rfl, rfl, .assert (at_ 0) (fun E _ => is_state rfl hx.kind) (.assert (at_ 1) (fun E _ => rfl)
    (.eval (at_ 2) (v := .list input) (fun E _ => eval_field rfl hx.input nofun) (.eval (at_ 3) (v := Prim.nat i) (fun E _ => eval_field rfl hx.place nofun)
      (.yes (at_ 4) (fun E _ => rfl) (.eval (at_ 5) (v := Prim.nat (i + 1)) (fun E _ => eval_add (a := i) (b := 1) rfl rfl) (.jump (at_ 6)
        (.eval (at_ 8) (v := Prim.nat us.length) (σ' := σ) (fun E _ => ?_) ?_)))))))⟩
  · show Res.ok (Prim.nat (M.length σ input)) σ = _
    rw [size]
  refine .no (at_ 9) (fun E _ => ?_) ?_
  · exact (test_compare .lt (a := (i + 1 : Nat)) (b := 0) rfl rfl).trans (congrArg (Res.ok · σ) (decide_eq_false (by omega)))
  refine .branch (at_ 12) (b := decide (us.length < i + 1)) (fun E _ => ?_) (fun hlt => ?_) fun hge => ?_
  · exact (test_compare .gt (a := (i + 1 : Nat)) (b := us.length) rfl rfl).trans (congrArg (Res.ok · σ) (decide_eq_decide.2 (by omega)))
  · -- the input has no code unit there
    have none_ : us[i]? = none := List.getElem?_eq_none (by have := of_decide_eq_true hlt; omega)
    refine .eval (at_ 13) (v := .bool true) (fun E _ => rfl) (.jump (at_ 14) (.yes (at_ 39) (fun E _ => rfl) (.ret (at_ 40) (fun E _ => rfl) ⟨.none, ?_⟩)))
    unfold Found; rw [none_]
  have less : i < us.length := by have := of_decide_eq_false hge; omega
  obtain ⟨u, hu⟩ : ∃ u, us[i]? = some u := ⟨_, List.getElem?_eq_getElem less⟩
  -- with or without the question about a pair, which has the answer no here
  have rest : ∀ L : Locals M, L.size = 19 → local? L 0 = .record rer → local? L 1 = .charSet A → local? L 2 = .bool false → local? L 4 = .record x →
      local? L 5 = .closure n%"CompilePattern@Pattern.1#01#01" [] → local? L 6 = .list input → local? L 7 = Prim.nat i → local? L 8 = Prim.nat (i + 1) → local? L 18 = .bool false →
      Ends P H cx ag anywhere σ n%"CharacterSetMatcher#01" 39 L fun v σ' => Adds σ σ' ∧ Found σ σ' A.chars input caps us i v := by
    intro L hs h0 h1 h2 h4 h5 h6 h7 h8 h18
    have var {L : Locals M} {x : Nat} {v : Value M} (hx : local? L x = v) (hv : v ≠ .absent) : ∀ E : Env M, eval E L (.var x) σ = .ok v σ := fun _ => eval_var hx hv
    have elem : M.elem σ input i = some (Prim.nat u) := by rw [M.laws.elem_eq, hi, List.getElem?_map, hu]; rfl
    refine .no (at_ 39) (fun E _ => (test_is (v := .bool false) (w := .bool true) (var h18 nofun E) rfl).trans rfl) ?_
    refine .eval (at_ 41) (v := Prim.nat i) (σ' := σ) (fun E _ => ?_) (.eval (at_ 42) (v := Prim.nat u) (σ' := σ) (fun E _ => ?_) ?_)
    · rw [eval_prim (evalArgs_one (var h7 nofun E) (evalArgs_one (var h8 nofun E) rfl))]
      show Prim.pure (.math ((Math.int (i : Nat)).min (.int ((i + 1 : Nat) : Int)))) σ = _
      have lt : Math.lt (.int ((i + 1 : Nat) : Int)) (.int (i : Nat)) = false := by
        show Math.intLt ((i + 1 : Nat) : Int) (i : Nat) = _
        rw [Bool.eq_false_iff, Ne, Math.intLt_iff]; omega
      unfold Math.min; rw [lt]; rfl
    · show getElement _ (readLocal (local? _ 6) σ) = _
      rw [(local?_apart _ (by decide)).trans h6]
      show elementAt input (readLocal (local? _ 10) σ) = _
      rw [local?_same _ (by rw [hs]; decide)]
      show (match M.elem σ input i with | some v => Res.ok v σ | none => _) = _
      rw [elem]
    refine .gives (at_ 43) (vs := [.record rer, Prim.nat u]) (fun E _ => ?_) (itself has h) fun v σ' ⟨e, k⟩ => ?_
    · refine args_var (by locals) (args_var (local?_same _ (by rw [size_setLocal, hs]; decide)) rfl)
    subst e; subst k
    have flags : Prim.flagsOf σ' rer = some (false, false) := by unfold Prim.flagsOf; rw [h.unicode, h.unicodeSets, h.ignoreCase]; rfl
    have canonical : Prim.hasCanonical M.unicode false false A.chars u = A.chars.contains u := by
      unfold Prim.hasCanonical Prim.canonicalize Prim.canonicalSources
      simp only [List.any_nil, Bool.or_false]
      rw [show Nat.beq u u = true from Nat.beq_refl u, Bool.and_true]
    generalize hL : setLocal (setLocal (setLocal L 10 (Prim.nat i)) 11 (Prim.nat u)) 12 (Prim.nat u) = L₁
    have hs₁ : L₁.size = 19 := by rw [← hL, size_setLocal, size_setLocal, size_setLocal, hs]
    have g0 : local? L₁ 0 = .record rer := by subst hL; locals
    have g1 : local? L₁ 1 = .charSet A := by subst hL; locals
    have g2 : local? L₁ 2 = .bool false := by subst hL; locals
    have g4 : local? L₁ 4 = .record x := by subst hL; locals
    have g5 : local? L₁ 5 = .closure n%"CompilePattern@Pattern.1#01#01" [] := by subst hL; locals
    have g6 : local? L₁ 6 = .list input := by subst hL; locals
    have g8 : local? L₁ 8 = Prim.nat (i + 1) := by subst hL; locals
    have g12 : local? L₁ 12 = Prim.nat u := by subst hL; exact local?_same _ (by rw [size_setLocal, size_setLocal, hs]; decide)
    refine .branch (at_ 44) (b := A.chars.contains u) (fun E _ => ?_) (fun hin => ?_) fun hout => ?_
    · show aboutAll (fun vs σ => predicate E σ .hasCanonical vs) (evalAll E L₁ [.var 1, .var 0, .var 12] σ') = _
      rw [evalAll_cons (eval_var g1 nofun) (evalAll_cons (eval_var g0 nofun) (evalAll_cons (eval_var g12 nofun) rfl))]
      show Res.ofExcept σ' (match Prim.flagsOf σ' rer with | some (unicode, ignoreCase) => .ok (Prim.hasCanonical M.unicode unicode ignoreCase A.chars u) | none => _) = _
      rw [flags]
      simp only [canonical]; rfl
    · -- the code unit is in the set
      have g13 : local? (setLocal L₁ 13 (.bool true)) 13 = .bool true := local?_same _ (by rw [hs₁]; decide)
      have g2' : local? (setLocal L₁ 13 (.bool true)) 2 = .bool false := by locals
      refine .eval (at_ 45) (v := .bool true) (fun E _ => rfl) (.jump (at_ 46) (.no (at_ 48) (fun E _ => ?_) (.no (at_ 50) (fun E _ => ?_) ?_)))
      · exact test_and (b := true) (b' := false) ((test_is (v := .bool false) (w := .bool false) (eval_var g2' nofun) rfl).trans rfl)
          (fun _ => (test_is (v := .bool true) (w := .bool false) (eval_var g13 nofun) rfl).trans rfl) nofun
      · exact test_and (b := false) (b' := false) ((test_is (v := .bool false) (w := .bool true) (eval_var g2' nofun) rfl).trans rfl) nofun fun _ => rfl
      have g4' : local? (setLocal L₁ 13 (.bool true)) 4 = .record x := by locals
      refine .eval (at_ 52) (v := .list caps) (fun E _ => eval_field (eval_var g4' nofun) hx.captures nofun) ?_
      generalize hL₂ : setLocal (setLocal L₁ 13 (.bool true)) 14 (.list caps) = L₂
      have hs₂ : L₂.size = 19 := by rw [← hL₂, size_setLocal, size_setLocal, hs₁]
      have k5 : local? L₂ 5 = .closure n%"CompilePattern@Pattern.1#01#01" [] := by subst hL₂; locals
      have k6 : local? L₂ 6 = .list input := by subst hL₂; locals
      have k8 : local? L₂ 8 = Prim.nat (i + 1) := by subst hL₂; locals
      have k14 : local? L₂ 14 = .list caps := by subst hL₂; exact local?_same _ (by rw [size_setLocal, hs₁]; decide)
      refine .eval (at_ 53) (fun E _ => eval_record (vs := [.list input, Prim.nat (i + 1), .list caps]) rfl
        (evalAll_cons (eval_var k6 nofun) (evalAll_cons (eval_var k8 nofun) (evalAll_cons (eval_var k14 nofun) rfl)))) ?_
      generalize hy : M.alloc σ' n%"MatchState" ([n%"Input", n%"EndIndex", n%"Captures"].zip [.list input, Prim.nat (i + 1), .list caps]) = made
      have adds : Adds σ' made.2 := by rw [← hy]; exact .record .none _ _
      have new : New σ' made.1 := ⟨σ', _, _, .none, by rw [← hy]⟩
      have contents : M.contents made.2 made.1 = stateOf input (i + 1) caps := by
        have := M.laws.alloc_contents σ' n%"MatchState" ([n%"Input", n%"EndIndex", n%"Captures"].zip [.list input, Prim.nat (i + 1), .list caps]) made.1
        rw [hy, ite_eq_left rfl] at this
        exact this
      have field (f : Name) : M.field made.2 made.1 f = (find? f ([n%"Input", n%"EndIndex", n%"Captures"].zip [.list input, Prim.nat (i + 1), .list caps])).getD .absent := by
        rw [← hy]; exact field_new (names := [n%"Input", n%"EndIndex", n%"Captures"]) (vs := [.list input, Prim.nat (i + 1), .list caps]) (by decide) (Nat.le_refl 3) f
      have state : IsState made.2 made.1 input (i + 1) caps := ⟨congrArg Contents.kind contents, field _, field _, field _⟩
      refine ends_value (b := n%"CompilePattern@Pattern.1#01#01") (caps := []) (at_ 54) (vs := [.record made.1]) (Q₁ := fun v σ₁ => v = .record made.1 ∧ σ₁ = made.2) (fun E _ => ?_)
        (last_one has state) fun v σ₁ ⟨e, k⟩ => ?_
      · exact args_var ((local?_apart _ (by decide)).trans k5) (args_var (local?_same _ (by rw [hs₂]; decide)) rfl)
      subst e; subst k
      refine .ret (at_ 55) (fun E _ => eval_var (local?_same _ (by rw [size_setLocal, hs₂]; decide)) nofun) ⟨adds, ?_⟩
      unfold Found; rw [hu]
      simp only [hin]
      exact ⟨made.1, rfl, contents, new⟩
    · have g13 : local? (setLocal L₁ 13 (.bool false)) 13 = .bool false := local?_same _ (by rw [hs₁]; decide)
      have g2' : local? (setLocal L₁ 13 (.bool false)) 2 = .bool false := by locals
      refine .eval (at_ 47) (v := .bool false) (fun E _ => rfl) (.yes (at_ 48) (fun E _ => ?_) (.ret (at_ 49) (fun E _ => rfl) ⟨.none, ?_⟩))
      · exact test_and (b := true) (b' := true) (σ₁ := σ') (σ₂ := σ') ((test_is (v := .bool false) (w := .bool false) (eval_var g2' nofun) rfl).trans rfl)
          (fun _ => (test_is (v := .bool false) (w := .bool false) (eval_var g13 nofun) rfl).trans rfl) nofun
      · unfold Found; rw [hu]
        simp only [hout]
  have start : ∀ L : Locals M, L.size = 19 → local? L 0 = .record rer → local? L 1 = .charSet A → local? L 2 = .bool false → local? L 4 = .record x →
      local? L 5 = .closure n%"CompilePattern@Pattern.1#01#01" [] → local? L 6 = .list input → local? L 7 = Prim.nat i → local? L 8 = Prim.nat (i + 1) → local? L 17 = .bool false →
      Ends P H cx ag anywhere σ n%"CharacterSetMatcher#01" 35 L fun v σ' => Adds σ σ' ∧ Found σ σ' A.chars input caps us i v := by
    intro L hs h0 h1 h2 h4 h5 h6 h7 h8 h17
    refine .no (at_ 35) (fun E _ => (test_is (v := .bool false) (w := .bool true) (eval_var h17 nofun) rfl).trans rfl) (.eval (at_ 38) (v := .bool false) (fun E _ => rfl) ?_)
    exact rest _ (by rw [size_setLocal, hs]) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals) (local?_same _ (by rw [hs]; decide))
  -- the question whether the place is inside of a pair: without a flag for Unicode that makes no difference
  refine .branch (at_ 15) (b := M.has n%"empty-match-inside-a-pair") (fun E _ => rfl) (fun _ => ?_) fun _ => ?_
  · refine .branch (at_ 16) (b := decide (0 < i)) (fun E _ => ?_) (fun pos => ?_) fun _ => ?_
    · exact (test_compare .gt (a := i) (b := 0) rfl rfl).trans (congrArg (Res.ok · σ) (decide_eq_decide.2 (by omega)))
    · have pos := of_decide_eq_true pos
      have at_i (E : Env M) (L : Locals M) (h6 : local? L 6 = .list input) (h7 : local? L 7 = Prim.nat i) : eval E L (.index (.var 6) (.var 7)) σ = .ok (Prim.nat u) σ := by
        show getElement _ (readLocal (local? L 6) σ) = _
        rw [h6]
        show elementAt input (readLocal (local? L 7) σ) = _
        rw [h7]
        show (match M.elem σ input i with | some v => Res.ok v σ | none => _) = _
        rw [M.laws.elem_eq, hi, List.getElem?_map, hu]; rfl
      obtain ⟨w, hw⟩ : ∃ w, us[i - 1]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have before (E : Env M) (L : Locals M) (h6 : local? L 6 = .list input) (h7 : local? L 7 = Prim.nat i) :
          eval E L (.index (.var 6) (.prim .sub [.var 7, .lit (.math 1 1)])) σ = .ok (Prim.nat w) σ := by
        show getElement _ (readLocal (local? L 6) σ) = _
        rw [h6]
        show elementAt input (eval E L (.prim .sub [.var 7, .lit (.math 1 1)]) σ) = _
        rw [eval_sub (a := i) (b := 1) (eval_var h7 nofun) rfl, show ((i : Nat) : Int) - 1 = ((i - 1 : Nat) : Int) by omega]
        show (match M.elem σ input (i - 1) with | some v => Res.ok v σ | none => _) = _
        rw [M.laws.elem_eq, hi, List.getElem?_map, hw]; rfl
      have asks {E : Env M} {L : Locals M} {e : Exp} {t : Notation.Ty} {n : Nat} (he : eval E L e σ = .ok (Prim.nat n) σ) : test E L (.isA e t) σ = .ok (isA E σ t (Prim.nat n)) σ := by
        show isAOf E t (eval E L e σ) = _
        rw [he]; rfl
      refine .yes (at_ 17) (fun E _ => (test_compare .lt (a := i) (b := us.length) rfl rfl).trans (congrArg (Res.ok · σ) (decide_eq_true (by omega)))) ?_
      refine .branch (at_ 18) (b := Points.isTrailing u) (fun E _ => (asks (at_i E _ rfl rfl)).trans (congrArg (Res.ok · σ) (Points.trailing_is E u))) (fun _ => ?_) fun _ => ?_
      · refine .branch (at_ 19) (b := Points.isLeading w) (fun E _ => (asks (before E _ rfl rfl)).trans (congrArg (Res.ok · σ) (Points.leading_is E w))) (fun _ => ?_) fun _ => ?_
        · refine .gives (at_ 20) (vs := [.record rer]) (fun E _ => rfl) (no_unicode has h) fun v σ' ⟨e, k⟩ => ?_
          subst e; subst k
          refine .no (at_ 21) (fun E _ => rfl) (.eval (at_ 24) (v := .bool false) (fun E _ => rfl) (.jump (at_ 25) (.jump (at_ 27) (.jump (at_ 29) (.jump (at_ 31) (.jump (at_ 33) ?_))))))
          exact start _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · exact .eval (at_ 26) (v := .bool false) (fun E _ => rfl) (.jump (at_ 27) (.jump (at_ 29) (.jump (at_ 31) (.jump (at_ 33) (start _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)))))
      · exact .eval (at_ 28) (v := .bool false) (fun E _ => rfl) (.jump (at_ 29) (.jump (at_ 31) (.jump (at_ 33) (start _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))))
    · exact .eval (at_ 32) (v := .bool false) (fun E _ => rfl) (.jump (at_ 33) (start _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
  · refine .eval (at_ 34) (v := .bool false) (fun E _ => rfl) ?_
    exact start _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The matcher of a set, as the closures hold it. -/
def setCloser (rer : Ref) (A : CharSet) : Value M := .closure n%"CharacterSetMatcher#01" [.record rer, .charSet A, .bool false, .enum n%"forward"]

/-- What a pattern is that has nothing but one set (§22.2.2.2, §22.2.2.3): a sequence of nothing and of the set. -/
def patternCloser (rer : Ref) (A : CharSet) : List (Value M) := [.record rer, .closure n%"MatchSequence#01" [.closure n%"EmptyMatcher#01" [], setCloser rer A]]

/-- The matcher of the pattern (§22.2.2.2, step 2) at a place of the input: what it finds depends on the code unit there alone. -/
theorem pattern_matcher {rer : Ref} {A : CharSet} {input : Ref} {us : List Nat} {i : Nat} (h : IsPlainRecord σ rer) (hi : M.elems σ input = us.map Prim.nat)
    (hl : M.contents σ input ≠ .none M.toSorts) (small : ∀ u ∈ us, u < 65536) (le : i ≤ us.length) :
    ClosureEnds P H cx ag σ n%"CompilePattern@Pattern.1#01" (patternCloser rer A ++ [.list input, Prim.nat i]) fun v σ' =>
      Adds σ σ' ∧ ∃ caps, New σ caps ∧ M.contents σ' caps = ShortcutCorrect.listOf [] ∧ Found σ σ' A.chars input caps us i v := by
  have at_ := has.fetch (a := n%"CompilePattern@Pattern.1#01") (by decide)
  have size : M.length σ input = us.length := by rw [M.laws.length_eq, hi, List.length_map]
  have points (E : Env M) : isA E σ (.listOf (.kind .codePoint)) (.list input) = true := by
    show ((M.elems σ input).all fun w => isAIn false E σ (.kind .codePoint) w) = true
    rw [hi, List.all_map, List.all_eq_true]
    intro u hu
    show (Nat.ble 0 u && Nat.ble u 0x10FFFF) = true
    have := small u hu
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; omega
  refine ⟨_, has n%"CompilePattern@Pattern.1#01" (by decide), rfl, rfl, rfl, .assert (at_ 0) (fun E _ => ?_) (.assert (at_ 1) (fun E _ => ?_)
    (.eval (at_ 2) (v := .closure n%"CompilePattern@Pattern.1#01#01" []) (σ' := σ) (fun E _ => rfl) ?_))⟩
  · show Res.ok (isA E σ (.listOf (.kind .codePoint)) (.list input)) σ = _
    rw [points E]
  · refine test_and (b := true) (b' := true) (σ₁ := σ) (σ₂ := σ) ?_ (fun _ => ?_) nofun
    · exact (test_compare .le (a := 0) (b := i) rfl rfl).trans (congrArg (Res.ok · σ) (decide_eq_true (by omega)))
    · refine (test_compare .le (a := i) (b := us.length) rfl ?_).trans (congrArg (Res.ok · σ) (decide_eq_true (by omega)))
      show Res.ok (Prim.nat (M.length σ input)) σ = _
      rw [size]; rfl
  -- the List of captures is empty, and the MatchState is a new Record
  obtain ⟨caps, σ₁, h₁, l₁, newCaps⟩ := newList_new σ ([] : List (Value M))
  refine .eval (at_ 3) (v := .list caps) (σ' := σ₁) (fun E _ => ?_) ?_
  · refine (eval_prim (vs := [Prim.nat 0, .undefined]) (evalArgs_one (eval_field rfl h.groups nofun) rfl)).trans ?_
    exact h₁
  refine .eval (at_ 4) (fun E _ => eval_record (vs := [.list input, Prim.nat i, .list caps]) rfl (evalAll_cons rfl (evalAll_cons rfl (evalAll_cons rfl rfl)))) ?_
  generalize hx : M.alloc σ₁ n%"MatchState" ([n%"Input", n%"EndIndex", n%"Captures"].zip [.list input, Prim.nat i, .list caps]) = made
  have made₁ : Adds σ₁ made.2 := by rw [← hx]; exact .record .none _ _
  have adds : Adds σ made.2 := (Adds.one h₁).trans made₁
  have hk : Keeps σ made.2 := adds.keeps
  have empty : M.contents σ₁ caps = ShortcutCorrect.listOf [] := (l₁.2 caps).trans (ite_eq_left rfl)
  have empty : M.contents made.2 caps = ShortcutCorrect.listOf [] := (made₁.keeps caps (by rw [empty]; exact fun e => nomatch congrArg Contents.kind e)).trans empty
  have field (f : Name) : M.field made.2 made.1 f = (find? f ([n%"Input", n%"EndIndex", n%"Captures"].zip [.list input, Prim.nat i, .list caps])).getD .absent := by
    rw [← hx]; exact field_new (names := [n%"Input", n%"EndIndex", n%"Captures"]) (vs := [.list input, Prim.nat i, .list caps]) (by decide) (Nat.le_refl 3) f
  have state : IsState made.2 made.1 input i caps := by
    refine ⟨?_, field _, field _, field _⟩
    have := M.laws.alloc_contents σ₁ n%"MatchState" ([n%"Input", n%"EndIndex", n%"Captures"].zip [.list input, Prim.nat i, .list caps]) made.1
    rw [hx, ite_eq_left rfl] at this
    exact congrArg Contents.kind this
  have hi' : M.elems made.2 input = us.map Prim.nat := (congrArg Contents.elems (hk input hl)).trans hi
  have hl' : M.contents made.2 input ≠ .none M.toSorts := by rw [hk input hl]; exact hl
  have set := set_matcher (H := H) (cx := cx) (ag := ag) has (A := A) (h.keeps hk) state hi' hl' le
  -- the empty matcher goes on with the set, at the same place
  have seq := has.fetch (a := n%"MatchSequence#01") (by decide)
  have seq₁ := has.fetch (a := n%"MatchSequence#01#01") (by decide)
  have nothing := has.fetch (a := n%"EmptyMatcher#01") (by decide)
  let Q : Value M → M.Store → Prop := fun v σ' => Adds made.2 σ' ∧ Found made.2 σ' A.chars input caps us i v
  let c : Value M := .closure n%"CompilePattern@Pattern.1#01#01" []
  have third : ClosureEnds P H cx ag made.2 n%"MatchSequence#01#01" ([c, setCloser rer A] ++ [.record made.1]) Q :=
    ⟨_, has n%"MatchSequence#01#01" (by decide), rfl, rfl, rfl, .assert (seq₁ 0) (fun E _ => is_state rfl state.kind)
      (ends_value (b := n%"CharacterSetMatcher#01") (caps := [.record rer, .charSet A, .bool false, .enum n%"forward"]) (seq₁ 1) (vs := [.record made.1, c]) (Q₁ := Q) (fun E _ => rfl) set
        fun v σ' hq => .ret (seq₁ 2) (fun E _ => eval_var (local?_same _ (Nat.le_refl _)) hq.2.there) hq)⟩
  have second : ClosureEnds P H cx ag made.2 n%"EmptyMatcher#01" ([] ++ [.record made.1, .closure n%"MatchSequence#01#01" [c, setCloser rer A]]) Q :=
    ⟨_, has n%"EmptyMatcher#01" (by decide), rfl, rfl, rfl, .assert (nothing 0) (fun E _ => is_state rfl state.kind) (.assert (nothing 1) (fun E _ => rfl)
      (ends_value (b := n%"MatchSequence#01#01") (caps := [c, setCloser rer A]) (nothing 2) (vs := [.record made.1]) (Q₁ := Q) (fun E _ => rfl) third
        fun v σ' hq => .ret (nothing 3) (fun E _ => eval_var (local?_same _ (Nat.le_refl _)) hq.2.there) hq))⟩
  have first : ClosureEnds P H cx ag made.2 n%"MatchSequence#01" ([.closure n%"EmptyMatcher#01" [], setCloser rer A] ++ [.record made.1, c]) Q :=
    ⟨_, has n%"MatchSequence#01" (by decide), rfl, rfl, rfl, .assert (seq 0) (fun E _ => is_state rfl state.kind) (.assert (seq 1) (fun E _ => rfl)
      (.eval (seq 2) (v := .closure n%"MatchSequence#01#01" [c, setCloser rer A]) (σ' := made.2) (fun E _ => rfl)
        (ends_value (b := n%"EmptyMatcher#01") (caps := []) (seq 3) (vs := [.record made.1, .closure n%"MatchSequence#01#01" [c, setCloser rer A]]) (Q₁ := Q) (fun E _ => rfl) second
          fun v σ' hq => .ret (seq 4) (fun E _ => eval_var (local?_same _ (Nat.le_refl _)) hq.2.there) hq)))⟩
  exact ends_value (b := n%"MatchSequence#01") (caps := [.closure n%"EmptyMatcher#01" [], setCloser rer A]) (at_ 5) (vs := [.record made.1, c]) (Q₁ := Q) (fun E _ => rfl) first
    fun v σ' hq => .ret (at_ 6) (fun E _ => eval_var (local?_same _ (Nat.le_refl _)) hq.2.there) ⟨adds.trans hq.1, caps, newCaps,
      (hq.1.keeps caps (by rw [empty]; exact fun e => nomatch congrArg Contents.kind e)).trans empty, hq.2.before adds⟩

end

/-! ## The loop -/

/-- How many code units there are before the first one that is in the set. -/
def firstOf (A : Chars) : List Nat → Nat
  | [] => 0
  | u :: us => match A.contains u with
    | true => 0
    | false => firstOf A us + 1

theorem firstOf_le (A : Chars) : ∀ us : List Nat, firstOf A us ≤ us.length
  | [] => Nat.le_refl 0
  | u :: us => by
    unfold firstOf
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (firstOf_le A us)

theorem firstOf_drop {A : Chars} {us : List Nat} {i u : Nat} (h : us[i]? = some u) :
    firstOf A (us.drop i) = match A.contains u with | true => 0 | false => firstOf A (us.drop (i + 1)) + 1 := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.drop_eq_getElem_cons hi, firstOf]

/-- The place of a character is that of its code unit, when all characters are code units. -/
theorem characterAt_self : ∀ (us : List Nat) (i k : Nat), (∀ u ∈ us, u < 65536) → i ≤ us.length → characterAt i k us = k + i
  | [], i, k, _, h => by obtain rfl := Nat.le_zero.1 h; unfold characterAt; rfl
  | u :: us, 0, k, _, _ => by unfold characterAt; cases Nat.ble u 0xFFFF <;> rfl
  | u :: us, i + 1, k, hs, h => by
    have := hs u List.mem_cons_self
    unfold characterAt
    rw [show Nat.ble u 0xFFFF = true by rw [Nat.ble_eq]; omega]
    simp only
    rw [characterAt_self us i (k + 1) (fun v hv => hs v (List.mem_cons_of_mem _ hv)) (Nat.le_of_succ_le_succ h)]
    omega

theorem natsOf_nat : ∀ us : List Nat, natsOf (us.map Prim.nat : List (Value M)) = some us
  | [] => rfl
  | u :: us => by rw [List.map_cons]; show natsOf ((Val.math (.int (.ofNat u)) : Value M) :: _) = _; unfold natsOf; rw [natsOf_nat us]

/-- The locals of RegExpBuiltinExec that its loop reads and doesn't change: the text is `s`, the List of its code units is `input`, and the pattern has no flags. -/
structure Looks (L : Locals M) (s : M.Str) (rer : Ref) (A : CharSet) (input : Ref) : Prop where
  size : L.size = 36
  text : local? L 1 = .str s
  length : local? L 2 = Prim.nat (M.strUnits s).length
  isGlobal : local? L 5 = .bool false
  isSticky : local? L 6 = .bool false
  matcher : local? L 8 = .closure n%"CompilePattern@Pattern.1#01" (patternCloser rer A)
  isFull : local? L 9 = .bool false
  input : local? L 11 = .list input

/-- The locals that the loop writes: where it looks, whether it has found something, what, as a character of the input, and whether the place is inside of a pair. -/
def written : List Nat := [3, 10, 12, 13, 33]

/-- The locals are those of the beginning, but for those that the loop writes. -/
structure Since (L₀ L : Locals M) : Prop where
  size : L.size = L₀.size
  same : ∀ x, written.contains x = false → local? L x = local? L₀ x

theorem Since.set {L₀ L : Locals M} (h : Since L₀ L) {x : Nat} (v : Value M) (hx : written.contains x = true) : Since L₀ (setLocal L x v) :=
  ⟨by rw [size_setLocal, h.size], fun y hy => (local?_apart v fun e => by subst e; rw [hx] at hy; cases hy).trans (h.same y hy)⟩

theorem Since.looks {L₀ L : Locals M} {s : M.Str} {rer : Ref} {A : CharSet} {input : Ref} (h : Since L₀ L) (hl : Looks L₀ s rer A input) : Looks L s rer A input :=
  ⟨h.size.trans hl.size, (h.same 1 (by decide)).trans hl.text, (h.same 2 (by decide)).trans hl.length, (h.same 5 (by decide)).trans hl.isGlobal, (h.same 6 (by decide)).trans hl.isSticky,
    (h.same 8 (by decide)).trans hl.matcher, (h.same 9 (by decide)).trans hl.isFull, (h.same 11 (by decide)).trans hl.input⟩

/-- At the beginning of a round it looks at the place `i`, and has found nothing yet. -/
structure AtRound (L₀ L : Locals M) (i : Nat) : Prop where
  since : Since L₀ L
  place : local? L 3 = Prim.nat i
  going : local? L 10 = .bool false

/-- The locals behind the loop, when it has found something at the place `i`: a MatchState. -/
def behind (L : Locals M) (i : Nat) (y : Ref) : Locals M :=
  setLocal (setLocal (setLocal (setLocal (setLocal L 3 (Prim.nat i)) 10 (.bool true)) 12 (.record y)) 13 (Prim.nat i)) 33 (.bool false)

/-- Locals are those, when each one that the loop writes is. -/
theorem Since.behind {L₀ L : Locals M} {i : Nat} {y : Ref} (h : Since L₀ L) (size : L₀.size = 36) (h3 : local? L 3 = Prim.nat i) (h10 : local? L 10 = .bool true) (h12 : local? L 12 = .record y)
    (h13 : local? L 13 = Prim.nat i) (h33 : local? L 33 = .bool false) : L = Matching.behind L₀ i y := by
  refine Ecma.Lower.locals_ext (by unfold Matching.behind; simp only [size_setLocal]; exact h.size) fun x => ?_
  unfold Matching.behind
  by_cases e33 : x = 33
  · subst e33; rw [h33]; exact (local?_same _ (by simp only [size_setLocal]; omega)).symm
  rw [local?_apart _ (Ne.symm e33)]
  by_cases e13 : x = 13
  · subst e13; rw [h13]; exact (local?_same _ (by simp only [size_setLocal]; omega)).symm
  rw [local?_apart _ (Ne.symm e13)]
  by_cases e12 : x = 12
  · subst e12; rw [h12]; exact (local?_same _ (by simp only [size_setLocal]; omega)).symm
  rw [local?_apart _ (Ne.symm e12)]
  by_cases e10 : x = 10
  · subst e10; rw [h10]; exact (local?_same _ (by simp only [size_setLocal]; omega)).symm
  rw [local?_apart _ (Ne.symm e10)]
  by_cases e3 : x = 3
  · subst e3; rw [h3]; exact (local?_same _ (by omega)).symm
  rw [local?_apart _ (Ne.symm e3)]
  exact h.same x (by rw [Bool.eq_false_iff, Ne, List.contains_iff_mem]; simp only [written, List.mem_cons, List.not_mem_nil, or_false]; omega)

section
variable (has : HasMatching P)
include has

/-- AdvanceStringIndex (§22.2.7.3) without a flag for Unicode is the next place. -/
theorem advanced {s : M.Str} {i : Nat} (hi : i ≤ 9007199254740991) (hb : 64 ≤ M.limits.bigIntBits) :
    EndsIn P H cx ag σ n%"AdvanceStringIndex" [.str s, Prim.nat i, .bool false] fun v σ' => v = Prim.nat (i + 1) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"AdvanceStringIndex") (by decide)
  refine ⟨_, has n%"AdvanceStringIndex" (by decide), rfl, rfl, .assert (at_ 0) (fun E _ => ?_) (.yes (at_ 1) (fun E _ => rfl) (.ret (at_ 2) (fun E _ => eval_add (a := i) (b := 1) rfl rfl) ⟨rfl, rfl⟩))⟩
  refine (test_compare .le (a := i) (b := 9007199254740991) rfl ?_).trans (congrArg (Res.ok · σ) (decide_eq_true (by omega)))
  exact eval_sub (a := 9007199254740992) (b := 1) (eval_pow (a := 2) (n := 53) (by decide) hb rfl rfl) rfl

end

/-! ### Where it comes to -/

/-- The activation at `pc` with these locals gets to `pc'` with locals and a store that `Q` is so of, whatever is below it. -/
def Gets (P : Machine.Program) (H : HostOps M) (cx : List Ref) (ag : Ref) (σ : M.Store) (a : AlgId) (pc : Nat) (L : Locals M) (pc' : Nat) (Q : Locals M → M.Store → Prop) : Prop :=
  ∀ dst below, ∃ k L' σ', GoesTo P H cx ag k (.alg a pc L dst :: below) σ (.alg a pc' L' dst :: below) σ' ∧ Q L' σ'

section
variable {a : AlgId} {pc pc' : Nat} {p : Notation.StepPath} {L : Locals M} {Q : Locals M → M.Store → Prop}

theorem Gets.here (h : Q L σ) : Gets P H cx ag σ a pc L pc Q := fun _ _ => ⟨0, L, σ, .refl _, h⟩

theorem Gets.goes {k pc₁ : Nat} {L₁ : Locals M} (hg : ∀ dst below, GoesTo P H cx ag k (.alg a pc L dst :: below) σ (.alg a pc₁ L₁ dst :: below) σ')
    (next : Gets P H cx ag σ' a pc₁ L₁ pc' Q) : Gets P H cx ag σ a pc L pc' Q := fun dst below => by
  obtain ⟨j, L', σ₁, hj, hq⟩ := next dst below
  exact ⟨k + j, L', σ₁, (hg dst below).trans hj, hq⟩

theorem Gets.eval {d : Nat} {e : Exp} {v : Value M} (hf : Machine.fetch P a pc = some ⟨p, .eval d e⟩) (he : ∀ E : Env M, Machine.eval E L e σ = .ok v σ')
    (next : Gets P H cx ag σ' a (pc + 1) (setLocal L d v) pc' Q) : Gets P H cx ag σ a pc L pc' Q := .goes (fun _ _ => goes_eval hf (he _)) next

theorem Gets.yes {t : Test} {skip : Nat} (hf : Machine.fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E : Env M, test E L t σ = .ok true σ)
    (next : Gets P H cx ag σ a (pc + 1) L pc' Q) : Gets P H cx ag σ a pc L pc' Q := .goes (fun _ _ => goes_yes hf (ht _)) next

theorem Gets.no {t : Test} {skip : Nat} (hf : Machine.fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E : Env M, test E L t σ = .ok false σ)
    (next : Gets P H cx ag σ a (pc + 1 + skip) L pc' Q) : Gets P H cx ag σ a pc L pc' Q := .goes (fun _ _ => goes_no hf (ht _)) next

/-- A condition, with what it is. -/
theorem Gets.branch {t : Test} {skip : Nat} {b : Bool} (hf : Machine.fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E : Env M, test E L t σ = .ok b σ)
    (yes : b = true → Gets P H cx ag σ a (pc + 1) L pc' Q) (no : b = false → Gets P H cx ag σ a (pc + 1 + skip) L pc' Q) : Gets P H cx ag σ a pc L pc' Q := by
  cases b with
  | true => exact .yes hf ht (yes rfl)
  | false => exact .no hf ht (no rfl)

theorem Gets.assert {t : Test} (hf : Machine.fetch P a pc = some ⟨p, .assert t⟩) (ht : ∀ E : Env M, test E L t σ = .ok true σ)
    (next : Gets P H cx ag σ a (pc + 1) L pc' Q) : Gets P H cx ag σ a pc L pc' Q := .goes (fun _ _ => goes_assert hf (ht _)) next

theorem Gets.jump {skip : Nat} (hf : Machine.fetch P a pc = some ⟨p, .jump skip⟩) (next : Gets P H cx ag σ a (pc + 1 + skip) L pc' Q) : Gets P H cx ag σ a pc L pc' Q :=
  .goes (fun _ _ => goes_jump hf) next

theorem Gets.loop {back : Nat} (hf : Machine.fetch P a pc = some ⟨p, .loop back⟩) (next : Gets P H cx ag σ a (pc - back) L pc' Q) : Gets P H cx ag σ a pc L pc' Q :=
  .goes (fun _ _ => goes_loop hf) next

/-- A call of a closure that is the value of a local. -/
theorem Gets.value {d : Nat} {args : List Exp} {b : AlgId} {caps vs : List (Value M)} {Q₁ : Value M → M.Store → Prop} (hf : Machine.fetch P a pc = some ⟨p, .call d .value args⟩)
    (ha : ∀ E : Env M, evalArgs E L args σ = .ok (.closure b caps :: vs) σ) (inner : ClosureEnds P H cx ag σ b (caps ++ vs) Q₁)
    (next : ∀ v σ', Q₁ v σ' → Gets P H cx ag σ' a (pc + 1) (setLocal L d v) pc' Q) : Gets P H cx ag σ a pc L pc' Q := fun dst below => by
  obtain ⟨q, hd, plain, hs, hb, inner⟩ := inner
  obtain ⟨j, v, σ₁, hj, hq₁⟩ := inner d a (pc + 1) L dst below trivial
  obtain ⟨k, L', σ₂, hk, hq⟩ := next v σ₁ hq₁ dst below
  have hr : resolve (M := M) ⟨P, below, cx, ag⟩ σ .value (.closure b caps :: vs) = .ok ⟨b, caps ++ vs, false⟩ := by
    have hb : isBehaviour P b = false := by unfold isBehaviour; rw [hd]; simp only [plain]
    show (match isBehaviour P b with | true => _ | false => _) = _
    rw [hb]
  exact ⟨1 + j + k, L', σ₂, ((goes_to hf (ha _) rfl hr hd hb (by unfold Proc.known; rw [hs])).trans hj).trans hk, hq⟩

/-- A call of an algorithm by its name. -/
theorem Gets.gives {d : Nat} {f : AlgId} {args : List Exp} {vs : List (Value M)} {Q₁ : Value M → M.Store → Prop} (hf : Machine.fetch P a pc = some ⟨p, .call d (.alg f) args⟩)
    (ha : ∀ E : Env M, evalArgs E L args σ = .ok vs σ) (inner : EndsIn P H cx ag σ f vs Q₁)
    (next : ∀ v σ', Q₁ v σ' → Gets P H cx ag σ' a (pc + 1) (setLocal L d v) pc' Q) : Gets P H cx ag σ a pc L pc' Q := fun dst below => by
  obtain ⟨q, hd, hs, hb, inner⟩ := inner
  obtain ⟨j, v, σ₁, hj, hq₁⟩ := inner d a (pc + 1) L dst below trivial
  obtain ⟨k, L', σ₂, hk, hq⟩ := next v σ₁ hq₁ dst below
  exact ⟨1 + j + k, L', σ₂, ((goes_to hf (ha _) rfl rfl hd hb (by unfold Proc.known; rw [hs])).trans hj).trans hk, hq⟩

/-- What comes behind a place that it gets to. -/
theorem Gets.then {Q₁ : Locals M → M.Store → Prop} {pc₁ : Nat} (h : Gets P H cx ag σ a pc L pc₁ Q₁) (next : ∀ L' σ', Q₁ L' σ' → Gets P H cx ag σ' a pc₁ L' pc' Q) :
    Gets P H cx ag σ a pc L pc' Q := fun dst below => by
  obtain ⟨j, L₁, σ₁, hj, hq₁⟩ := h dst below
  obtain ⟨k, L', σ₂, hk, hq⟩ := next L₁ σ₁ hq₁ dst below
  exact ⟨j + k, L', σ₂, hj.trans hk, hq⟩

theorem Gets.ends {Q₁ : Locals M → M.Store → Prop} {K : List (Frame M.toSorts) → Prop} {R : Value M → M.Store → Prop} {pc₁ : Nat} (h : Gets P H cx ag σ a pc L pc₁ Q₁)
    (next : ∀ L' σ', Q₁ L' σ' → Ends P H cx ag K σ' a pc₁ L' R) : Ends P H cx ag K σ a pc L R := fun dst a' pc' L' dst' below hK => by
  obtain ⟨j, L₁, σ₁, hj, hq₁⟩ := h dst (.alg a' pc' L' dst' :: below)
  obtain ⟨k, v, σ₂, hk, hq⟩ := next L₁ σ₁ hq₁ dst a' pc' L' dst' below hK
  exact ⟨j + k, v, σ₂, hj.trans hk, hq⟩
end

section
variable (has : HasMatching P)
include has

/-- One round at a place that the text has, or at its end: the matcher is called, and then something is found there, or the next round looks one place further. -/
theorem one_round {L₀ L : Locals M} {s : M.Str} {rer : Ref} {A : CharSet} {input : Ref} {i : Nat} (looks : Looks L₀ s rer A input) (h : AtRound L₀ L i) (rec : IsPlainRecord σ rer)
    (hi : M.contents σ input = ShortcutCorrect.listOf ((M.strUnits s).map Prim.nat)) (le : i ≤ (M.strUnits s).length) (short : (M.strUnits s).length ≤ 9007199254740991) (hb : 64 ≤ M.limits.bigIntBits) :
    match (M.strUnits s)[i]?.any A.chars.contains with
    | true => Gets P H cx ag σ n%"RegExpBuiltinExec" 53 L 95 fun L' σ' => Adds σ σ' ∧ ∃ y caps, L' = behind L₀ i y ∧ M.contents σ' y = stateOf input (i + 1) caps ∧
        M.contents σ' caps = ShortcutCorrect.listOf [] ∧ New σ y ∧ New σ caps ∧ y ≠ caps
    | false => Gets P H cx ag σ n%"RegExpBuiltinExec" 53 L 53 fun L' σ' => Adds σ σ' ∧ AtRound L₀ L' (i + 1) := by
  have at_ := has.fetch (a := n%"RegExpBuiltinExec") (by decide)
  have lk := h.since.looks looks
  have units := M.laws.strUnits_lt s
  have elems : M.elems σ input = (M.strUnits s).map Prim.nat := congrArg Contents.elems hi
  have there : M.contents σ input ≠ .none M.toSorts := by rw [hi]; exact fun e => nomatch congrArg Contents.kind e
  have is_ {σ : M.Store} {L : Locals M} {x : Nat} {b c : Bool} (hx : local? L x = .bool b) (E : Env M) : test E L (.is (.var x) (.lit (.bool c))) σ = .ok (b == c) σ := test_bool hx
  -- up to the call of the matcher
  have first : Gets P H cx ag σ n%"RegExpBuiltinExec" 53 L 79 fun L' σ' =>
      σ' = σ ∧ Since L₀ L' ∧ local? L' 3 = Prim.nat i ∧ local? L' 10 = .bool false ∧ local? L' 13 = Prim.nat i ∧ local? L' 33 = .bool false := by
    refine .yes (at_ 53) (is_ h.going) (.no (at_ 54) (fun E => ?_) (.eval (at_ 59) (v := Prim.nat i) (σ' := σ) (fun E => ?_) ?_))
    · exact (test_compare .gt (a := i) (b := (M.strUnits s).length) (eval_var h.place nofun) (eval_var lk.length nofun)).trans (congrArg (Res.ok · σ) (decide_eq_false (by omega)))
    · rw [eval_prim (vs := [.list input, Prim.nat i]) (args_var lk.input (args_var h.place rfl))]
      show Prim.indexIn input i σ = _
      unfold Prim.indexIn charactersOf
      rw [elems, natsOf_nat]
      simp only [characterAt_self _ i 0 units le, Nat.zero_add]
    have size : (setLocal L 13 (Prim.nat i)).size = 36 := by rw [size_setLocal, lk.size]
    have since : Since L₀ (setLocal (setLocal L 13 (Prim.nat i)) 33 (.bool false)) := (h.since.set _ (by decide)).set _ (by decide)
    have full : local? (setLocal L 13 (Prim.nat i)) 9 = .bool false := (local?_apart _ (by decide)).trans lk.isFull
    have rest : Gets P H cx ag σ n%"RegExpBuiltinExec" 74 (setLocal (setLocal L 13 (Prim.nat i)) 33 (.bool false)) 79 fun L' σ' =>
        σ' = σ ∧ Since L₀ L' ∧ local? L' 3 = Prim.nat i ∧ local? L' 10 = .bool false ∧ local? L' 13 = Prim.nat i ∧ local? L' 33 = .bool false := by
      have h33 : local? (setLocal (setLocal L 13 (Prim.nat i)) 33 (.bool false)) 33 = .bool false := local?_same _ (by rw [size]; decide)
      refine .no (at_ 74) (is_ h33) (.here ⟨rfl, since, ?_, ?_, ?_, h33⟩)
      · exact (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h.place)
      · exact (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h.going)
      · exact (local?_apart _ (by decide)).trans (local?_same _ (by rw [lk.size]; decide))
    refine .branch (at_ 60) (b := M.has n%"empty-match-inside-a-pair") (fun E => rfl) (fun _ => ?_) fun _ => ?_
    · exact .no (at_ 61) (is_ full) (.eval (at_ 71) (v := .bool false) (fun E => rfl) (.jump (at_ 72) rest))
    · exact .eval (at_ 73) (v := .bool false) (fun E => rfl) rest
  -- what the matcher gives, as a local
  let Called (L' : Locals M) (σ' : M.Store) : Prop := Adds σ σ' ∧ Since L₀ L' ∧ local? L' 3 = Prim.nat i ∧ local? L' 10 = .bool false ∧ local? L' 13 = Prim.nat i ∧ local? L' 33 = .bool false ∧
    ∃ caps, New σ caps ∧ M.contents σ' caps = ShortcutCorrect.listOf [] ∧ Found σ σ' A.chars input caps (M.strUnits s) i (local? L' 12)
  have called : Gets P H cx ag σ n%"RegExpBuiltinExec" 53 L 80 Called := by
    refine first.then fun L₁ σ₁ ⟨e, since, h3, h10, h13, h33⟩ => ?_
    subst e
    have lk₁ := since.looks looks
    refine .value (at_ 79) (fun E => args_var lk₁.matcher (args_var lk₁.input (args_var h13 rfl))) (pattern_matcher has rec elems there units le) fun v σ₂ ⟨adds, caps, new, empty, found⟩ => .here ?_
    have h12 : local? (setLocal L₁ 12 v) 12 = v := local?_same _ (by rw [lk₁.size]; decide)
    exact ⟨adds, since.set _ (by decide), (local?_apart _ (by decide)).trans h3, (local?_apart _ (by decide)).trans h10, (local?_apart _ (by decide)).trans h13,
      (local?_apart _ (by decide)).trans h33, caps, new, empty, by rw [h12]; exact found⟩
  -- nothing there: the next round looks one place further
  have on (L₁ : Locals M) (σ₁ : M.Store) (h₁ : Called L₁ σ₁) (h12 : local? L₁ 12 = .enum n%"failure") :
      Gets P H cx ag σ₁ n%"RegExpBuiltinExec" 80 L₁ 53 fun L' σ' => Adds σ σ' ∧ AtRound L₀ L' (i + 1) := by
    obtain ⟨adds, since, h3, h10, h13, h33, -⟩ := h₁
    have lk₁ := since.looks looks
    have next : Gets P H cx ag σ₁ n%"RegExpBuiltinExec" 89 (setLocal L₁ 3 (Prim.nat (i + 1))) 53 fun L' σ' => Adds σ σ' ∧ AtRound L₀ L' (i + 1) :=
      .jump (at_ 89) (.loop (at_ 94) (.here ⟨adds, since.set _ (by decide), local?_same _ (by rw [lk₁.size]; decide), (local?_apart _ (by decide)).trans h10⟩))
    refine .yes (at_ 80) (fun E => (test_is (v := .enum n%"failure") (w := .enum n%"failure") (eval_var h12 nofun) rfl).trans rfl) (.no (at_ 81) (is_ lk₁.isSticky)
      (.branch (at_ 85) (b := M.has n%"empty-match-inside-a-pair") (fun E => rfl) (fun _ => ?_) fun _ => ?_))
    · exact .eval (at_ 86) (v := Prim.nat (i + 1)) (σ' := σ₁) (fun E => eval_add (a := i) (b := 1) (eval_var h3 nofun) rfl) (.jump (at_ 87) next)
    · refine .gives (at_ 88) (vs := [.str s, Prim.nat i, .bool false]) (fun E => args_var lk₁.text (args_var h3 (args_var lk₁.isFull rfl))) (advanced has (by omega) hb) fun v σ₂ ⟨e, e'⟩ => ?_
      subst e; subst e'
      exact next
  -- something there: a MatchState
  have out (L₁ : Locals M) (σ₁ : M.Store) (h₁ : Called L₁ σ₁) {y caps : Ref} (h12 : local? L₁ 12 = .record y) (contents : M.contents σ₁ y = stateOf input (i + 1) caps) :
      Gets P H cx ag σ₁ n%"RegExpBuiltinExec" 80 L₁ 95 fun L' σ' => σ' = σ₁ ∧ L' = behind L₀ i y := by
    obtain ⟨adds, since, h3, h10, h13, h33, -⟩ := h₁
    have lk₁ := since.looks looks
    have kind : M.kind σ₁ y = some n%"MatchState" := congrArg Contents.kind contents
    refine .no (at_ 80) (fun E => (test_is (v := .record y) (w := .enum n%"failure") (eval_var h12 nofun) rfl).trans rfl) (.assert (at_ 90) (fun E => is_state h12 kind) (.no (at_ 91) (is_ lk₁.isFull)
      (.eval (at_ 93) (v := .bool true) (σ' := σ₁) (fun E => rfl) (.loop (at_ 94) (.no (at_ 53) (is_ (b := true) (local?_same _ (by rw [lk₁.size]; decide))) (.here ⟨rfl, ?_⟩))))))
    exact (since.set _ (by decide)).behind looks.size ((local?_apart _ (by decide)).trans h3) (local?_same _ (by rw [lk₁.size]; decide)) ((local?_apart _ (by decide)).trans h12)
      ((local?_apart _ (by decide)).trans h13) ((local?_apart _ (by decide)).trans h33)
  split
  · next hit =>
    refine called.then fun L₁ σ₁ h₁ => ?_
    obtain ⟨adds, -, -, -, -, -, caps, newCaps, empty, found⟩ := id h₁
    unfold Found at found
    cases hu : (M.strUnits s)[i]? with
    | none => rw [hu] at hit; cases hit
    | some u =>
      rw [hu] at hit found
      simp only [show A.chars.contains u = true from hit] at found
      obtain ⟨y, h12, contents, newY⟩ := found
      refine (out L₁ σ₁ h₁ h12 contents).then fun L' σ' ⟨e, e'⟩ => .here ?_
      subst e
      exact ⟨adds, y, caps, e', contents, empty, newY, newCaps, fun e => by rw [e, empty] at contents; cases congrArg Contents.kind contents⟩
  · next miss =>
    refine called.then fun L₁ σ₁ h₁ => on L₁ σ₁ h₁ ?_
    obtain ⟨-, -, -, -, -, -, caps, -, -, found⟩ := h₁
    unfold Found at found
    cases hu : (M.strUnits s)[i]? with
    | none => rw [hu] at found; exact found
    | some u =>
      rw [hu] at miss found
      simp only [show A.chars.contains u = false from miss] at found
      exact found

/-- The loop, from a place that the text has or from its end: it looks as far as the first code unit that is in the set, and returns *null* when there is none. -/
theorem the_loop {L₀ : Locals M} {s : M.Str} {rer : Ref} {A : CharSet} {input : Ref} (looks : Looks L₀ s rer A input) (rec : IsPlainRecord σ rer)
    (hi : M.contents σ input = ShortcutCorrect.listOf ((M.strUnits s).map Prim.nat)) (short : (M.strUnits s).length ≤ 9007199254740991) (hb : 64 ≤ M.limits.bigIntBits) :
    ∀ (left i : Nat) {L : Locals M} {σ₁ : M.Store}, (M.strUnits s).length ≤ i + left → i ≤ (M.strUnits s).length → Adds σ σ₁ → AtRound L₀ L i →
      let j := i + firstOf A.chars ((M.strUnits s).drop i)
      (j < (M.strUnits s).length ∧ Gets P H cx ag σ₁ n%"RegExpBuiltinExec" 53 L 95 fun L' σ' => Adds σ σ' ∧ ∃ y caps, L' = behind L₀ j y ∧ M.contents σ' y = stateOf input (j + 1) caps ∧
          M.contents σ' caps = ShortcutCorrect.listOf [] ∧ New σ y ∧ New σ caps ∧ y ≠ caps) ∨
        (j = (M.strUnits s).length ∧ ∀ K, Ends P H cx ag K σ₁ n%"RegExpBuiltinExec" 53 L fun v σ' => Adds σ σ' ∧ v = .normal .null) := by
  have at_ := has.fetch (a := n%"RegExpBuiltinExec") (by decide)
  have there : M.contents σ input ≠ .none M.toSorts := by rw [hi]; exact fun e => nomatch congrArg Contents.kind e
  intro left
  induction left with
  | zero =>
    intro i L σ₁ full le adds h
    obtain rfl : i = (M.strUnits s).length := by omega
    refine .inr ⟨by rw [List.drop_length]; rfl, fun K => ?_⟩
    -- at the end of the text nothing is found, and then it's behind the end
    have round := one_round (H := H) (cx := cx) (ag := ag) has looks h (rec.keeps adds.keeps) ((adds.keeps input there).trans hi) le short hb
    rw [List.getElem?_eq_none (Nat.le_refl _)] at round
    refine Gets.ends (show Gets P H cx ag σ₁ n%"RegExpBuiltinExec" 53 L 53 fun L' σ' => Adds σ₁ σ' ∧ AtRound L₀ L' ((M.strUnits s).length + 1) from round) fun L' σ' ⟨adds', h'⟩ => ?_
    have lk := h'.since.looks looks
    refine .yes (at_ 53) (fun E _ => test_bool h'.going) (.yes (at_ 54) (fun E _ => ?_) (.no (at_ 55) (fun E _ => ?_) (.ret (at_ 58) (fun E _ => rfl) ⟨adds.trans adds', rfl⟩)))
    · exact (test_compare .gt (a := ((M.strUnits s).length + 1 : Nat)) (b := (M.strUnits s).length) (eval_var h'.place nofun) (eval_var lk.length nofun)).trans
        (congrArg (Res.ok · σ') (decide_eq_true (by omega)))
    · exact test_or (b := false) (b' := false) (test_bool lk.isGlobal) (test_bool lk.isSticky)
  | succ left ih =>
    intro i L σ₁ full le adds h
    by_cases less : i < (M.strUnits s).length
    case neg => exact ih i (by omega) le adds h
    obtain ⟨u, hu⟩ : ∃ u, (M.strUnits s)[i]? = some u := ⟨_, List.getElem?_eq_getElem less⟩
    have round := one_round (H := H) (cx := cx) (ag := ag) has looks h (rec.keeps adds.keeps) ((adds.keeps input there).trans hi) le short hb
    rw [hu] at round
    rw [firstOf_drop hu]
    cases hc : A.chars.contains u with
    | true =>
      simp only [Option.any_some, hc] at round
      refine .inl ⟨less, round.then fun L' σ' ⟨adds', y, caps, e, contents, empty, newY, newCaps, ne⟩ => .here ⟨adds.trans adds', y, caps, e, contents, empty, newY.before adds, newCaps.before adds, ne⟩⟩
    | false =>
      simp only [Option.any_some, hc] at round
      have rest (L' : Locals M) (σ' : M.Store) (adds' : Adds σ₁ σ') (h' : AtRound L₀ L' (i + 1)) := ih (i + 1) (by omega) less (adds.trans adds') h'
      have e : i + (firstOf A.chars ((M.strUnits s).drop (i + 1)) + 1) = i + 1 + firstOf A.chars ((M.strUnits s).drop (i + 1)) := by omega
      simp only [e]
      -- which of the two it is doesn't depend on where the round comes to
      have within := firstOf_le A.chars ((M.strUnits s).drop (i + 1))
      rw [List.length_drop] at within
      by_cases found : i + 1 + firstOf A.chars ((M.strUnits s).drop (i + 1)) < (M.strUnits s).length
      · refine .inl ⟨found, round.then fun L' σ' ⟨adds', h'⟩ => ?_⟩
        rcases rest L' σ' adds' h' with ⟨_, h⟩ | ⟨e, _⟩
        · exact h
        · omega
      · refine .inr ⟨by omega, fun K => Gets.ends (show Gets P H cx ag σ₁ n%"RegExpBuiltinExec" 53 L 53 fun L' σ' => Adds σ₁ σ' ∧ AtRound L₀ L' (i + 1) from round) fun L' σ' ⟨adds', h'⟩ => ?_⟩
        rcases rest L' σ' adds' h' with ⟨less, _⟩ | ⟨_, h⟩
        · omega
        · exact h K

/-- The locals of RegExpBuiltinExec where the List of the text's characters is made (step 13), when the pattern is one set of characters and has no flags that matter. -/
structure Begins (L : Locals M) (s : M.Str) (rer : Ref) (A : CharSet) : Prop where
  size : L.size = 36
  text : local? L 1 = .str s
  length : local? L 2 = Prim.nat (M.strUnits s).length
  place : local? L 3 = Prim.nat 0
  isGlobal : local? L 5 = .bool false
  isSticky : local? L 6 = .bool false
  matcher : local? L 8 = .closure n%"CompilePattern@Pattern.1#01" (patternCloser rer A)
  isFull : local? L 9 = .bool false
  going : local? L 10 = .bool false

/-- spec 028 FR3: what RegExpBuiltinExec comes to from there, for every text. When a code unit is in the set, that is step 15 with the place of the first one and a new
MatchState behind it, and else the result is *null*. All that is left behind is new. -/
theorem looks_for {L : Locals M} {s : M.Str} {rer : Ref} {A : CharSet} (h : Begins L s rer A) (rec : IsPlainRecord σ rer) (short : (M.strUnits s).length ≤ 9007199254740991)
    (hb : 64 ≤ M.limits.bigIntBits) :
    let j := firstOf A.chars (M.strUnits s)
    (j < (M.strUnits s).length ∧ Gets P H cx ag σ n%"RegExpBuiltinExec" 30 L 95 fun L' σ' => Adds σ σ' ∧ ∃ input y caps, L' = behind (setLocal L 11 (.list input)) j y ∧
        M.contents σ' y = stateOf input (j + 1) caps ∧ M.contents σ' caps = ShortcutCorrect.listOf [] ∧ New σ y ∧ New σ caps ∧ y ≠ caps) ∨
      (j = (M.strUnits s).length ∧ ∀ K, Ends P H cx ag K σ n%"RegExpBuiltinExec" 30 L fun v σ' => Adds σ σ' ∧ v = .normal .null) := by
  have at_ := has.fetch (a := n%"RegExpBuiltinExec") (by decide)
  obtain ⟨input, σ₁, h₁, l₁⟩ := newList_makes σ ((M.strUnits s).map Prim.nat : List (Value M))
  have adds : Adds σ σ₁ := .one h₁
  have hi : M.contents σ₁ input = ShortcutCorrect.listOf ((M.strUnits s).map Prim.nat) := (l₁.2 input).trans (ite_eq_left rfl)
  have apart {y : Nat} (hy : 11 ≠ y) : local? (setLocal L 11 (.list input)) y = local? L y := local?_apart _ hy
  have looks : Looks (setLocal L 11 (.list input)) s rer A input := ⟨by rw [size_setLocal, h.size], (apart (by decide)).trans h.text, (apart (by decide)).trans h.length,
    (apart (by decide)).trans h.isGlobal, (apart (by decide)).trans h.isSticky, (apart (by decide)).trans h.matcher, (apart (by decide)).trans h.isFull, local?_same _ (by rw [h.size]; decide)⟩
  have round : AtRound (setLocal L 11 (.list input)) (setLocal (setLocal L 11 (.list input)) 33 (.bool false)) 0 :=
    ⟨Since.set ⟨rfl, fun _ _ => rfl⟩ _ (by decide), (local?_apart _ (by decide)).trans ((apart (by decide)).trans h.place), (local?_apart _ (by decide)).trans ((apart (by decide)).trans h.going)⟩
  have up : Gets P H cx ag σ n%"RegExpBuiltinExec" 30 L 53 fun L' σ' => σ' = σ₁ ∧ L' = setLocal (setLocal L 11 (.list input)) 33 (.bool false) := by
    refine .eval (at_ 30) (v := .list input) (σ' := σ₁) (fun E => ?_) ?_
    · rw [eval_prim (vs := [.str s]) (args_var h.text rfl)]; exact h₁
    have rest : Gets P H cx ag σ₁ n%"RegExpBuiltinExec" 48 (setLocal (setLocal L 11 (.list input)) 33 (.bool false)) 53 fun L' σ' =>
        σ' = σ₁ ∧ L' = setLocal (setLocal L 11 (.list input)) 33 (.bool false) :=
      .no (at_ 48) (fun E => test_bool (local?_same _ (by rw [size_setLocal, h.size]; decide))) (.here ⟨rfl, rfl⟩)
    refine .branch (at_ 31) (b := M.has n%"pair-around-last-index") (fun E => rfl) (fun _ => ?_) fun _ => ?_
    · exact .no (at_ 32) (fun E => test_bool looks.isFull) (.eval (at_ 45) (v := .bool false) (fun E => rfl) (.jump (at_ 46) rest))
    · exact .eval (at_ 47) (v := .bool false) (fun E => rfl) rest
  have loop := the_loop (H := H) (cx := cx) (ag := ag) has looks (rec.keeps adds.keeps) hi short hb (M.strUnits s).length 0 (by omega) (Nat.zero_le _) (.none) round
  rw [List.drop_zero, Nat.zero_add] at loop
  refine loop.imp (fun ⟨less, h⟩ => ⟨less, up.then fun L' σ' ⟨e, e'⟩ => ?_⟩) fun ⟨all, h⟩ => ⟨all, fun K => up.ends fun L' σ' ⟨e, e'⟩ => ?_⟩
  · subst e; subst e'
    exact h.then fun L' σ' ⟨adds', y, caps, e, contents, empty, newY, newCaps, ne⟩ => .here ⟨adds.trans adds', input, y, caps, e, contents, empty, newY.before adds, newCaps.before adds, ne⟩
  · subst e; subst e'
    exact (h K).imp fun v σ' ⟨adds', e⟩ => ⟨adds.trans adds', e⟩

end

end Facts.Matching
