import Facts.PatternSteps

/-!
# What `exec` finds in a text

RegExpBuiltinExec (§22.2.7.2) asks the matcher of a pattern at one place of the text after the other, until it finds something. `looks_for` says what this loop comes to for every text and every pattern
that `Pattern` can say: what `Pattern.exec` says, the first place where the pattern matches and where that match ends, or *null*.

The expression has neither the flag `g` nor `y`, and no flag for Unicode. What comes behind the loop, where the result is made an Array, are ordinary steps that a run with unknowns can take.
-/

namespace Facts.PatternSteps

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Dates Facts.Matching

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' : M.Store} {cx : List Ref} {ag : Ref}

section
variable (has : HasMatching P) {input : Ref} {us : List Nat}
include has

/-- The matcher of a whole pattern (§22.2.2.2, step 2) at a place of the text. -/
theorem pattern_ends {rer : Ref} {ignoreCase : Bool} {f : Value M} {m : Nat → (Nat → Option Nat) → Option Nat} {i : Nat} (isRec : IsRecord σ rer ignoreCase) (text : IsInput σ input us)
    (small : ∀ u ∈ us, u ≤ 65535) (le : i ≤ us.length) (hf : Matches P H cx ag σ input us f m) :
    ClosureEnds P H cx ag σ n%"CompilePattern@Pattern.1#01" [.record rer, f, .list input, Prim.nat i] fun v σ' => Adds σ σ' ∧ Says σ σ' input v (m i some) := by
  have at_ := has.fetch (a := n%"CompilePattern@Pattern.1#01") (by decide)
  have size : M.length σ input = us.length := by rw [M.laws.length_eq, text.elems, List.length_map]
  have points (E : Env M) : isA E σ (.listOf (.kind .codePoint)) (.list input) = true := by
    show ((M.elems σ input).all fun w => isAIn false E σ (.kind .codePoint) w) = true
    rw [text.elems, List.all_map, List.all_eq_true]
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
  obtain ⟨caps, σ₁, h₁, l₁⟩ := newList_makes σ ([] : List (Value M))
  refine .eval (at_ 3) (v := .list caps) (σ' := σ₁) (fun E _ => ?_) ?_
  · refine (eval_prim (vs := [Prim.nat 0, .undefined]) (evalArgs_one (eval_field rfl isRec.groups nofun) rfl)).trans ?_
    exact h₁
  refine .eval (at_ 4) (fun E _ => eval_record (vs := [.list input, Prim.nat i, .list caps]) rfl (evalAll_cons rfl (evalAll_cons rfl (evalAll_cons rfl rfl)))) ?_
  generalize hx : M.alloc σ₁ n%"MatchState" ([n%"Input", n%"EndIndex", n%"Captures"].zip [.list input, Prim.nat i, .list caps]) = made
  have made₁ : Adds σ₁ made.2 := by rw [← hx]; exact .record .none _ _
  have adds : Adds σ made.2 := (Adds.one h₁).trans made₁
  have empty : M.contents σ₁ caps = ShortcutCorrect.listOf [] := (l₁.2 caps).trans (ite_eq_left rfl)
  have state : IsAt σ made.2 (.record made.1) input i := by
    refine ⟨made.1, caps, rfl, ?_, (made₁.keeps caps (by rw [empty]; exact fun e => nomatch congrArg Contents.kind e)).trans empty, (Adds.one h₁).empty (by rw [← hx]; exact M.laws.alloc_new ..), l₁.1⟩
    have := M.laws.alloc_contents σ₁ n%"MatchState" ([n%"Input", n%"EndIndex", n%"Captures"].zip [.list input, Prim.nat i, .list caps]) made.1
    rw [hx, ite_eq_left rfl] at this
    exact this
  obtain ⟨b, fcaps, rfl, hf⟩ := hf
  -- the last continuation gives the MatchState itself
  have last : Goes P H cx ag σ made.2 input us i (.closure n%"CompilePattern@Pattern.1#01#01" []) some := by
    refine ⟨_, _, rfl, fun τ _ y j _ _ hy => ?_⟩
    have in_ := has.fetch (a := n%"CompilePattern@Pattern.1#01#01") (by decide)
    refine ⟨_, has n%"CompilePattern@Pattern.1#01#01" (by decide), rfl, rfl, rfl, .assert (in_ 0) (fun E _ => is_at rfl hy) (.ret (in_ 1) (v := y) (σ' := τ) (fun E _ => ?_) ⟨.none, hy⟩)⟩
    exact eval_var rfl (Says.there (e := some j) hy)
  refine ends_value (b := b) (caps := fcaps) (at_ 5) (vs := [.record made.1, .closure n%"CompilePattern@Pattern.1#01#01" []]) (fun E _ => rfl) (hf made.2 adds (.record made.1) i _ some le state last)
    fun v σ' ⟨adds', hv⟩ => ?_
  exact .ret (at_ 6) (fun E _ => eval_var (local?_same _ (show 7 < 8 by decide)) hv.there) ⟨adds.trans adds', hv⟩

end

/-! ## The loop -/

/-- The locals of RegExpBuiltinExec that its loop reads and doesn't change: the text is `s`, the List of its code units is `input`, and the pattern has no flags that matter. -/
structure Looks (L : Locals M) (s : M.Str) (rer : Ref) (f : Value M) (input : Ref) : Prop where
  size : L.size = 36
  text : local? L 1 = .str s
  length : local? L 2 = Prim.nat (M.strUnits s).length
  isGlobal : local? L 5 = .bool false
  isSticky : local? L 6 = .bool false
  matcher : local? L 8 = .closure n%"CompilePattern@Pattern.1#01" [.record rer, f]
  isFull : local? L 9 = .bool false
  input : local? L 11 = .list input

theorem Looks.since {L₀ L : Locals M} {s : M.Str} {rer : Ref} {f : Value M} {input : Ref} (hl : Looks L₀ s rer f input) (h : Since L₀ L) : Looks L s rer f input :=
  ⟨h.size.trans hl.size, (h.same 1 (by decide)).trans hl.text, (h.same 2 (by decide)).trans hl.length, (h.same 5 (by decide)).trans hl.isGlobal, (h.same 6 (by decide)).trans hl.isSticky,
    (h.same 8 (by decide)).trans hl.matcher, (h.same 9 (by decide)).trans hl.isFull, (h.same 11 (by decide)).trans hl.input⟩

section
variable (has : HasMatching P)
include has

/-- One round at a place that the text has, or at its end: the matcher is called, and then something is found there, or the next round looks one place further. -/
theorem one_round {L₀ L : Locals M} {s : M.Str} {rer : Ref} {ignoreCase : Bool} {f : Value M} {m : Nat → (Nat → Option Nat) → Option Nat} {input : Ref} {i : Nat} (looks : Looks L₀ s rer f input)
    (h : AtRound L₀ L i) (isRec : IsRecord σ rer ignoreCase) (text : IsInput σ input (M.strUnits s)) (le : i ≤ (M.strUnits s).length) (short : (M.strUnits s).length ≤ 9007199254740991)
    (hb : 64 ≤ M.limits.bigIntBits) (hf : Matches P H cx ag σ input (M.strUnits s) f m) :
    match m i some with
    | some e => Gets P H cx ag σ n%"RegExpBuiltinExec" 53 L 95 fun L' σ' => Adds σ σ' ∧ ∃ y, L' = behind L₀ (Prim.nat i) y ∧ IsAt σ σ' (.record y) input e
    | none => Gets P H cx ag σ n%"RegExpBuiltinExec" 53 L 53 fun L' σ' => Adds σ σ' ∧ AtRound L₀ L' (i + 1) := by
  have at_ := has.fetch (a := n%"RegExpBuiltinExec") (by decide)
  have lk := looks.since h.since
  have units : ∀ u ∈ M.strUnits s, u < 65536 := M.laws.strUnits_lt s
  have is_ {σ : M.Store} {L : Locals M} {x : Nat} {b c : Bool} (hx : local? L x = .bool b) (E : Env M) : test E L (.is (.var x) (.lit (.bool c))) σ = .ok (b == c) σ := test_bool hx
  -- up to the call of the matcher
  have first : Gets P H cx ag σ n%"RegExpBuiltinExec" 53 L 79 fun L' σ' =>
      σ' = σ ∧ Since L₀ L' ∧ local? L' 3 = Prim.nat i ∧ local? L' 10 = .bool false ∧ local? L' 13 = Prim.nat i ∧ local? L' 33 = .bool false := by
    refine .yes (at_ 53) (is_ h.going) (.no (at_ 54) (fun E => ?_) (.eval (at_ 59) (v := Prim.nat i) (σ' := σ) (fun E => ?_) ?_))
    · exact (test_compare .gt (a := i) (b := (M.strUnits s).length) (eval_var h.place nofun) (eval_var lk.length nofun)).trans (congrArg (Res.ok · σ) (decide_eq_false (by omega)))
    · rw [eval_prim (vs := [.list input, Prim.nat i]) (args_var lk.input (args_var h.place rfl))]
      show Prim.indexIn input i σ = _
      unfold Prim.indexIn charactersOf
      rw [text.elems, natsOf_nat]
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
    Says σ σ' input (local? L' 12) (m i some)
  have called : Gets P H cx ag σ n%"RegExpBuiltinExec" 53 L 80 Called := by
    refine first.then fun L₁ σ₁ ⟨e, since, h3, h10, h13, h33⟩ => ?_
    subst e
    have lk₁ := looks.since since
    refine .value (at_ 79) (fun E => args_var lk₁.matcher (args_var lk₁.input (args_var h13 rfl))) (pattern_ends has isRec text (fun u hu => Nat.le_of_lt_succ (units u hu)) le hf)
      fun v σ₂ ⟨adds, hv⟩ => .here ?_
    have h12 : local? (setLocal L₁ 12 v) 12 = v := local?_same _ (by rw [lk₁.size]; decide)
    exact ⟨adds, since.set _ (by decide), (local?_apart _ (by decide)).trans h3, (local?_apart _ (by decide)).trans h10, (local?_apart _ (by decide)).trans h13,
      (local?_apart _ (by decide)).trans h33, by rw [h12]; exact hv⟩
  split
  · next e he =>
    -- something there: a MatchState
    refine called.then fun L₁ σ₁ ⟨adds, since, h3, h10, h13, h33, hv⟩ => ?_
    rw [he] at hv
    obtain ⟨y, caps, h12, contents, hcaps, newY, newCaps⟩ := (show IsAt σ σ₁ (local? L₁ 12) input e from hv).state
    have lk₁ := looks.since since
    refine .no (at_ 80) (fun E => (test_is (v := .record y) (w := .enum n%"failure") (eval_var h12 nofun) rfl).trans rfl) (.assert (at_ 90) (fun E => is_state h12 (congrArg Contents.kind contents))
      (.no (at_ 91) (is_ lk₁.isFull) (.eval (at_ 93) (v := .bool true) (σ' := σ₁) (fun E => rfl) (.loop (at_ 94) (.no (at_ 53) (is_ (b := true) (local?_same _ (by rw [lk₁.size]; decide)))
        (.here ⟨adds, y, ?_, ⟨y, caps, rfl, contents, hcaps, newY, newCaps⟩⟩))))))
    exact (since.set _ (by decide)).behind looks.size ((local?_apart _ (by decide)).trans h3) (local?_same _ (by rw [lk₁.size]; decide)) ((local?_apart _ (by decide)).trans h12)
      ((local?_apart _ (by decide)).trans h13) ((local?_apart _ (by decide)).trans h33)
  · next he =>
    -- nothing there: the next round looks one place further
    refine called.then fun L₁ σ₁ ⟨adds, since, h3, h10, h13, h33, hv⟩ => ?_
    rw [he] at hv
    have h12 : local? L₁ 12 = .enum n%"failure" := hv
    have lk₁ := looks.since since
    have next : Gets P H cx ag σ₁ n%"RegExpBuiltinExec" 89 (setLocal L₁ 3 (Prim.nat (i + 1))) 53 fun L' σ' => Adds σ σ' ∧ AtRound L₀ L' (i + 1) :=
      .jump (at_ 89) (.loop (at_ 94) (.here ⟨adds, since.set _ (by decide), local?_same _ (by rw [lk₁.size]; decide), (local?_apart _ (by decide)).trans h10⟩))
    refine .yes (at_ 80) (fun E => (test_is (v := .enum n%"failure") (w := .enum n%"failure") (eval_var h12 nofun) rfl).trans rfl) (.no (at_ 81) (is_ lk₁.isSticky)
      (.branch (at_ 85) (b := M.has n%"empty-match-inside-a-pair") (fun E => rfl) (fun _ => ?_) fun _ => ?_))
    · exact .eval (at_ 86) (v := Prim.nat (i + 1)) (σ' := σ₁) (fun E => eval_add (a := i) (b := 1) (eval_var h3 nofun) rfl) (.jump (at_ 87) next)
    · refine .gives (at_ 88) (vs := [.str s, Prim.nat i, .bool false]) (fun E => args_var lk₁.text (args_var h3 (args_var lk₁.isFull rfl))) (advanced has (by omega) hb) fun v σ₂ ⟨e, e'⟩ => ?_
      subst e; subst e'
      exact next

/-- The loop, from a place that the text has or from its end: it looks for the first place where the pattern matches, and returns *null* when there is none. -/
theorem the_loop (patterns : HasPatterns P) (engine : Engine M) {L₀ : Locals M} {s : M.Str} {rer : Ref} {ignoreCase : Bool} {f : Value M} {p : Pattern} {input : Ref} (looks : Looks L₀ s rer f input)
    (isRec : IsRecord σ rer ignoreCase) (text : IsInput σ input (M.strUnits s)) (shape : ∀ σ' : M.Store, Keeps σ σ' → Shape P σ' rer ignoreCase p f)
    (short : (M.strUnits s).length ≤ 9007199254740991) (hb : 64 ≤ M.limits.bigIntBits) :
    ∀ (left i : Nat) {L : Locals M} {σ₁ : M.Store}, (M.strUnits s).length + 1 = i + left → i ≤ (M.strUnits s).length → Adds σ σ₁ → AtRound L₀ L i →
      match p.search M.unicode (M.strUnits s) left i with
      | some (j, e) => Gets P H cx ag σ₁ n%"RegExpBuiltinExec" 53 L 95 fun L' σ' => Adds σ σ' ∧ ∃ y, L' = behind L₀ (Prim.nat j) y ∧ IsAt σ σ' (.record y) input e
      | none => ∀ K, Ends P H cx ag K σ₁ n%"RegExpBuiltinExec" 53 L fun v σ' => Adds σ σ' ∧ v = .normal .null := by
  have at_ := has.fetch (a := n%"RegExpBuiltinExec") (by decide)
  have small : ∀ u ∈ M.strUnits s, u ≤ 65535 := fun u hu => Nat.le_of_lt_succ (M.laws.strUnits_lt s u hu)
  intro left
  induction left with
  | zero => intro i _ _ h le; omega
  | succ left ih =>
    intro i L σ₁ full le adds h
    have round := one_round (H := H) (cx := cx) (ag := ag) has looks h (isRec.keeps adds.keeps) (text.keeps adds.keeps) le short hb
      (runs patterns engine (isRec.keeps adds.keeps) (text.keeps adds.keeps) small (shape σ₁ adds.keeps))
    unfold Pattern.search
    cases found : p.run M.unicode (M.strUnits s) i some with
    | some e =>
      rw [found] at round
      exact round.then fun L' σ' ⟨adds', y, e', is_⟩ => .here ⟨adds.trans adds', y, e', is_.before adds⟩
    | none =>
      rw [found] at round
      simp only
      by_cases last : i = (M.strUnits s).length
      · -- at the end of the text nothing is found, and then it's behind the end
        have none_left : left = 0 := by omega
        subst none_left
        show ∀ K, _
        intro K
        refine Gets.ends (show Gets P H cx ag σ₁ n%"RegExpBuiltinExec" 53 L 53 fun L' σ' => Adds σ₁ σ' ∧ AtRound L₀ L' (i + 1) from round) fun L' σ' ⟨adds', h'⟩ => ?_
        have lk := looks.since h'.since
        refine .yes (at_ 53) (fun E _ => test_bool h'.going) (.yes (at_ 54) (fun E _ => ?_) (.no (at_ 55) (fun E _ => ?_) (.ret (at_ 58) (fun E _ => rfl) ⟨adds.trans adds', rfl⟩)))
        · exact (test_compare .gt (a := (i + 1 : Nat)) (b := (M.strUnits s).length) (eval_var h'.place nofun) (eval_var lk.length nofun)).trans
            (congrArg (Res.ok · σ') (decide_eq_true (by omega)))
        · exact test_or (b := false) (b' := false) (test_bool lk.isGlobal) (test_bool lk.isSticky)
      · have rest (L' : Locals M) (σ' : M.Store) (adds' : Adds σ₁ σ') (h' : AtRound L₀ L' (i + 1)) := ih (i + 1) (by omega) (by omega) (adds.trans adds') h'
        cases later : p.search M.unicode (M.strUnits s) left (i + 1) with
        | none =>
          intro K
          refine Gets.ends (show Gets P H cx ag σ₁ n%"RegExpBuiltinExec" 53 L 53 fun L' σ' => Adds σ₁ σ' ∧ AtRound L₀ L' (i + 1) from round) fun L' σ' ⟨adds', h'⟩ => ?_
          have := rest L' σ' adds' h'
          rw [later] at this
          exact this K
        | some found =>
          obtain ⟨j, e⟩ := found
          refine (show Gets P H cx ag σ₁ n%"RegExpBuiltinExec" 53 L 53 fun L' σ' => Adds σ₁ σ' ∧ AtRound L₀ L' (i + 1) from round).then fun L' σ' ⟨adds', h'⟩ => ?_
          have := rest L' σ' adds' h'
          rw [later] at this
          exact this

/-- The locals of RegExpBuiltinExec where the List of the text's characters is made (step 13), for a pattern without flags that matter. -/
structure Begins (L : Locals M) (s : M.Str) (rer : Ref) (f : Value M) : Prop where
  size : L.size = 36
  text : local? L 1 = .str s
  length : local? L 2 = Prim.nat (M.strUnits s).length
  place : local? L 3 = Prim.nat 0
  isGlobal : local? L 5 = .bool false
  isSticky : local? L 6 = .bool false
  matcher : local? L 8 = .closure n%"CompilePattern@Pattern.1#01" [.record rer, f]
  isFull : local? L 9 = .bool false
  going : local? L 10 = .bool false

/-- spec 028 FR3: what RegExpBuiltinExec comes to from there, for every text and every pattern: step 15 with the place of the first match and a MatchState at its end, or the result *null*. `Pattern.exec`
says which. All that is left behind is new. -/
theorem looks_for (patterns : HasPatterns P) (engine : Engine M) {L : Locals M} {s : M.Str} {rer : Ref} {ignoreCase : Bool} {f : Value M} {p : Pattern} (h : Begins L s rer f) (isRec : IsRecord σ rer ignoreCase)
    (shape : ∀ σ' : M.Store, Keeps σ σ' → Shape P σ' rer ignoreCase p f) (short : (M.strUnits s).length ≤ 9007199254740991) (hb : 64 ≤ M.limits.bigIntBits) :
    match p.exec M.unicode (M.strUnits s) with
    | some (j, e) => Gets P H cx ag σ n%"RegExpBuiltinExec" 30 L 95 fun L' σ' => Adds σ σ' ∧ ∃ input y, L' = behind (setLocal L 11 (.list input)) (Prim.nat j) y ∧ IsAt σ σ' (.record y) input e
    | none => ∀ K, Ends P H cx ag K σ n%"RegExpBuiltinExec" 30 L fun v σ' => Adds σ σ' ∧ v = .normal .null := by
  have at_ := has.fetch (a := n%"RegExpBuiltinExec") (by decide)
  obtain ⟨input, σ₁, h₁, l₁⟩ := newList_makes σ ((M.strUnits s).map Prim.nat : List (Value M))
  have adds : Adds σ σ₁ := .one h₁
  have hi : M.contents σ₁ input = ShortcutCorrect.listOf ((M.strUnits s).map Prim.nat) := (l₁.2 input).trans (ite_eq_left rfl)
  have text : IsInput σ₁ input (M.strUnits s) := ⟨congrArg Contents.elems hi, by rw [hi]; exact fun e => nomatch congrArg Contents.kind e⟩
  have apart {y : Nat} (hy : 11 ≠ y) : local? (setLocal L 11 (.list input)) y = local? L y := local?_apart _ hy
  have looks : Looks (setLocal L 11 (.list input)) s rer f input := ⟨by rw [size_setLocal, h.size], (apart (by decide)).trans h.text, (apart (by decide)).trans h.length,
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
  have loop := the_loop (H := H) (cx := cx) (ag := ag) has patterns engine looks (isRec.keeps adds.keeps) text (fun σ' hk => shape σ' (adds.keeps.trans hk)) short hb ((M.strUnits s).length + 1) 0
    (by omega) (Nat.zero_le _) .none round
  unfold Pattern.exec
  split
  · next j e he =>
    rw [he] at loop
    refine up.then fun L' σ' ⟨e₁, e₂⟩ => ?_
    subst e₁; subst e₂
    exact loop.then fun L' σ' ⟨adds', y, e', is_⟩ => .here ⟨adds.trans adds', input, y, e', is_.before adds⟩
  · next he =>
    rw [he] at loop
    intro K
    refine up.ends fun L' σ' ⟨e₁, e₂⟩ => ?_
    subst e₁; subst e₂
    exact (loop K).imp fun v σ' ⟨adds', e⟩ => ⟨adds.trans adds', e⟩

end

end Facts.PatternSteps
