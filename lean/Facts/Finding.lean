import Facts.Rounding

/-!
# Where some code units are in others

StringIndexOf (§6.1.4.1) tries one place after the other. Here is the first place it finds, for all Strings and every place to begin, in every model, with every host, and for
every program that has these steps of ES2026 (spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect
open EcmaEngine.ShortcutCorrect.Dates (test_is test_compare test_and eval_var evalArgs_one evalArgs_two eval_prim eval_sub eval_add)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref}

/-- The first place from `i` on where some code units are in others, with `n` places left to look at. -/
def placeOf (us vs : List Nat) (i : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if (us.drop i).take vs.length = vs then some i else placeOf us vs (i + 1) n

/-- An empty search is at every place that is left. -/
theorem placeOf_empty (us : List Nat) (i : Nat) : ∀ n, placeOf us [] i (n + 1) = some i
  | _ => by simp [placeOf]

/-- The steps of StringIndexOf, when a program has them. -/
theorem fetch_index (own : P.def? n%"StringIndexOf" = (Es2026.def? n%"StringIndexOf").map Def.plain) (pc : Nat) :
    fetch P n%"StringIndexOf" pc = fetch Es2026 n%"StringIndexOf" pc :=
  fetch_same own pc

/-- The length of a String in a local. -/
theorem eval_length {E : Env M} {L : Locals M} {x : Nat} {s : M.Str} (hx : local? L x = .str s) :
    eval E L (.prim .stringLength [.var x]) σ = .ok (Prim.nat (M.strUnits s).length) σ := by
  rw [eval_prim (evalArgs_one (eval_var hx nofun) rfl), ← M.laws.strLength_eq]; rfl

/-- Whether a String is empty. -/
theorem test_empty {E : Env M} {L : Locals M} {x : Nat} {t : M.Str} (hx : local? L x = .str t) :
    test E L (.is (.var x) (.lit (.string u%""))) σ = .ok ((M.strUnits t).length == 0) σ := by
  have empty : M.strUnits (M.strLit u%"") = [] := M.laws.strUnits_lit _
  have same : isSame (Val.str t : Value M) (.str (M.strLit u%"")) = ((M.strUnits t).length == 0) := by
    show M.strIs t (M.strLit u%"") = _
    rw [Bool.eq_iff_iff, M.laws.strIs_iff, empty]
    cases M.strUnits t <;> simp
  exact (test_is (w := .str (M.strLit u%"")) (eval_var hx nofun) rfl).trans (congrArg (Res.ok · σ) same)

/-- The integers from one place to another. -/
theorem eval_from_to {E : Env M} {L : Locals M} {e f : Exp} {a b : Int} (he : eval E L e σ = .ok (Dates.int a) σ) (hf : eval E L f σ = .ok (Dates.int b) σ) :
    eval E L (.prim .integersFromTo [e, f]) σ = .ok (.interval a (b - a + 1).toNat false) σ := by
  rw [eval_prim (evalArgs_two he hf)]; rfl

/-- A part of a String between two places that are in it. -/
theorem eval_substring {E : Env M} {L : Locals M} {s : M.Str} {a b : Nat} {e f g : Exp}
    (hs : eval E L e σ = .ok (.str s) σ) (ha : eval E L f σ = .ok (Prim.nat a) σ) (hb : eval E L g σ = .ok (Prim.nat b) σ)
    (hab : a ≤ b) (hbs : b ≤ (M.strUnits s).length) :
    eval E L (.prim .substring [e, f, g]) σ = .ok (.str (M.strSub s a b)) σ := by
  rw [eval_prim (evalArgs_one hs (evalArgs_one ha (evalArgs_one hb rfl)))]
  have ble1 : Nat.ble a b = true := Nat.ble_eq.mpr hab
  have ble2 : Nat.ble b (M.strLength s) = true := Nat.ble_eq.mpr (by rw [M.laws.strLength_eq]; exact hbs)
  show (match Nat.ble a b && Nat.ble b (M.strLength s) with | true => Prim.pure (.str (M.strSub s a b)) σ | false => _) = _
  rw [ble1, ble2]; rfl

/-- Whether two Strings are the same. -/
theorem test_same_str {E : Env M} {L : Locals M} {e f : Exp} {s t : M.Str} (he : eval E L e σ = .ok (.str s) σ) (hf : eval E L f σ = .ok (.str t) σ) :
    test E L (.is e f) σ = .ok (decide (M.strUnits s = M.strUnits t)) σ := by
  have same : isSame (Val.str s : Value M) (.str t) = decide (M.strUnits s = M.strUnits t) := by
    show M.strIs s t = _
    rw [Bool.eq_iff_iff, M.laws.strIs_iff, decide_eq_true_eq]
  exact (test_is he hf).trans (congrArg (Res.ok · σ) same)

/-- The part of a String at a place, when that place and the length of the search are in it. -/
theorem units_at {s : M.Str} {a n : Nat} (_h : a + n ≤ (M.strUnits s).length) :
    M.strUnits (M.strSub s a (a + n)) = ((M.strUnits s).drop a).take n := by
  rw [M.laws.strUnits_sub, List.drop_take, Nat.add_sub_cancel_left]

/-- How many places StringIndexOf looks at. -/
theorem places_left (len sl i : Nat) : (((len : Int) - sl - i + 1).toNat) = len + 1 - i - sl := by
  omega

/-- The loop of StringIndexOf: `k` places are left, beginning at `a`. -/
theorem index_loop (own : P.def? n%"StringIndexOf" = (Es2026.def? n%"StringIndexOf").map Def.plain) {s t : M.Str} :
    ∀ (k a : Nat) {L : Locals M}, L.size = 8 → local? L 0 = .str s → local? L 1 = .str t →
    local? L 3 = Prim.nat (M.strUnits s).length → local? L 4 = Prim.nat (M.strUnits t).length → local? L 7 = .interval a k false →
    (k = 0 ∨ a + k + (M.strUnits t).length = (M.strUnits s).length + 1) →
      Ends P H cx ag anywhere σ n%"StringIndexOf" 5 L fun v σ' =>
        (v = match placeOf (M.strUnits s) (M.strUnits t) a k with | some j => Prim.nat j | none => .enum n%"not-found") ∧ σ' = σ
  | 0, a, L, hs, h0, h1, h3, h4, h7, _ => by
    have hf : fetch P n%"StringIndexOf" 5 = some ⟨4, .next 5 7 4⟩ := (fetch_index own 5).trans rfl
    refine .past hf (by rw [h7]; rfl) ?_
    have hf10 : fetch P n%"StringIndexOf" 10 = some ⟨5, .ret (.lit (.enum n%"not-found"))⟩ := (fetch_index own 10).trans rfl
    exact .ret hf10 (fun E _ => rfl) ⟨rfl, rfl⟩
  | k + 1, a, L, hs, h0, h1, h3, h4, h7, hk => by
    have room : a + (M.strUnits t).length ≤ (M.strUnits s).length := by
      cases hk with
      | inl h => cases h
      | inr h => omega
    have hf : fetch P n%"StringIndexOf" 5 = some ⟨4, .next 5 7 4⟩ := (fetch_index own 5).trans rfl
    refine .next hf (v := Prim.nat a) (w := .interval (a + 1) k false) (by rw [h7]; rfl) ?_
    have h0' : local? (setLocal (setLocal L 7 (.interval (a + 1) k false)) 5 (Prim.nat a)) 0 = .str s := by locals
    have h4' : local? (setLocal (setLocal L 7 (.interval (a + 1) k false)) 5 (Prim.nat a)) 4 = Prim.nat (M.strUnits t).length := by locals
    have h5' : local? (setLocal (setLocal L 7 (.interval (a + 1) k false)) 5 (Prim.nat a)) 5 = Prim.nat a := by locals
    have hf6 : fetch P n%"StringIndexOf" 6 = some ⟨1025, .eval 6 (.prim .substring [.var 0, .var 5, .prim .add [.var 5, .var 4]])⟩ :=
      (fetch_index own 6).trans rfl
    refine .eval hf6 (v := .str (M.strSub s a (a + (M.strUnits t).length))) (fun E _ =>
      eval_substring (eval_var h0' nofun) (eval_var h5' nofun)
        (eval_add (eval_var h5' nofun) (eval_var h4' nofun)) (by omega) room) ?_
    have found : decide (M.strUnits (M.strSub s a (a + (M.strUnits t).length)) = M.strUnits t) =
        decide (((M.strUnits s).drop a).take (M.strUnits t).length = M.strUnits t) := by
      rw [units_at room]
    have hf7 : fetch P n%"StringIndexOf" 7 = some ⟨1026, .branch (.is (.var 6) (.var 1)) 1⟩ := (fetch_index own 7).trans rfl
    refine .branch hf7 (b := decide (((M.strUnits s).drop a).take (M.strUnits t).length = M.strUnits t))
      (fun E _ => (test_same_str (eval_var (by locals) nofun) (eval_var (by locals) nofun)).trans (congrArg (Res.ok · σ) found))
      (fun h => ?_) fun h => ?_
    · have hf8 : fetch P n%"StringIndexOf" 8 = some ⟨262656, .ret (.var 5)⟩ := (fetch_index own 8).trans rfl
      have h5'' : local? (setLocal (setLocal (setLocal L 7 (.interval (a + 1) k false)) 5 (Prim.nat a)) 6
          (.str (M.strSub s a (a + (M.strUnits t).length)))) 5 = Prim.nat a := (local?_apart _ (by decide)).trans h5'
      refine .ret hf8 (fun E _ => eval_var h5'' nofun) ⟨?_, rfl⟩
      have eq : ((M.strUnits s).drop a).take (M.strUnits t).length = M.strUnits t := of_decide_eq_true h
      simp [placeOf, eq]
    · have ne : ((M.strUnits s).drop a).take (M.strUnits t).length ≠ M.strUnits t := of_decide_eq_false h
      have hf9 : fetch P n%"StringIndexOf" 9 = some ⟨4, .loop 4⟩ := (fetch_index own 9).trans rfl
      refine .loop hf9 ?_
      let L' := setLocal (setLocal (setLocal L 7 (.interval (a + 1) k false)) 5 (Prim.nat a)) 6 (.str (M.strSub s a (a + (M.strUnits t).length)))
      have hs' : L'.size = 8 := by simp only [L', size_setLocal, hs]
      have h0'' : local? L' 0 = .str s := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h0))
      have h1'' : local? L' 1 = .str t := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h1))
      have h3'' : local? L' 3 = Prim.nat (M.strUnits s).length := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h3))
      have h4'' : local? L' 4 = Prim.nat (M.strUnits t).length := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h4))
      have h7'' : local? L' 7 = .interval (a + 1) k false :=
        (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans (local?_same _ (by simp only [hs]; decide)))
      have inv : k = 0 ∨ a + 1 + k + (M.strUnits t).length = (M.strUnits s).length + 1 := by
        by_cases hk0 : k = 0
        · exact .inl hk0
        · refine .inr ?_
          omega
      refine (index_loop (s := s) (t := t) own k (a + 1) hs' h0'' h1'' h3'' h4'' h7'' inv).imp fun v σ' ⟨e, kσ⟩ => ⟨?_, kσ⟩
      rw [e]
      simp [placeOf, ne]

/-- StringIndexOf (§6.1.4.1) -/
theorem indexOf_steps (own : P.def? n%"StringIndexOf" = (Es2026.def? n%"StringIndexOf").map Def.plain) (s t : M.Str) (i : Nat) :
    EndsIn P H cx ag σ n%"StringIndexOf" [.str s, .str t, Prim.nat i] fun v σ' =>
      (v = match placeOf (M.strUnits s) (M.strUnits t) i (M.strLength s + 1 - i - M.strLength t) with
        | some j => Prim.nat j
        | none => .enum n%"not-found") ∧ σ' = σ := by
  have size8 : (match Es2026.def? n%"StringIndexOf" with | some (.proc q) => q.size | _ => 0) = 8 := rfl
  have hs : (initialLocals (M := M) [.str s, .str t, Prim.nat i] 8).size = 8 := rfl
  have hf0 : fetch P n%"StringIndexOf" 0 = some ⟨1, .eval 3 (.prim .stringLength [.var 0])⟩ := (fetch_index own 0).trans rfl
  have h0 : local? (initialLocals (M := M) [.str s, .str t, Prim.nat i] 8) 0 = .str s := by rw [local?_start]; rfl
  refine ⟨_, own, rfl, rfl, ?_⟩
  change Ends P H cx ag anywhere σ _ 0 (initialLocals [.str s, .str t, Prim.nat i] 8) _
  refine .eval hf0 (v := Prim.nat (M.strUnits s).length) (fun E _ => eval_length h0) ?_
  have h1 : local? (setLocal (initialLocals (M := M) [.str s, .str t, Prim.nat i] 8) 3 (Prim.nat (M.strUnits s).length)) 1 = .str t :=
    (local?_apart _ (by decide)).trans (by rw [local?_start]; rfl)
  have h2 : local? (setLocal (initialLocals (M := M) [.str s, .str t, Prim.nat i] 8) 3 (Prim.nat (M.strUnits s).length)) 2 = Prim.nat i :=
    (local?_apart _ (by decide)).trans (by rw [local?_start]; rfl)
  have h3 : local? (setLocal (initialLocals (M := M) [.str s, .str t, Prim.nat i] 8) 3 (Prim.nat (M.strUnits s).length)) 3 = Prim.nat (M.strUnits s).length :=
    local?_same _ (by rw [hs]; decide)
  have hf1 : fetch P n%"StringIndexOf" 1 = some ⟨2, .branch (.and [.is (.var 1) (.lit (.string u%"")), .compare .le (.var 2) (.var 3)]) 1⟩ :=
    (fetch_index own 1).trans rfl
  refine .branch hf1
    (b := ((M.strUnits t).length == 0) && decide (i ≤ (M.strUnits s).length))
    (fun E _ => test_and (test_empty h1)
      (fun _ => (test_compare .le (a := i) (b := (M.strUnits s).length) (eval_var h2 nofun) (eval_var h3 nofun)).trans
        (congrArg (Res.ok · σ) (by rw [decide_eq_decide]; omega)))
      fun _ => rfl)
    (fun h => ?_) fun h => ?_
  · have hf2 : fetch P n%"StringIndexOf" 2 = some ⟨512, .ret (.var 2)⟩ := (fetch_index own 2).trans rfl
    refine .ret hf2 (fun E _ => eval_var h2 nofun) ⟨?_, rfl⟩
    rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have empty : M.strUnits t = [] := List.eq_nil_of_length_eq_zero h.1
    have fuel : M.strLength s + 1 - i - M.strLength t = (M.strUnits s).length + 1 - i := by
      rw [M.laws.strLength_eq, M.laws.strLength_eq, empty]; simp
    rw [fuel, empty]
    have left : (M.strUnits s).length + 1 - i = ((M.strUnits s).length - i) + 1 := by omega
    rw [left, placeOf_empty]
  · have hf3 : fetch P n%"StringIndexOf" 3 = some ⟨3, .eval 4 (.prim .stringLength [.var 1])⟩ := (fetch_index own 3).trans rfl
    refine .eval hf3 (v := Prim.nat (M.strUnits t).length) (fun E _ => eval_length (by locals)) ?_
    have h2' : local? (setLocal (setLocal (initialLocals (M := M) [.str s, .str t, Prim.nat i] 8) 3 (Prim.nat (M.strUnits s).length)) 4
        (Prim.nat (M.strUnits t).length)) 2 = Prim.nat i := by locals
    have h3' : local? (setLocal (setLocal (initialLocals (M := M) [.str s, .str t, Prim.nat i] 8) 3 (Prim.nat (M.strUnits s).length)) 4
        (Prim.nat (M.strUnits t).length)) 3 = Prim.nat (M.strUnits s).length := by locals
    have h4' : local? (setLocal (setLocal (initialLocals (M := M) [.str s, .str t, Prim.nat i] 8) 3 (Prim.nat (M.strUnits s).length)) 4
        (Prim.nat (M.strUnits t).length)) 4 = Prim.nat (M.strUnits t).length := by locals
    have hf4 : fetch P n%"StringIndexOf" 4 =
        some ⟨4, .eval 7 (.elements (.prim .integersFromTo [.var 2, .prim .sub [.var 3, .var 4]]))⟩ := (fetch_index own 4).trans rfl
    refine .eval hf4 (v := .interval i ((((M.strUnits s).length : Int) - (M.strUnits t).length - i + 1).toNat) false) (σ' := σ) (fun E _ => ?_) ?_
    · show elementsOf (eval E _ (.prim .integersFromTo [.var 2, .prim .sub [.var 3, .var 4]]) σ) = _
      rw [eval_from_to (eval_var h2' nofun) (eval_sub (eval_var h3' nofun) (eval_var h4' nofun))]; rfl
    have count := places_left (M.strUnits s).length (M.strUnits t).length i
    rw [M.laws.strLength_eq, M.laws.strLength_eq, ← count]
    refine index_loop own _ i (by simp only [size_setLocal, hs]) (by locals) (by locals) (by locals) (by locals) (by locals) ?_
    by_cases z : (((M.strUnits s).length : Int) - (M.strUnits t).length - i + 1).toNat = 0
    · exact .inl z
    · refine .inr ?_
      rw [count] at z
      omega

end Facts
