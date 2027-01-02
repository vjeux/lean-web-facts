import Facts.Making
import Facts.Pages.ForInSteps
import Facts.Visiting

/-!
# The own keys of an object

`o.[[OwnPropertyKeys]]()` of an ordinary object (§10.1.11): the array indices by size, then the other Strings and then the Symbols, each in the order in which they were made. `ownKeys` is that order as a function of
the list of keys, whatever they are (spec 025 FR5).
-/

namespace Facts.Walking

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties Facts.Own Facts.Setting Facts.Making
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field evalAll_two eval_var test_is test_not evalArgs_one)

/-- A program has the algorithms of a loop as a page has them, and what they call as ES2026 has it. -/
structure HasWalking (P : Machine.Program) : Prop where
  steps : ∀ a ∈ walking, P.def? a = (Steps.def? a).map Def.plain
  making : HasMaking P
  slots : P.slots.find? n%"For-In Iterator" = some [n%"Object", n%"ObjectWasVisited", n%"VisitedKeys", n%"RemainingKeys"]
  proxy : (P.objects.find? n%"Proxy exotic object").bind (find? n%"GetPrototypeOf") = some n%"Proxy exotic object.[[GetPrototypeOf]]"

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ₂ σ' τ : M.Store} {K : List (Frame M.toSorts) → Prop}

theorem HasWalking.fetch (has : HasWalking P) {a : AlgId} (ha : a ∈ walking) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Steps a pc := fetch_same (has.steps a ha) pc

/-! ## Keys -/

/-- The own keys in the order of OrdinaryOwnPropertyKeys: array indices by size, then the other Strings, then Symbols. -/
def ownKeys (ks : List (Key M.toSorts)) : List (Value M) := Prim.reverseKeys (Prim.indexKeys ks []) [] ++ Prim.stringKeys ks ++ Prim.symbolKeys ks

/-- Every element of a list of values is a key. -/
def AllThere (vs : List (Value M)) : Prop := ∀ v ∈ vs, v ≠ .absent

theorem strings_there : ∀ ks : List (Key M.toSorts), AllThere (Prim.stringKeys ks)
  | [] => fun _ h => by cases h
  | .sym _ :: ks => strings_there ks
  | .str s :: ks => by
    unfold Prim.stringKeys
    split
    · exact strings_there ks
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact nofun
      · exact strings_there ks v hv

theorem symbols_there : ∀ ks : List (Key M.toSorts), AllThere (Prim.symbolKeys ks)
  | [] => fun _ h => by cases h
  | .str _ :: ks => symbols_there ks
  | .sym r :: ks => by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact nofun
    · exact symbols_there ks v hv

theorem reverse_there : ∀ (ks : List (Nat × Value M)) {acc : List (Value M)}, (∀ p ∈ ks, p.2 ≠ .absent) → AllThere acc → AllThere (Prim.reverseKeys ks acc)
  | [], _, _, h => h
  | (_, k) :: ks, _, hk, h => reverse_there ks (fun p hp => hk p (.tail _ hp)) fun v hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hk _ (.head _)
    · exact h v hv

theorem insert_there {n : Nat} {k : Value M} (hk : k ≠ .absent) : ∀ {ks : List (Nat × Value M)}, (∀ p ∈ ks, p.2 ≠ .absent) → ∀ p ∈ Prim.insertIndex n k ks, p.2 ≠ .absent
  | [], _, p, hp => by cases List.mem_singleton.1 hp; exact hk
  | (m, j) :: ks, h, p, hp => by
    unfold Prim.insertIndex at hp
    split at hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hk
      · exact h p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact h _ (.head _)
      · exact insert_there hk (fun q hq => h q (.tail _ hq)) p hp

theorem indices_there : ∀ (ks : List (Key M.toSorts)) {acc : List (Nat × Value M)}, (∀ p ∈ acc, p.2 ≠ .absent) → ∀ p ∈ Prim.indexKeys ks acc, p.2 ≠ .absent
  | [], _, h => h
  | .sym _ :: ks, _, h => indices_there ks h
  | .str s :: ks, _, h => by
    unfold Prim.indexKeys
    split
    · exact indices_there ks (insert_there (by nofun) h)
    · exact indices_there ks h

theorem ownKeys_there (ks : List (Key M.toSorts)) : AllThere (ownKeys ks) := fun v hv => by
  rcases List.mem_append.1 hv with hv | hv
  · rcases List.mem_append.1 hv with hv | hv
    · exact reverse_there _ (indices_there ks fun _ h => by cases h) (fun _ h => by cases h) v hv
    · exact strings_there ks v hv
  · exact symbols_there ks v hv

/-- A loop that puts each element of what is left behind the List in a local: `next x r`, `append [x, l]`, `loop`. -/
theorem copies {a : AlgId} {x r l : Nat} {pc : Nat} {p₁ p₂ p₃ : Notation.StepPath} {Q : Value M → M.Store → Prop} (h₁ : fetch P a pc = some ⟨p₁, .next x r 2⟩) (h₂ : fetch P a (pc + 1) = some ⟨p₂, .act .append [.var x, .var l]⟩)
    (h₃ : fetch P a (pc + 2) = some ⟨p₃, .loop 2⟩) (xr : x ≠ r) (xl : x ≠ l) (rl : r ≠ l) {list : Ref} : ∀ (vs : List (Value M)) {L : Locals M} {σ₁ : M.Store} {done : List (Value M)}, AllThere vs → Mine σ σ₁ list done → Adds σ σ₁ →
    r < L.size → x < L.size → local? L r = .rest vs → local? L l = .list list →
    (∀ L' σ₂, L'.size = L.size → (∀ y, y ≠ x → y ≠ r → local? L' y = local? L y) → Mine σ σ₂ list (done ++ vs) → Adds σ σ₂ → Ends P H cx ag K σ₂ a (pc + 3) L' Q) → Ends P H cx ag K σ₁ a pc L Q
  | [], L, σ₁, done, _, mine, adds, _, _, hr, _, next =>
    .past h₁ (by rw [hr]; rfl) (next L σ₁ rfl (fun _ _ _ => rfl) (by rw [List.append_nil]; exact mine) adds)
  | v :: vs, L, σ₁, done, there, mine, adds, sr, sx, hr, hl, next => by
    have at_x : local? (setLocal (setLocal L r (.rest vs)) x v) x = v := local?_same _ (by rw [size_setLocal]; exact sx)
    have at_r : local? (setLocal (setLocal L r (.rest vs)) x v) r = .rest vs := by rw [local?_apart _ xr]; exact local?_same _ sr
    have at_l : local? (setLocal (setLocal L r (.rest vs)) x v) l = .list list := by rw [local?_apart _ xl, local?_apart _ rl]; exact hl
    refine .next h₁ (by rw [hr]; rfl) (.act h₂ (vs := [v, .list list]) (fun E _ => args_var at_x (args_var at_l rfl)) (fun E _ => rfl) (.loop h₃ ?_))
    show Ends P H cx ag K _ a (pc + 2 - 2) _ Q
    rw [Nat.add_sub_cancel]
    refine copies h₁ h₂ h₃ xr xl rl vs (fun w hw => there w (.tail _ hw)) (mine.push v) (.element adds mine.new mine.there v) (by rw [size_setLocal, size_setLocal]; exact sr) (by rw [size_setLocal, size_setLocal]; exact sx) at_r at_l
      fun L' σ₂ hs same mine' adds' => next L' σ₂ (hs.trans (by rw [size_setLocal, size_setLocal])) (fun y hy hy' => (same y hy hy').trans (by rw [local?_apart _ (Ne.symm hy), local?_apart _ (Ne.symm hy')])) ?_ adds'
    rw [List.append_assoc] at mine'; exact mine'

section
variable (has : HasWalking P)
include has

/-- spec 025 FR5 (§10.1.11.1): **OrdinaryOwnPropertyKeys gives the keys in the order of `ownKeys`**, for any properties, in a new List. -/
theorem ordinary_keys (o : Ref) (there : There σ o) :
    EndsIn P H cx ag σ n%"OrdinaryOwnPropertyKeys" [.obj o] fun v σ' => Adds σ σ' ∧ ∃ r, v = .list r ∧ Mine σ σ' r (ownKeys (M.propKeys σ o)) := by
  have at_ := has.fetch (a := n%"OrdinaryOwnPropertyKeys") (by decide)
  obtain ⟨l, σ₁, made, adds, mine⟩ := newList_mine σ ([] : List (Value M))
  have keys {τ : M.Store} (h : Adds σ τ) : M.propKeys τ o = M.propKeys σ o := congrArg Contents.propKeys (h.keeps o there)
  have idx : AllThere (Prim.reverseKeys (Prim.indexKeys (M.propKeys σ o) []) []) := reverse_there _ (indices_there _ fun _ h => by cases h) fun _ h => by cases h
  refine ⟨_, has.steps n%"OrdinaryOwnPropertyKeys" (by decide), rfl, rfl, .eval (at_ 0) (v := .list l) (σ' := σ₁) (fun E _ => made) ?_⟩
  obtain ⟨r₁, σ₂, made₂, adds₂, mine₂⟩ := newList_mine σ₁ (Prim.reverseKeys (Prim.indexKeys (M.propKeys σ₁ o) []) [])
  refine .eval (at_ 1) (v := .rest (M.elems σ₂ r₁)) (σ' := σ₂) (fun E _ => by show elementsOf (Prim.newList _ σ₁) = _; rw [made₂]; rfl) ?_
  rw [mine₂.elems, keys adds]
  have all₂ := adds.trans adds₂
  refine copies (at_ 2) (at_ 3) (at_ 4) (by decide) (by decide) (by decide) _ idx (mine.keeps adds₂.keeps) all₂ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl fun L₃ σ₃ s₃ same₃ mine₃ all₃ => ?_
  have s₃ : L₃.size = 4 := s₃
  have a₀ : local? L₃ 0 = .obj o := (same₃ 0 (by decide) (by decide)).trans rfl
  have a₁ : local? L₃ 1 = .list l := (same₃ 1 (by decide) (by decide)).trans rfl
  obtain ⟨r₂, σ₄, made₄, adds₄, mine₄⟩ := newList_mine σ₃ (Prim.stringKeys (M.propKeys σ₃ o))
  refine .eval (at_ 5) (v := .rest (M.elems σ₄ r₂)) (σ' := σ₄) (fun E _ => by show elementsOf (runPrim .ownStringKeys E (prependTo (local? L₃ 0) (.ok [] σ₃))) = _; rw [a₀]; show elementsOf (Prim.newList _ σ₃) = _; rw [made₄]; rfl) ?_
  rw [mine₄.elems, keys all₃]
  have all₄ := all₃.trans adds₄
  have a₁' : local? (setLocal L₃ 3 (.rest (Prim.stringKeys (M.propKeys σ o)))) 1 = .list l := (local?_apart _ (by decide)).trans a₁
  have a₀' : local? (setLocal L₃ 3 (.rest (Prim.stringKeys (M.propKeys σ o)))) 0 = .obj o := (local?_apart _ (by decide)).trans a₀
  refine copies (at_ 6) (at_ 7) (at_ 8) (by decide) (by decide) (by decide) _ (strings_there _) (mine₃.keeps adds₄.keeps) all₄ (by rw [size_setLocal, s₃]; decide) (by rw [size_setLocal, s₃]; decide) (local?_same _ (by rw [s₃]; decide)) a₁'
    fun L₅ σ₅ s₅ same₅ mine₅ all₅ => ?_
  have s₅ : L₅.size = 4 := s₅.trans (by rw [size_setLocal]; exact s₃)
  have b₀ : local? L₅ 0 = .obj o := (same₅ 0 (by decide) (by decide)).trans a₀'
  have b₁ : local? L₅ 1 = .list l := (same₅ 1 (by decide) (by decide)).trans a₁'
  obtain ⟨r₃, σ₆, made₆, adds₆, mine₆⟩ := newList_mine σ₅ (Prim.symbolKeys (M.propKeys σ₅ o))
  refine .eval (at_ 9) (v := .rest (M.elems σ₆ r₃)) (σ' := σ₆) (fun E _ => by show elementsOf (runPrim .ownSymbolKeys E (prependTo (local? L₅ 0) (.ok [] σ₅))) = _; rw [b₀]; show elementsOf (Prim.newList _ σ₅) = _; rw [made₆]; rfl) ?_
  rw [mine₆.elems, keys all₅]
  have b₁' : local? (setLocal L₅ 3 (.rest (Prim.symbolKeys (M.propKeys σ o)))) 1 = .list l := (local?_apart _ (by decide)).trans b₁
  refine copies (at_ 10) (at_ 11) (at_ 12) (by decide) (by decide) (by decide) _ (symbols_there _) (mine₅.keeps adds₆.keeps) (all₅.trans adds₆) (by rw [size_setLocal, s₅]; decide)
    (by rw [size_setLocal, s₅]; decide) (local?_same _ (by rw [s₅]; decide)) b₁'
    fun L₇ σ₇ s₇ same₇ mine₇ all₇ => ?_
  have c₁ : local? L₇ 1 = .list l := (same₇ 1 (by decide) (by decide)).trans b₁'
  exact .ret (at_ 13) (fun E _ => eval_var c₁ nofun) ⟨all₇, l, rfl, mine₇⟩

/-- [[OwnPropertyKeys]] of an ordinary object (§10.1.11). -/
theorem keys_of (o : Ref) (there : There σ o) :
    EndsIn P H cx ag σ n%"ordinary object.[[OwnPropertyKeys]]" [.obj o] fun v σ' => Adds σ σ' ∧ ∃ r, v = .normal (.list r) ∧ Mine σ σ' r (ownKeys (M.propKeys σ o)) := by
  have at_ := has.fetch (a := n%"ordinary object.[[OwnPropertyKeys]]") (by decide)
  refine ⟨_, has.steps n%"ordinary object.[[OwnPropertyKeys]]" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.obj o]) (fun E _ => rfl) (ordinary_keys has o there) fun v σ₁ ⟨adds, r, e, mine⟩ => ?_⟩
  subst e
  exact .ret (at_ 1) (fun E _ => rfl) ⟨adds, r, rfl, mine⟩

end

end Facts.Walking
