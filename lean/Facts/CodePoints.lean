import EcmaEngine.Ends
import EcmaEngine.NameCorrect
import Facts.Grows

/-!
# Code points and Strings

What CodePointsToString (§11.1.2) makes of a List of code points, for every List: the String with their UTF-16 encoding. lean-web has that with "everything that was there is as it was". Here it's said
that nothing but new Lists and Records came into the store (`Adds`), which a run with unknowns needs (spec 025 FR5).
-/

namespace Facts.CodePoints

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect

/-- The algorithms that are used. -/
def encoding : List AlgId := [n%"CodePointsToString", n%"UTF16EncodeCodePoint"]

/-- A program has these steps as the standard has them. -/
def HasEncoding (P : Machine.Program) : Prop := ∀ a ∈ encoding, P.def? a = (Es2026.def? a).map Def.plain

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref}

theorem HasEncoding.fetch (has : HasEncoding P) {a : AlgId} (ha : a ∈ encoding) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has a ha) pc

/-- UTF16EncodeCodePoint (§11.1.1) changes nothing. -/
theorem encodes_one (has : HasEncoding P) {cp : Nat} (h : cp ≤ 0x10FFFF) (hl : (Prim.encode [cp]).length ≤ M.limits.stringLength) :
    EndsIn P H cx ag σ n%"UTF16EncodeCodePoint" [Prim.nat cp] fun v σ' => σ' = σ ∧ ∃ s, v = .str s ∧ M.strUnits s = Prim.encode [cp] := by
  have at_ := has.fetch (a := n%"UTF16EncodeCodePoint") (by decide)
  refine ⟨_, has n%"UTF16EncodeCodePoint" (by decide), rfl, rfl, ?_⟩
  have low : Math.le (.int 0) (.int (.ofNat cp)) = true := rfl
  have high : Math.le (.int (.ofNat cp)) (.int 1114111) = true := by
    show (!(Math.lt (.int 1114111) (.int (.ofNat cp)))) = true
    have : Math.lt (.int 1114111) (.int (.ofNat cp)) = false := by
      show Math.intLt 1114111 (.ofNat cp) = false
      rw [← Bool.not_eq_true, Math.intLt_iff]; show ¬((1114111 : Int) < (cp : Int)); omega
    rw [this]; rfl
  refine .assert (at_ 0) (fun E _ => ?_) ?_
  · show ifTrue _ (Res.ok (Math.le (.int 0) (.int (.ofNat cp))) σ) = _
    rw [low]
    show ifTrue _ (Res.ok (Math.le (.int (.ofNat cp)) (.int 1114111)) σ) = _
    rw [high]; rfl
  have is_small : Math.le (.int (.ofNat cp)) (.int 65535) = Nat.ble cp 65535 := by
    show (!(Math.intLt 65535 (.ofNat cp))) = _
    rw [Bool.eq_iff_iff, Nat.ble_eq, Bool.not_eq_true', ← Bool.not_eq_true, Math.intLt_iff]
    show ¬((65535 : Int) < (cp : Int)) ↔ _; omega
  by_cases hs : cp ≤ 65535
  · have one : Prim.encode [cp] = [cp] := by unfold Prim.encode Prim.encode; rw [ble_of hs]
    have one_long : Prim.tooLong M 1 = none := by rw [one] at hl; unfold Prim.tooLong; rw [ble_of (show 1 ≤ _ from hl)]
    refine .yes (at_ 1) (fun E _ => ?_) (.ret (at_ 2) (v := .str (M.strOfUnits [cp])) (σ' := σ) (fun E _ => ?_) ⟨rfl, _, rfl, ?_⟩)
    · show Res.ok (Math.le (.int (.ofNat cp)) (.int 65535)) σ = _
      rw [is_small, ble_of hs]
    · show Prim.toString E [Prim.nat cp] σ = _
      show (match Prim.tooLong M 1, some (M.strOfUnits [cp]) with | none, some s => Prim.pure (.str s) σ | some why, _ => _ | none, none => _) = _
      rw [one_long]; rfl
    · rw [M.laws.strUnits_of _ (by simp; omega), one]
  · have big : Nat.ble cp 65535 = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact hs
    have less : Math.sub (.int (.ofNat cp)) (.int 65536) = some (.int (.ofNat (cp - 65536))) := by
      show some (Math.int ((cp : Int) + -65536)) = _
      congr 2
      show (cp : Int) + -65536 = ((cp - 65536 : Nat) : Int); omega
    refine .no (at_ 1) (fun E _ => ?_) ?_
    · show Res.ok (Math.le (.int (.ofNat cp)) (.int 65535)) σ = _
      rw [is_small, big]
    refine .eval (at_ 3) (v := Prim.nat ((cp - 65536) / 1024 + 55296)) (σ' := σ) (fun E _ => ?_) ?_
    · show runPrim .toCodeUnit E (andThen (.ok []) (runPrim .add E (andThen (fun σ => .ok [.math (.int 55296)] σ) (runPrim .floor E (andThen (.ok [])
        (runPrim .div E (andThen (fun σ => .ok [.math (.int 1024)] σ) (Prim.defined (Math.sub (.int (.ofNat cp)) (.int 65536)) σ)))))))) = _
      rw [less]
      show runPrim .toCodeUnit E (andThen (.ok []) (runPrim .add E (andThen (fun σ => .ok [.math (.int 55296)] σ) (runPrim .floor E (andThen (.ok [])
        (Prim.run .div E [Prim.nat (cp - 65536), .math (.int 1024)] σ)))))) = _
      rw [run_div]
      show runPrim .toCodeUnit E (andThen (.ok []) (runPrim .add E (andThen (fun σ => .ok [.math (.int 55296)] σ)
        (Prim.run .floor E [.math (.ofRat (((cp - 65536 : Nat) : Int) / (1024 : Int) : Rat))] σ)))) = _
      rw [run_floor]; rfl
    refine .eval (at_ 4) (v := Prim.nat ((cp - 65536) % 1024 + 56320)) (σ' := σ) (fun E _ => ?_) ?_
    · show runPrim .toCodeUnit E (andThen (.ok []) (runPrim .add E (andThen (fun σ => .ok [.math (.int 56320)] σ) (runPrim .modulo E
        (andThen (fun σ => .ok [.math (.int 1024)] σ) (Prim.defined (Math.sub (.int (.ofNat cp)) (.int 65536)) σ)))))) = _
      rw [less]
      show runPrim .toCodeUnit E (andThen (.ok []) (runPrim .add E (andThen (fun σ => .ok [.math (.int 56320)] σ)
        (Prim.run .modulo E [Prim.nat (cp - 65536), .math (.int 1024)] σ)))) = _
      rw [run_modulo]; rfl
    have two : Prim.encode [cp] = [(cp - 65536) / 1024 + 55296, (cp - 65536) % 1024 + 56320] := by unfold Prim.encode Prim.encode; rw [big]; rfl
    have two_long : Prim.tooLong M 2 = none := by rw [two] at hl; unfold Prim.tooLong; rw [ble_of (show 2 ≤ _ from hl)]
    refine .ret (at_ 5) (v := .str (M.strConcat (M.strOfUnits [(cp - 65536) / 1024 + 55296]) (M.strOfUnits [(cp - 65536) % 1024 + 56320]))) (σ' := σ) (fun E _ => ?_) ⟨rfl, _, rfl, ?_⟩
    · show (match Prim.tooLong M 2 with | none => _ | some why => _) = _
      rw [two_long]; rfl
    · rw [M.laws.strUnits_concat, M.laws.strUnits_of _ (by simp; omega), M.laws.strUnits_of _ (by simp; omega), two]; rfl

/-- The loop with the code points that are left, when `done` is the String of those before. -/
theorem points_loop (has : HasEncoding P) : ∀ (cps : List Nat) (done : M.Str) (L : Locals M) (σ : M.Store), (∀ cp ∈ cps, cp ≤ 0x10FFFF) →
    (M.strUnits done).length + (Prim.encode cps).length ≤ M.limits.stringLength → L.size = 5 → local? L 1 = .str done → local? L 3 = .rest (cps.map Prim.nat) →
    Ends P H cx ag anywhere σ n%"CodePointsToString" 2 L fun v σ' => σ' = σ ∧ ∃ s, v = .str s ∧ M.strUnits s = M.strUnits done ++ Prim.encode cps
  | [], done, L, σ, _, _, _, h1, h3 => by
    have at_ := has.fetch (a := n%"CodePointsToString") (by decide)
    refine .past (at_ 2) (by rw [h3]; rfl) (.ret (at_ 6) (σ' := σ) (fun E _ => ?_) ⟨rfl, done, rfl, by simp [Prim.encode]⟩)
    show readLocal (local? L 1) σ = _; rw [h1]; rfl
  | cp :: cps, done, L, σ, hb, hlen, hs, h1, h3 => by
    have at_ := has.fetch (a := n%"CodePointsToString") (by decide)
    refine .next (at_ 2) (v := Prim.nat cp) (w := .rest (cps.map Prim.nat)) (by rw [h3]; rfl) ?_
    have hs₁ : (setLocal (setLocal L 3 (.rest (cps.map Prim.nat))) 2 (Prim.nat cp) : Locals M).size = 5 := by rw [size_setLocal, size_setLocal, hs]
    refine .gives (at_ 3) (vs := [Prim.nat cp]) (fun E _ => ?_) (encodes_one has (hb cp (.head _)) (by rw [encode_cons, List.length_append] at hlen; omega)) fun v σ₁ ⟨e', s, e, he⟩ => ?_
    · show prependTo (local? (setLocal (setLocal L 3 _) 2 (Prim.nat cp)) 2) (.ok [] σ) = _
      rw [local?_same _ (by rw [size_setLocal, hs]; decide)]; rfl
    subst e; subst e'
    have hunits : (M.strUnits (M.strConcat done s)).length + (Prim.encode cps).length ≤ M.limits.stringLength := by
      rw [M.laws.strUnits_concat, List.length_append, he]
      have := hlen
      rw [encode_cons, List.length_append] at this; omega
    refine .eval (at_ 4) (v := .str (M.strConcat done s)) (σ' := σ₁) (fun E _ => ?_) (.loop (at_ 5) ?_)
    · show Prim.stringConcat E [local? _ 1, local? _ 4] σ₁ = _
      rw [local?_apart _ (by decide), local?_apart _ (by decide), local?_apart _ (by decide), h1, local?_same _ (by rw [hs₁]; decide)]
      show (match Prim.tooLong M (Prim.partsLength σ₁ [.str done, .str s]) with | none => _ | some why => _) = _
      have : Prim.tooLong M (Prim.partsLength σ₁ [.str done, .str s]) = none := by
        unfold Prim.tooLong
        rw [ble_of]
        show M.strLength done + (M.strLength s + 0) ≤ _
        rw [M.laws.strLength_eq, M.laws.strLength_eq]
        rw [M.laws.strUnits_concat, List.length_append] at hunits; omega
      rw [this]; rfl
    refine (points_loop has cps (M.strConcat done s) _ σ₁ (fun c hc => hb c (.tail _ hc)) hunits ?_ ?_ ?_).imp fun v σ' ⟨k, s', e, h⟩ => ⟨k, s', e, ?_⟩
    · rw [size_setLocal, size_setLocal, hs₁]
    · exact local?_same _ (by rw [size_setLocal, hs₁]; decide)
    · rw [local?_apart _ (by decide), local?_apart _ (by decide), local?_apart _ (by decide)]
      exact local?_same _ (by rw [hs]; decide)
    · rw [h, M.laws.strUnits_concat, he, List.append_assoc, ← encode_cons cp cps]

/-- CodePointsToString (§11.1.2) of a List of code points. -/
theorem codes_string (has : HasEncoding P) {cps : List Nat} {r : Ref} (hr : M.elems σ r = cps.map Prim.nat) (hb : ∀ cp ∈ cps, cp ≤ 0x10FFFF)
    (hlen : (Prim.encode cps).length ≤ M.limits.stringLength) :
    EndsIn P H cx ag σ n%"CodePointsToString" [.list r] fun v σ' => Adds σ σ' ∧ ∃ s, v = .str s ∧ M.strUnits s = Prim.encode cps := by
  have at_ := has.fetch (a := n%"CodePointsToString") (by decide)
  refine ⟨_, has n%"CodePointsToString" (by decide), rfl, rfl, ?_⟩
  have none_yet : M.strUnits (M.strLit u%"") = [] := by rw [M.laws.strUnits_lit]; rfl
  refine .eval (at_ 0) (v := .str (M.strLit u%"")) (σ' := σ) (fun E _ => rfl) ?_
  obtain ⟨r', σ₁, he, hl₁⟩ := newList_makes σ (cps.map (Prim.nat (M := M)))
  refine .eval (at_ 1) (v := .rest (cps.map Prim.nat)) (σ' := σ₁) (fun E _ => ?_) ?_
  · show elementsOf (Prim.codePoints E [.list r] σ) = _
    have : Prim.codePoints E [.list r] σ = .ok (.list r') σ₁ := by
      show (match Prim.unitsOfVals (M.elems σ r) with | some cps => Prim.newList (cps.map Prim.nat) σ | none => _) = _
      rw [hr, unitsOfVals_nat]; exact he
    rw [this]
    show Res.ok (Val.rest (M.elems σ₁ r')) σ₁ = _
    rw [(IsList.of hl₁).2]
  refine (points_loop has cps (M.strLit u%"") _ σ₁ hb (by rw [none_yet]; simpa using hlen) rfl rfl rfl).imp fun v σ' ⟨k, s, e, h⟩ => ⟨k ▸ .one he, s, e, ?_⟩
  rw [h, none_yet]; rfl

end Facts.CodePoints
