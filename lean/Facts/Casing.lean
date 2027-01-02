import EcmaEngine.PointsCorrect
import Facts.CodePoints
import Facts.Rounding

/-!
# A String in upper case and in lower case

`toUpperCase` (§22.1.3.30) and `toLowerCase` (§22.1.3.28) make code points of a String, map them as the Unicode Standard says, and make a String of what comes out. Here is that String, for
all Strings, also for surrogates that have no other half, in every model, with every host, and for every program that has these steps of ES2026 (spec 025 FR5).

CodePointsToString goes on only with code points. That the mapping of a code point has nothing else isn't among the laws of a model, so it is a condition here (`KeepsPoints`).
`upper_keeps` and `lower_keeps` say that the data of lean-web's engines has it.
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect
open EcmaEngine.ShortcutCorrect.Dates (eval_var evalArgs_one)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref}

/-! ## The mappings give code points -/

/-- A code point is mapped to code points. -/
def KeepsPoints (map : Nat → List Nat) : Prop := ∀ c ≤ 0x10FFFF, ∀ d ∈ map c, d ≤ 0x10FFFF

theorem table_keeps {t : Unicode.Table} (ht : t.all (fun _ vs => vs.all (Nat.ble · 0x10FFFF)) = true) : KeepsPoints fun c => Unicode.valuesOr t [c] c := by
  intro c hc d hd
  simp only [Unicode.valuesOr] at hd
  split at hd
  · next h => exact Nat.ble_eq.mp (List.all_eq_true.1 (Unicode.Table.of_find ht h) d hd)
  · rw [List.mem_singleton.1 hd]; exact hc

/-- The uppercase mappings of lean-web's engines are code points. -/
theorem upper_keeps (p : Profile) : KeepsPoints (model p).unicode.upper := fun c hc d hd =>
  table_keeps (t := Gen.Unicode.upper) (by decide +kernel) c hc d (show d ∈ Unicode.valuesOr _ [c] c from (Unicode.ascii_eq c).1 ▸ (show d ∈ Unicode.upperOf c from hd))

/-- The lowercase mappings of lean-web's engines are code points. -/
theorem lower_keeps (p : Profile) : KeepsPoints (model p).unicode.lower := fun c hc d hd =>
  table_keeps (t := Gen.Unicode.lower) (by decide +kernel) c hc d (show d ∈ Unicode.valuesOr _ [c] c from (Unicode.ascii_eq c).2.1 ▸ (show d ∈ Unicode.lowerOf c from hd))

/-- What code units encode are code points. -/
theorem codePointsOf_le : ∀ us : List Nat, (∀ u ∈ us, u < 65536) → ∀ c ∈ Prim.codePointsOf us, c ≤ 0x10FFFF
  | [], _, c, hc => by cases hc
  | [u], h, c, hc => by
    obtain rfl : c = u := List.mem_singleton.1 hc
    have := h c (.head _); omega
  | u :: v :: vs, h, c, hc => by
    have hu := h u (.head _)
    have hv := h v (.tail _ (.head _))
    simp only [Prim.codePointsOf] at hc
    split at hc
    · next pair =>
      rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at pair
      have h₁ : u / 1024 = 54 := pair.1
      have h₂ : v / 1024 = 55 := pair.2
      rcases List.mem_cons.1 hc with rfl | hc
      · omega
      · exact codePointsOf_le vs (fun x hx => h x (.tail _ (.tail _ hx))) c hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · omega
      · exact codePointsOf_le (v :: vs) (fun x hx => h x (.tail _ hx)) c hc

theorem toUppercase_le {U : Ecma.Unicode} (keeps : KeepsPoints U.upper) {cps : List Nat} (h : ∀ c ∈ cps, c ≤ 0x10FFFF) : ∀ d ∈ U.toUppercase cps, d ≤ 0x10FFFF := fun d hd => by
  obtain ⟨c, hc, hm⟩ := List.mem_flatMap.1 hd
  exact keeps c (h c hc) d hm

theorem lowercaseAfter_le {U : Ecma.Unicode} (keeps : KeepsPoints U.lower) : ∀ (cps before : List Nat), (∀ c ∈ cps, c ≤ 0x10FFFF) → ∀ d ∈ U.lowercaseAfter before cps, d ≤ 0x10FFFF
  | [], _, _, d, hd => by cases hd
  | c :: cps, before, h, d, hd => by
    have later := lowercaseAfter_le keeps cps (c :: before) fun x hx => h x (.tail _ hx)
    unfold Ecma.Unicode.lowercaseAfter at hd
    split at hd
    · rcases List.mem_cons.1 hd with rfl | hd
      · decide
      · exact later d hd
    · exact (List.mem_append.1 hd).elim (keeps c (h c (.head _)) d) (later d)

/-! ## The steps -/

/-- What a String becomes when its code points are mapped (§22.1.3.28, §22.1.3.30). -/
def mapped (f : List Nat → List Nat) (s : M.Str) : List Nat := Prim.encode (f (Prim.codePointsOf (M.strUnits s)))

/-- RequireObjectCoercible (§7.2.1) of a String -/
theorem coercible_string (own : P.def? n%"RequireObjectCoercible" = (Es2026.def? n%"RequireObjectCoercible").map Def.plain) (s : M.Str) :
    EndsIn P H cx ag σ n%"RequireObjectCoercible" [.str s] fun v σ' => v = .normal (.enum n%"unused") ∧ σ' = σ :=
  ⟨_, own, rfl, rfl, .no (fetch_same own 0) (fun _ _ => rfl) (.ret (fetch_same own 2) (fun _ _ => rfl) ⟨rfl, rfl⟩)⟩

/-- ToString (§7.1.17) of a String -/
theorem string_of_string (own : P.def? n%"ToString" = (Es2026.def? n%"ToString").map Def.plain) (s : M.Str) :
    EndsIn P H cx ag σ n%"ToString" [.str s] fun v σ' => v = .normal (.str s) ∧ σ' = σ :=
  ⟨_, own, rfl, rfl, .yes (fetch_same own 0) (fun _ _ => rfl) (.ret (fetch_same own 1) (fun _ _ => rfl) ⟨rfl, rfl⟩)⟩

/-- The algorithms that `toUpperCase` and `toLowerCase` call, but for those of `HasSteps`. -/
def casing : List AlgId := [n%"RequireObjectCoercible", n%"CodePointsToString", n%"UTF16EncodeCodePoint"]

/-- The lines of both functions: they are the same but for the mapping. -/
def casingLines (op : Notation.Prim) : List Line :=
  [⟨1, .eval 2 (.var 0)⟩, ⟨2, .call 7 (.alg n%"RequireObjectCoercible") [.var 2]⟩, ⟨2, .returnIfAbrupt 7 (.var 7)⟩, ⟨3, .call 7 (.alg n%"ToString") [.var 2]⟩,
    ⟨3, .returnIfAbrupt 3 (.var 7)⟩, ⟨4, .call 4 (.alg n%"StringToCodePoints") [.var 3]⟩, ⟨5, .eval 5 (.prim op [.var 4])⟩, ⟨6, .call 6 (.alg n%"CodePointsToString") [.var 5]⟩,
    ⟨7, .ret (.asCompletion (.var 6))⟩]

/-- What these lines return, for any mapping whose result is code points. -/
theorem cased (has : HasSteps P) (own : ∀ a ∈ casing, P.def? a = (Es2026.def? a).map Def.plain) {a : AlgId} {op : Notation.Prim} {f : List Nat → List Nat}
    (lines : ∀ pc < 9, fetch P a pc = (casingLines op)[pc]?) (maps : ∀ (E : Env M) (r : Ref) (σ : M.Store), runPrim op E (.ok [.list r] σ) = Prim.mapCodePoints f [.list r] σ)
    (new : Value M) (s : M.Str) (points : ∀ d ∈ f (Prim.codePointsOf (M.strUnits s)), d ≤ 0x10FFFF) (room : (mapped f s).length ≤ M.limits.stringLength) :
    Ends P H cx ag anywhere σ a 0 (initialLocals [.str s, new] 8) fun v σ' => v = .normal (.str (M.strOfUnits (mapped f s))) ∧ Keeps σ σ' := by
  refine .eval (lines 0 (by decide)) (v := .str s) (σ' := σ) (fun E _ => rfl) ?_
  refine .gives (lines 1 (by decide)) (vs := [.str s]) (fun E _ => rfl) (coercible_string (own _ (by decide)) s) fun v σ₁ ⟨e, k⟩ => ?_
  subst e; subst k
  refine .unwrap (lines 2 (by decide)) rfl ?_
  refine .gives (lines 3 (by decide)) (vs := [.str s]) (fun E _ => rfl) (string_of_string (has.numbers.keys.steps _ (by decide)) s) fun v σ₂ ⟨e, k⟩ => ?_
  subst e; subst k
  refine .unwrap (lines 4 (by decide)) rfl ?_
  refine .gives (lines 5 (by decide)) (vs := [.str s]) (fun E _ => rfl) (Points.points_of has.numbers.keys.points s) fun v σ₃ ⟨k₃, r, e, _, l⟩ => ?_
  subst e
  obtain ⟨r', σ₄, made, l'⟩ := newList_makes σ₃ ((f (Prim.codePointsOf (M.strUnits s))).map Prim.nat : List (Value M))
  refine .eval (lines 6 (by decide)) (v := .list r') (σ' := σ₄) (fun E _ => ?_) ?_
  · show runPrim op E (.ok [.list r] σ₃) = _
    rw [maps]
    show (match Prim.unitsOfVals (M.elems σ₃ r) with | some cps => Prim.newList (Prim.nats (f cps)) σ₃ | none => _) = _
    rw [show M.elems σ₃ r = (Prim.codePointsOf (M.strUnits s)).map Prim.nat from congrArg Contents.elems l, unitsOfVals_nat]
    exact made
  have encoding : CodePoints.HasEncoding P := fun b hb => own b (.tail _ hb)
  refine .gives (lines 7 (by decide)) (vs := [.list r']) (fun E _ => rfl) (CodePoints.codes_string encoding (IsList.of l').2 points room) fun v σ₅ ⟨adds, t, e, ht⟩ => ?_
  subst e
  refine .ret (lines 8 (by decide)) (v := .normal (.str t)) (σ' := σ₅) (fun E _ => rfl) ⟨?_, (k₃.trans (.list l')).trans adds.keeps⟩
  rw [M.laws.strUnits_inj t (M.strOfUnits (mapped f s)) (ht.trans (M.laws.strUnits_of _ (encode_lt _ points)).symm)]

/-- String.prototype.toUpperCase (§22.1.3.30) of a String -/
theorem upper_steps (has : HasSteps P) (own : ∀ a ∈ n%"%String.prototype.toUpperCase%" :: casing, P.def? a = (Es2026.def? a).map Def.plain) (keeps : KeepsPoints M.unicode.upper)
    (new : Value M) (s : M.Str) (room : (mapped M.unicode.toUppercase s).length ≤ M.limits.stringLength) :
    EndsIn P H cx ag σ n%"%String.prototype.toUpperCase%" [.str s, new] fun v σ' => v = .normal (.str (M.strOfUnits (mapped M.unicode.toUppercase s))) ∧ Keeps σ σ' := by
  have own₀ := own _ (.head _)
  refine ⟨_, own₀, rfl, rfl, cased has (fun a ha => own a (.tail _ ha)) (op := .toUppercase) (fun pc hpc => (fetch_same own₀ pc).trans ?_) (fun _ _ _ => rfl) new s
    (toUppercase_le keeps (codePointsOf_le _ (M.laws.strUnits_lt s))) room⟩
  match pc, hpc with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

/-- String.prototype.toLowerCase (§22.1.3.28) of a String -/
theorem lower_steps (has : HasSteps P) (own : ∀ a ∈ n%"%String.prototype.toLowerCase%" :: casing, P.def? a = (Es2026.def? a).map Def.plain) (keeps : KeepsPoints M.unicode.lower)
    (new : Value M) (s : M.Str) (room : (mapped M.unicode.toLowercase s).length ≤ M.limits.stringLength) :
    EndsIn P H cx ag σ n%"%String.prototype.toLowerCase%" [.str s, new] fun v σ' => v = .normal (.str (M.strOfUnits (mapped M.unicode.toLowercase s))) ∧ Keeps σ σ' := by
  have own₀ := own _ (.head _)
  refine ⟨_, own₀, rfl, rfl, cased has (fun a ha => own a (.tail _ ha)) (op := .toLowercase) (fun pc hpc => (fetch_same own₀ pc).trans ?_) (fun _ _ _ => rfl) new s
    (lowercaseAfter_le keeps _ [] (codePointsOf_le _ (M.laws.strUnits_lt s))) room⟩
  match pc, hpc with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

end Facts
