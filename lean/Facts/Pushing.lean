import Facts.ArrayWriting
import Facts.Called
import Facts.Looking
import Facts.Summary
import Facts.Text

/-!
# `push` on an Array of any length

`Array.prototype.push` (§23.1.3.23) puts each of its arguments behind the last element, one after the other, and writes the length. Here is what it does to an Array with any elements, for any
number of arguments: its own steps, and those of everything that it calls (spec 025 FR5, spec 031 FR10).

For each new element the standard looks through the prototypes for a property with its index as the name: a setter there, or a property that can't be written, would change what happens. So
nothing above the Array may have one (`isFreeAbove`).
-/

namespace Facts.Elements

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties Facts.Own Facts.Setting Facts.Looking
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_record eval_add evalAll_two evalAll_cons eval_var test_is test_not test_and test_bool test_compare evalArgs_one evalArgs_two eval_prim view_int math_int)
open EcmaEngine.ShortcutCorrect.Keys (HasKeys)
open Facts.EscapeRound (num most view_num num_next num_less num_is num_same)

/-- The algorithms between `push` and the Array. -/
def pushing : List AlgId := [n%"%Array.prototype.push%", n%"ToObject", n%"LengthOfArrayLike", n%"ToLength", n%"Get", n%"Set"]

/-- A program has them as ES2026 has them, and all that they call. -/
structure HasPush (P : Machine.Program) : Prop where
  own : ∀ a ∈ pushing, P.def? a = (Es2026.def? a).map Def.plain
  arrays : HasArrays P
  looking : HasLooking P
  steps : HasSteps P

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ₂ τ : M.Store} {K : List (Frame M.toSorts) → Prop} {o : Ref}

theorem HasPush.fetch (has : HasPush P) {a : AlgId} (ha : a ∈ pushing) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.own a ha) pc

/-! ## Get, Set and the length -/

section
variable (has : HasPush P)
include has

/-- Get (§7.3.2): what `found` says. -/
theorem get {k : Key M.toSorts} {v : LanguageValue M.toSorts} {fuel : Nat} (h : found σ k fuel (.obj o) = some v) :
    EndsIn P H cx ag σ n%"Get" [.obj o, k.val] fun x σ' => x = .normal v.val ∧ Adds σ σ' := by
  have at_ := has.fetch (a := n%"Get") (by decide)
  have method : hasOrdinary σ o n%"Get" = true := by
    cases fuel with
    | zero => cases h
    | succ n =>
      unfold found at h
      split at h
      · next hm => rw [Bool.and_eq_true] at hm; exact hm.1
      · cases h
  refine ⟨_, has.own n%"Get" (by decide), rfl, rfl, .internal (at_ 0) (vs := [k.val, .obj o]) (fun E _ => args_var rfl (args_var rfl (args_var rfl rfl))) rfl
    (ordinary_is has.looking.writing.objects method rfl) (gets has.looking fuel o h) fun x σ₁ ⟨e, adds⟩ => ?_⟩
  subst e
  exact .unwrap (at_ 1) rfl (.ret (at_ 2) (fun E _ => Entries.completion_value v (eval_var rfl (value_there v))) ⟨rfl, adds⟩)

/-- Set (§7.3.4) with *true*: the changes that the [[DefineOwnProperty]] of the object makes for this property. -/
theorem set {k : Key M.toSorts} {v : LanguageValue M.toSorts} {p : Property M.toSorts} {b : Bool} {ws : List (Write M)} {fuel : Nat} (plain : Properties.IsPlain σ o b) (defining : Defines P H σ o k b p ws)
    (h : Sets σ o k v b p) (free : isFreeAbove σ k fuel (.obj o) = true) :
    EndsIn P H cx ag σ n%"Set" [.obj o, k.val, v.val, .bool true] fun x σ' => x = .normal (.enum n%"unused") ∧ Wrote ws σ σ' := by
  have at_ := has.fetch (a := n%"Set") (by decide)
  have method : hasOrdinary σ o n%"Set" = true := by
    cases fuel with
    | zero => unfold isFreeAbove at free; cases free
    | succ n =>
      unfold isFreeAbove at free
      split at free
      · next hm => rw [Bool.and_eq_true] at hm; exact hm.1
      · cases free
  refine ⟨_, has.own n%"Set" (by decide), rfl, rfl, .internal (at_ 0) (vs := [k.val, v.val, .obj o]) (fun E _ => args_var rfl (args_var rfl (args_var rfl (args_var rfl rfl)))) rfl
    (ordinary_is has.looking.writing.objects method rfl) (sets has.looking.writing fuel o plain defining h free) fun x σ₁ ⟨e, wrote⟩ => ?_⟩
  subst e
  exact .unwrap (at_ 1) rfl (.no (at_ 2) (fun E _ => test_and (b := false) (b' := false) (test_bool (b := true) rfl) nofun fun _ => rfl) (.ret (at_ 4) (fun E _ => rfl) ⟨rfl, wrote⟩))

/-- ToLength (§7.1.20) of a number that an Array can have. -/
theorem to_length {n : Nat} (bits : 64 ≤ M.limits.bigIntBits) (few : n ≤ 4294967295) :
    EndsIn P H cx ag σ n%"ToLength" [.num (num M n)] fun x σ' => x = .normal (.num (num M n)) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"ToLength") (by decide)
  have hn := few_most few
  refine ⟨_, has.own n%"ToLength" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num (num M n)]) (fun E _ => rfl) (integer_of has.steps (view_num hn)) fun x σ₁ ⟨e, k⟩ => ?_⟩
  subst e; replace k := k.symm; subst k
  refine .unwrap (at_ 1) rfl (.branch (at_ 2) (b := decide (n ≤ 0)) (fun E _ => (test_compare .le (a := n) (b := 0) rfl rfl).trans (congrArg (Res.ok · σ) (by rw [decide_eq_decide]; omega))) (fun h => ?_) fun h => ?_)
  · obtain rfl : n = 0 := Nat.le_zero.1 (of_decide_eq_true h)
    exact .ret (at_ 3) (fun E _ => rfl) ⟨rfl, rfl⟩
  · refine .ret (at_ 4) (v := .normal (.num (num M n))) (σ' := σ) (fun E _ => ?_) ⟨rfl, rfl⟩
    have top {E : Env M} {L : Locals M} : eval E L (.prim .sub [.prim .pow [.lit (.math 2 1), .lit (.math 53 1)], .lit (.math 1 1)]) σ = .ok (Dates.int 9007199254740991) σ :=
      (Dates.eval_sub (a := 2 ^ 53) (b := 1) (Dates.eval_pow (a := 2) (n := 53) (by decide) bits rfl rfl) rfl).trans rfl
    have least {E : Env M} {L : Locals M} (hL : local? L 1 = Dates.int n) :
        eval E L (.prim .min [.var 1, .prim .sub [.prim .pow [.lit (.math 2 1), .lit (.math 53 1)], .lit (.math 1 1)]]) σ = .ok (Dates.int n) σ := by
      rw [eval_prim (vs := [Dates.int n, Dates.int 9007199254740991]) (evalArgs_two (eval_var hL nofun) top)]
      show Res.ok (Val.math (if Math.lt (.int 9007199254740991) (.int n) then _ else _)) σ = _
      have : Math.lt (.int 9007199254740991) (.int n) = false := by
        show Math.intLt 9007199254740991 (n : Int) = false
        rw [Math.intLt_eq]; exact decide_eq_false (by omega)
      rw [this]; rfl
    have number {E : Env M} {L : Locals M} (hL : local? L 1 = Dates.int n) : eval E L (.prim .toNumber [.prim .min [.var 1, .prim .sub [.prim .pow [.lit (.math 2 1), .lit (.math 53 1)], .lit (.math 1 1)]]]) σ =
        .ok (.num (num M n)) σ := by
      rw [eval_prim (vs := [Dates.int n]) (evalArgs_one (least hL) rfl)]; rfl
    exact congrArg toCompletion (number rfl)

/-- LengthOfArrayLike (§7.3.18) of an Array: its length. -/
theorem length_of {n : Nat} {b : Bool} (bits : 64 ≤ M.limits.bigIntBits) (h : IsArray σ o n b) (method : hasOrdinary σ o n%"Get" = true) :
    EndsIn P H cx ag σ n%"LengthOfArrayLike" [.obj o] fun x σ' => x = .normal (Dates.int n) ∧ Adds σ σ' := by
  have at_ := has.fetch (a := n%"LengthOfArrayLike") (by decide)
  have there : found σ (lengthKey (M := M)) 1 (.obj o) = some (.num (num M n)) := by
    unfold found
    rw [method, h.get]; simp only [Bool.and_self]; rw [h.length]; rfl
  refine ⟨_, has.own n%"LengthOfArrayLike" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.obj o, (lengthKey (M := M)).val]) (fun E _ => rfl) (get has there) fun x σ₁ ⟨e, adds⟩ => ?_⟩
  subst e
  refine .unwrap (at_ 1) rfl (.gives (at_ 2) (vs := [.num (num M n)]) (fun E _ => rfl) (to_length has bits h.few) fun x σ₂ ⟨e, k⟩ => ?_)
  subst e; subst k
  refine .unwrap (at_ 3) rfl (.ret (at_ 4) (fun E _ => ?_) ⟨rfl, adds⟩)
  show toCompletion (eval E _ (.prim .toMath [.var 2]) σ₂) = _
  rw [eval_prim (vs := [.num (num M n)]) (evalArgs_one rfl rfl)]
  show toCompletion (Prim.defined (M.numMath (M.numOf (.int n))) σ₂) = _
  rw [math_int (M := M) (n := (n : Int)) (by have := h.few; omega)]; rfl

end

/-! ## Before each round -/

/-- Whether an object or one above it keeps a property from being made depends on its fields, and on what it has under this name. -/
theorem free_same {k : Key M.toSorts} (fields : ∀ r, There σ r → ∀ f, M.field τ r f = M.field σ r f) (props : ∀ r, There σ r → M.prop τ r k = M.prop σ r k) :
    ∀ (fuel : Nat) (v : Value M), isFreeAbove σ k fuel v = true → isFreeAbove τ k fuel v = true
  | _, .null, _ => by unfold isFreeAbove; rfl
  | 0, .obj _, h => by unfold isFreeAbove at h; cases h
  | fuel + 1, .obj c, h => by
    have there := there_of_free h
    have same (m : Name) : hasOrdinary τ c m = hasOrdinary σ c m := hasOrdinary_same (fields c there m)
    unfold isFreeAbove at h ⊢
    rw [same, same, same, props c there, fields c there]
    split at h
    · next hm =>
      split at h
      · exact h
      · cases h
      · split at h
        · exact free_same fields props fuel _ h
        · cases h
    · cases h
  | fuel, .undefined, h | fuel, .bool _, h | fuel, .str _, h | fuel, .sym _, h | fuel, .num _, h | fuel, .big _, h | fuel, .math _, h | fuel, .enum _, h | fuel, .list _, h |
    fuel, .record _, h | fuel, .completion .., h | fuel, .closure .., h | fuel, .alg _, h | fuel, .node .., h | fuel, .text _, h | fuel, .real _, h | fuel, .charSet _, h |
    fuel, .rest _, h | fuel, .interval .., h | fuel, .prop .., h | fuel, .absent, h => by cases fuel <;> (unfold isFreeAbove at h; cases h)

/-- An Array with `n` elements that can be pushed to: it has nothing under a later index, and nothing above it keeps one from being made. -/
structure IsOpen (σ : M.Store) (o : Ref) (n fuel : Nat) : Prop where
  array : IsArray σ o n true
  reads : hasOrdinary σ o n%"Get" = true
  writes : hasOrdinary σ o n%"Set" = true
  new : ∀ (s : M.Str) (i : Nat), Prim.arrayIndex? s = some i → n ≤ i → M.prop σ o (.str s) = none
  free : ∀ (s : M.Str) (i : Nat), Prim.arrayIndex? s = some i → n ≤ i → isFreeAbove σ (.str s) fuel (.obj o) = true

theorem IsOpen.keeps {n fuel : Nat} (h : IsOpen σ o n fuel) (hk : Keeps σ τ) : IsOpen τ o n fuel where
  array := h.array.keeps hk
  reads := (hasOrdinary_same (kept_field hk h.array.there _)).trans h.reads
  writes := (hasOrdinary_same (kept_field hk h.array.there _)).trans h.writes
  new s i hs le := (kept_prop hk h.array.there _).trans (h.new s i hs le)
  free s i hs le := free_same (fun _ there f => kept_field hk there f) (fun _ there => kept_prop hk there _) fuel _ (h.free s i hs le)

/-- The name of the next element. -/
def nextName (M : Model) (n : Nat) : M.Str := M.strOfUnits (Prim.digitUnits 10 n)

/-- What an Array with `n` elements gets when one more is pushed: the element, and then the length. -/
def onePushed (o : Ref) (n : Nat) (v : LanguageValue M.toSorts) : List (Write M) :=
  [.prop o (.str (nextName M n)) (.data v true true true), .prop o (lengthKey (M := M)) (lengthIs M (n + 1))]

/-- After one more element the Array can be pushed to again. -/
theorem IsOpen.pushed {n fuel : Nat} {v : LanguageValue M.toSorts} (h : IsOpen σ o n fuel) (less : n < 4294967295) (wrote : Wrote (onePushed o n v) σ τ) : IsOpen τ o (n + 1) fuel := by
  have kind := h.array.kind
  have name : Prim.arrayIndex? (nextName M n) = some n := index_of_text (M := M) less
  let σ₁ := M.setProp σ o (.str (nextName M n)) (.data v true true true)
  let σ₂ := M.setProp σ₁ o (lengthKey (M := M)) (lengthIs M (n + 1))
  have kind₁ : M.kind σ₁ o ≠ none := by rw [kind_setProp kind]; exact kind
  have keeps : Keeps σ₂ τ := wrote.keeps (by intro w hw; simp only [onePushed, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> exact kind)
    (by intro w hw; simp only [onePushed, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> rfl)
  have field (r : Ref) (f : Name) : M.field σ₂ r f = M.field σ r f := (field_setProp kind₁ _ _ r f).trans (field_setProp kind _ _ r f)
  -- under another index nothing has changed
  have later (s : M.Str) (i : Nat) (hs : Prim.arrayIndex? s = some i) (le : n + 1 ≤ i) (r : Ref) : M.prop σ₂ r (.str s) = M.prop σ r (.str s) := by
    by_cases e : r = o
    · subst e
      rw [prop_setProp kind₁, length_apart hs, ite_eq_right (by decide), prop_setProp kind, Arguments.IsIndex.apart ⟨s, rfl, hs⟩ ⟨_, rfl, name⟩ (by omega), ite_eq_right (by decide)]
    · show (M.contents σ₂ r).prop _ = _
      rw [M.laws.setProp_eq σ₁ o _ _ kind₁ r, ite_eq_right e, M.laws.setProp_eq σ o _ _ kind r, ite_eq_right e]; rfl
  refine IsOpen.keeps (σ := σ₂) ?_ keeps
  exact {
    array := {
      toIsPlain := h.array.toIsPlain.same ((kind_setProp kind₁ _ _ o).trans (kind_setProp kind _ _ o)) (field o)
      array := (field o _).trans h.array.array
      length := by rw [prop_setProp kind₁, keyIs_self, ite_eq_left rfl]; rfl
      few := less }
    reads := (hasOrdinary_same (field o _)).trans h.reads
    writes := (hasOrdinary_same (field o _)).trans h.writes
    new := fun s i hs le => (later s i hs le o).trans (h.new s i hs (by omega))
    free := fun s i hs le => free_same (fun r _ f => field r f) (fun r _ => later s i hs le r) fuel _ (h.free s i hs (by omega)) }

/-! ### Nothing above it has an index as a name -/

/-- Whether an object and all above it have no property whose name is an index, and whether those can be looked through. It can be computed, and holds for the prototypes that a script begins with. -/
def isClear (σ : M.Store) : (fuel : Nat) → Value M → Bool
  | _, .null => true
  | fuel + 1, .obj o => hasOrdinary σ o n%"Set" && hasOrdinary σ o n%"GetOwnProperty" && hasOrdinary σ o n%"GetPrototypeOf" &&
      (M.propKeys σ o).all (fun | .str s => (Prim.arrayIndex? s).isNone | .sym _ => true) && isClear σ fuel (M.field σ o n%"Prototype")
  | _, _ => false

theorem free_of_clear {s : M.Str} {i : Nat} (hs : Prim.arrayIndex? s = some i) : ∀ (fuel : Nat) (v : Value M), isClear σ fuel v = true → isFreeAbove σ (.str s) fuel v = true
  | _, .null, _ => by unfold isFreeAbove; rfl
  | 0, .obj _, h => by unfold isClear at h; cases h
  | fuel + 1, .obj o, h => by
    unfold isClear at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨set, get⟩, up⟩, names⟩, above⟩ := h
    have none_ : M.prop σ o (.str s) = none := by
      rw [← Option.not_isSome_iff_eq_none, M.laws.prop_isSome, List.any_eq_true]
      rintro ⟨k, hk, same⟩
      have no := List.all_eq_true.1 names k hk
      cases k with
      | sym r => cases same
      | str t =>
        obtain rfl : s = t := (M.laws.strIs_iff s t).1 same |> M.laws.strUnits_inj s t
        have no : (Prim.arrayIndex? s).isNone = true := no
        rw [hs] at no; cases no
    unfold isFreeAbove
    rw [set, get, up]; simp only [Bool.and_self]; rw [none_]
    exact free_of_clear hs fuel _ above
  | fuel, .undefined, h | fuel, .bool _, h | fuel, .str _, h | fuel, .sym _, h | fuel, .num _, h | fuel, .big _, h | fuel, .math _, h | fuel, .enum _, h | fuel, .list _, h |
    fuel, .record _, h | fuel, .completion .., h | fuel, .closure .., h | fuel, .alg _, h | fuel, .node .., h | fuel, .text _, h | fuel, .real _, h | fuel, .charSet _, h |
    fuel, .rest _, h | fuel, .interval .., h | fuel, .prop .., h | fuel, .absent, h => by cases fuel <;> (unfold isClear at h; cases h)

/-! ## push -/

/-- What an Array with `n` elements gets when these are pushed: one after the other. -/
def eachPushed (o : Ref) : (n : Nat) → List (LanguageValue M.toSorts) → List (Write M)
  | _, [] => []
  | n, v :: vs => onePushed o n v ++ eachPushed o (n + 1) vs

/-- And then the length is written once more. -/
def allPushed (o : Ref) (n : Nat) (vs : List (LanguageValue M.toSorts)) : List (Write M) := eachPushed o n vs ++ [.prop o (lengthKey (M := M)) (lengthIs M (n + vs.length))]

/-- The lines of `push` from its loop on. -/
def pushLines : List (Nat × Instr) := [
  (8, .next 6 7 6),
  (9, .call 8 (.alg n%"ToString") [.prim .toNumber [.var 4]]),
  (10, .mustBeNormal 8 (.var 8)),
  (11, .call 9 (.alg n%"Set") [.var 3, .var 8, .var 6, .lit (.bool true)]),
  (12, .returnIfAbrupt 9 (.var 9)),
  (13, .eval 4 (.prim .add [.var 4, .lit (.math 1 1)])),
  (14, .loop 6),
  (15, .call 7 (.alg n%"Set") [.var 3, .lit (.string u%"length"), .prim .toNumber [.var 4], .lit (.bool true)]),
  (16, .returnIfAbrupt 7 (.var 7)),
  (17, .ret (.asCompletion (.prim .toNumber [.var 4])))]

theorem push_lines : ∀ l ∈ pushLines, (Machine.fetch Es2026 n%"%Array.prototype.push%" l.1).map (·.instr) = some l.2 := by
  intro l hl
  simp only [pushLines, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem HasPush.line (has : HasPush P) {pc : Nat} {i : Instr} (h : (pc, i) ∈ pushLines) : ∃ p, Machine.fetch P n%"%Array.prototype.push%" pc = some ⟨p, i⟩ := by
  have line := push_lines _ h
  rw [has.fetch (a := n%"%Array.prototype.push%") (by decide)]
  cases hf : Machine.fetch Es2026 n%"%Array.prototype.push%" pc with
  | none => rw [hf] at line; cases line
  | some l => rw [hf] at line; cases line; exact ⟨l.at, rfl⟩

section
variable (has : HasPush P)
include has

/-- One element more: Set with the index that the length is. -/
theorem push_one (bits : 64 ≤ M.limits.bigIntBits) {n fuel : Nat} {v : LanguageValue M.toSorts} (h : IsOpen σ o n fuel) (less : n < 4294967295) :
    EndsIn P H cx ag σ n%"Set" [.obj o, .str (nextName M n), v.val, .bool true] fun x σ' => x = .normal (.enum n%"unused") ∧ Wrote (onePushed o n v) σ σ' :=
  have name := index_of_text (M := M) less
  set has (k := .str _) h.array.toIsPlain (defines_next has.arrays bits h.array name (Nat.le_refl n)) (.new rfl (h.new _ _ name (Nat.le_refl n))) (h.free _ _ name (Nat.le_refl n))

/-- The length once more, as it is. -/
theorem push_length (bits : 64 ≤ M.limits.bigIntBits) {n fuel : Nat} (h : IsOpen σ o n fuel) :
    EndsIn P H cx ag σ n%"Set" [.obj o, (lengthKey (M := M)).val, .num (num M n), .bool true] fun x σ' => x = .normal (.enum n%"unused") ∧ Wrote [.prop o (lengthKey (M := M)) (lengthIs M n)] σ σ' := by
  refine set has (v := .num (num M n)) (fuel := 1) h.array.toIsPlain (defines_length has.arrays bits h.array (Nat.le_refl n) h.array.few) (.old h.array.length) ?_
  unfold isFreeAbove
  rw [h.writes, h.array.get]; simp only [Bool.and_self]; rw [h.array.length]

/-- The loop of `push` (§23.1.3.23, steps 5 to 8): the arguments that are left are put behind the `n` elements that are there. -/
theorem push_loop (bits : 64 ≤ M.limits.bigIntBits) (room : 100 ≤ M.limits.stringLength) {fuel : Nat} : ∀ (vs : List (LanguageValue M.toSorts)) (n : Nat) {σ : M.Store} {L : Locals M}, IsOpen σ o n fuel →
    n + vs.length ≤ 4294967295 → L.size = 10 → local? L 3 = .obj o → local? L 4 = Dates.int n → local? L 7 = .rest (vs.map (·.val)) →
      Ends P H cx ag K σ n%"%Array.prototype.push%" 8 L fun x τ => x = .normal (.num (num M (n + vs.length))) ∧ Wrote (allPushed o n vs) σ τ
  | [], n, σ, L, h, few, hs, h3, h4, h7 => by
    have same {L : Locals M} {x : Nat} (v : Value M) (hx : x < 10) (hs : L.size = 10) : local? (setLocal L x v) x = v := local?_same v (by rw [hs]; exact hx)
    obtain ⟨_, at₈⟩ := has.line (pc := 8) (.head _)
    obtain ⟨_, at₁₅⟩ := has.line (pc := 15) (List.mem_of_getElem (i := 7) (h := by decide) rfl)
    obtain ⟨_, at₁₆⟩ := has.line (pc := 16) (List.mem_of_getElem (i := 8) (h := by decide) rfl)
    obtain ⟨_, at₁₇⟩ := has.line (pc := 17) (List.mem_of_getElem (i := 9) (h := by decide) rfl)
    have number {E : Env M} {L : Locals M} {τ : M.Store} (hL : local? L 4 = Dates.int n) : eval E L (.prim .toNumber [.var 4]) τ = .ok (.num (num M n)) τ := by
      rw [eval_prim (vs := [Dates.int n]) (evalArgs_one (eval_var hL nofun) rfl)]; rfl
    refine .past at₈ (congrArg Val.visit h7) (.gives at₁₅ (vs := [.obj o, (lengthKey (M := M)).val, .num (num M n), .bool true])
      (fun E _ => args_var h3 (Dates.evalArgs_one rfl (Dates.evalArgs_one (number h4) rfl))) (push_length has bits h) fun x σ₁ ⟨e, wrote⟩ => ?_)
    subst e
    refine .unwrap (v := .enum n%"unused") at₁₆ (same _ (by decide) hs) (.ret at₁₇ (fun E _ => ?_) ⟨rfl, wrote⟩)
    exact congrArg toCompletion (number (by locals))
  | v :: vs, n, σ, L, h, few, hs, h3, h4, h7 => by
    have same {L : Locals M} {x : Nat} (v : Value M) (hx : x < 10) (hs : L.size = 10) : local? (setLocal L x v) x = v := local?_same v (by rw [hs]; exact hx)
    obtain ⟨_, at₈⟩ := has.line (pc := 8) (.head _)
    obtain ⟨_, at₉⟩ := has.line (pc := 9) (List.mem_of_getElem (i := 1) (h := by decide) rfl)
    obtain ⟨_, at₁₀⟩ := has.line (pc := 10) (List.mem_of_getElem (i := 2) (h := by decide) rfl)
    obtain ⟨_, at₁₁⟩ := has.line (pc := 11) (List.mem_of_getElem (i := 3) (h := by decide) rfl)
    obtain ⟨_, at₁₂⟩ := has.line (pc := 12) (List.mem_of_getElem (i := 4) (h := by decide) rfl)
    obtain ⟨_, at₁₃⟩ := has.line (pc := 13) (List.mem_of_getElem (i := 5) (h := by decide) rfl)
    obtain ⟨_, at₁₄⟩ := has.line (pc := 14) (List.mem_of_getElem (i := 6) (h := by decide) rfl)
    rw [List.length_cons] at few
    have less : n < 4294967295 := by omega
    have name : M.strOfUnits (numberUnits (num M n)) = nextName M n := congrArg M.strOfUnits (numberUnits_nat (by omega))
    have visit : (local? L 7).visit = some (some (v.val, .rest (vs.map (·.val)))) := (congrArg Val.visit h7).trans rfl
    refine .next at₈ (v := v.val) (w := .rest (vs.map (·.val))) visit (.gives at₉ (vs := [.num (num M n)]) (fun E _ => ?_) (string_of_number has.steps.numbers.keys room (num M n))
      fun x σ₁ ⟨e, adds⟩ => ?_)
    · refine evalArgs_one ?_ rfl
      rw [eval_prim (vs := [Dates.int n]) (evalArgs_one (eval_var (by locals) nofun) rfl)]; rfl
    subst e
    rw [name]
    refine .must (v := .str (nextName M n)) at₁₀ (by locals) (.gives at₁₁ (vs := [.obj o, .str (nextName M n), v.val, .bool true])
      (fun E _ => args_var (by locals) (args_var (by locals) (args_var (by locals) rfl))) (push_one has bits (h.keeps adds.keeps) less) fun x σ₂ ⟨e, wrote⟩ => ?_)
    subst e
    refine .unwrap (v := .enum n%"unused") at₁₂ (by locals) (.eval at₁₃ (v := Dates.int ((n + 1 : Nat) : Int)) (σ' := σ₂) (fun E _ => ?_) (.loop at₁₄ ?_))
    · exact (eval_add (a := n) (b := 1) (eval_var (by locals) nofun) rfl).trans rfl
    refine (push_loop bits room vs (n + 1) ((h.keeps adds.keeps).pushed less wrote) (by omega) (by simp only [size_setLocal, hs]) (by locals) (by locals)
      (by refine (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ?_)))))
          exact same _ (by decide) hs)).imp fun x τ ⟨e, rest⟩ => ⟨?_, ?_⟩
    · rw [e, List.length_cons, show n + 1 + vs.length = n + (vs.length + 1) by omega]
    · have all : allPushed o n (v :: vs) = onePushed o n v ++ allPushed o (n + 1) vs := by
        unfold allPushed
        rw [show eachPushed o n (v :: vs) = onePushed o n v ++ eachPushed o (n + 1) vs from rfl, List.append_assoc, List.length_cons, show n + 1 + vs.length = n + (vs.length + 1) by omega]
      rw [all]; exact (wrote.after_adds adds).trans rest

/-- spec 031 FR10 (§23.1.3.23): **`xs.push(v₁, …)` puts these values behind the elements, one after the other, and returns the new length**, for an Array with any elements and any number of values. The changes
are `allPushed`, and else only new Lists and Records are left behind. `args` is the List in which a built-in function gets its arguments (§10.3.1). Together there can be no more elements than an Array has. -/
theorem pushes (bits : 64 ≤ M.limits.bigIntBits) (room : 100 ≤ M.limits.stringLength) {n fuel : Nat} {vs : List (LanguageValue M.toSorts)} {args : Ref} {new : Value M} (h : IsOpen σ o n fuel)
    (few : n + vs.length ≤ 4294967295) (there : There σ args) (are : M.elems σ args = vs.map (·.val)) :
    Called P H cx ag σ n%"%Array.prototype.push%" [.obj o, new, .list args] fun x τ => x = .normal (.num (num M (n + vs.length))) ∧ Wrote (allPushed o n vs) σ τ := by
  have at_ := has.fetch (a := n%"%Array.prototype.push%") (by decide)
  refine ⟨_, has.own n%"%Array.prototype.push%" (by decide), rfl, .gives (at_ 0) (vs := [.obj o]) (fun E _ => rfl) (Q₁ := fun v σ' => v = .normal (.obj o) ∧ σ' = σ) ?_ fun x σ₁ ⟨e, k⟩ => ?_⟩
  · have at_ := has.fetch (a := n%"ToObject") (by decide)
    exact ⟨_, has.own n%"ToObject" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => rfl) (.no (at_ 2) (fun E _ => rfl) (.no (at_ 4) (fun E _ => rfl) (.no (at_ 6) (fun E _ => rfl)
      (.no (at_ 9) (fun E _ => rfl) (.no (at_ 11) (fun E _ => rfl) (.assert (at_ 13) (fun E _ => rfl) (.ret (at_ 14) (fun E _ => rfl) ⟨rfl, rfl⟩)))))))⟩
  subst e; replace k := k.symm; subst k
  refine .unwrap (at_ 1) rfl (.gives (at_ 2) (vs := [.obj o]) (fun E _ => rfl) (length_of has bits h.array h.reads) fun x σ₁ ⟨e, adds⟩ => ?_)
  subst e
  have are₁ : M.elems σ₁ args = vs.map (·.val) := (congrArg Contents.elems (adds.keeps args there)).trans are
  have size : M.length σ₁ args = vs.length := by rw [M.laws.length_eq, are₁, List.length_map]
  refine .unwrap (at_ 3) rfl (.eval (at_ 4) (v := Dates.int vs.length) (σ' := σ₁) (fun E _ => ?_) (.no (at_ 5) (fun E _ => ?_) (.eval (at_ 7) (v := .rest (vs.map (·.val))) (σ' := σ₁) (fun E _ => ?_) ?_)))
  · rw [eval_prim (vs := [.list args]) (evalArgs_one rfl rfl)]
    show Res.ok (Prim.nat (M.length σ₁ args)) σ₁ = _
    rw [size]; rfl
  · refine (test_compare .gt (a := (n : Int) + (vs.length : Int)) (b := 2 ^ 53 - 1) (eval_add (a := n) (b := vs.length) rfl rfl)
      (Dates.eval_sub (a := 2 ^ 53) (b := 1) (Dates.eval_pow (a := 2) (n := 53) (by decide) bits rfl rfl) rfl)).trans (congrArg (Res.ok · σ₁) (decide_eq_false ?_))
    show ¬ ((n : Int) + (vs.length : Int) > 2 ^ 53 - 1)
    omega
  · show elementsOf (Res.ok (.list args) σ₁) = _
    show Res.ok (Val.rest (M.elems σ₁ args)) σ₁ = _
    rw [are₁]
  exact (push_loop has bits room vs n (h.keeps adds.keeps) few rfl rfl rfl rfl).imp fun x τ ⟨e, wrote⟩ => ⟨e, wrote.after_adds adds⟩

end

end Facts.Elements
