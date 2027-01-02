import Facts.Elements
import Facts.Indices
import Facts.Referring
import Facts.Text

/-!
# Reading an Array of any length

`xs[i]`, `xs.length` and `xs.push` in an expression become a Reference Record with the Array as its base, and GetValue (§6.2.5.5) does the rest. Here is what it returns for an Array with any
elements (`Facts.Elements.Has`), however many there are (spec 028 DEC-1, spec 031 FR10).

In `xs[i]` the name is a Number. GetValue makes the String of it first and writes that into the Reference Record. So this is the one thing that has changed afterwards (`get_value_at`, for any
object and any Number).
-/

namespace Facts.Elements

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties Facts.Own Facts.Setting Facts.Looking Facts.Referring
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_var test_not evalArgs_one)
open EcmaEngine.ShortcutCorrect.Keys (HasKeys)

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ' : M.Store}

/-- The text of a Number, which is the name of the property when a Number is in the brackets. -/
def textOf (x : M.Number) : M.Str := M.strOfUnits (numberUnits x)

/-- ToPropertyKey (§7.1.19) of a Number. -/
theorem key_of_number (has : HasKeys P) (room : 100 ≤ M.limits.stringLength) (x : M.Number) :
    EndsIn P H cx ag σ n%"ToPropertyKey" [.num x] fun v σ' => v = .normal (.str (textOf x)) ∧ Adds σ σ' := by
  have at₁ := has.fetch (a := n%"ToPropertyKey") (by decide)
  have at₂ := has.fetch (a := n%"ToPrimitive") (by decide)
  refine ⟨_, has.steps n%"ToPropertyKey" (by decide), rfl, rfl, .gives (at₁ 0) (vs := [.num x, .enum n%"string"]) (Q₁ := fun v σ' => v = .normal (.num x) ∧ σ' = σ) (fun E _ => rfl)
    ⟨_, has.steps n%"ToPrimitive" (by decide), rfl, rfl, .no (at₂ 0) (fun E _ => rfl) (.ret (at₂ 22) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩ fun v σ₁ ⟨e, s⟩ => ?_⟩
  subst e; subst s
  refine .unwrap (at₁ 1) rfl (.no (at₁ 2) (fun E _ => rfl) (.gives (at₁ 4) (vs := [.num x]) (fun E _ => rfl) (string_of_number has room x) fun v σ₂ ⟨e, adds⟩ => ?_))
  subst e
  exact .must (at₁ 5) rfl (.ret (at₁ 6) (fun E _ => rfl) ⟨rfl, adds⟩)

/-- A data property that an object has itself is found, and then nobody looks at what is above it. -/
theorem found_own {o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {w e c : Bool} (get : hasOrdinary σ o n%"Get" = true) (own : hasOrdinary σ o n%"GetOwnProperty" = true)
    (h : M.prop σ o k = some (.data v w e c)) (fuel : Nat) : found σ k (fuel + 1) (.obj o) = some v := by
  unfold found; rw [get, own]; simp only [Bool.and_self]; rw [h]; rfl

/-- What it hasn't itself is looked for in its prototype. -/
theorem found_above {o : Ref} {k : Key M.toSorts} {proto : Value M} (get : hasOrdinary σ o n%"Get" = true) (own : hasOrdinary σ o n%"GetOwnProperty" = true)
    (up : hasOrdinary σ o n%"GetPrototypeOf" = true) (h : M.prop σ o k = none) (hp : M.field σ o n%"Prototype" = proto) (fuel : Nat) : found σ k (fuel + 1) (.obj o) = found σ k fuel proto := by
  conv => lhs; unfold found
  rw [get, own, up]; simp only [Bool.and_self]; rw [h, hp]

/-- What is found stays the same when only the name in a Reference Record changes, and the store gets more. -/
theorem found_alike (ha : Alike σ σ') {k : Key M.toSorts} {v : LanguageValue M.toSorts} : ∀ (fuel : Nat) (o : Value M), found σ k fuel o = some v → found σ' k fuel o = some v
  | fuel, .null, h => by cases fuel <;> exact h
  | fuel + 1, .obj o, h => by
    have there := there_of_found h
    have same (m : Name) (hm : m ≠ n%"ReferencedName") : hasOrdinary σ' o m = hasOrdinary σ o m := hasOrdinary_same (ha.field o there m hm)
    unfold found at h ⊢
    rw [same _ (by decide), same _ (by decide), same _ (by decide), ha.prop o there k, ha.field o there _ (by decide)]
    split at h
    · split at h
      · exact h
      · split at h
        · exact found_alike ha fuel _ h
        · cases h
    · cases h
  | 0, .obj _, h => by cases h
  | fuel, .undefined, h | fuel, .bool _, h | fuel, .str _, h | fuel, .sym _, h | fuel, .num _, h | fuel, .big _, h | fuel, .math _, h | fuel, .enum _, h | fuel, .list _, h | fuel, .record _, h
  | fuel, .completion .., h | fuel, .closure .., h | fuel, .alg _, h | fuel, .node .., h | fuel, .text _, h | fuel, .real _, h | fuel, .charSet _, h | fuel, .prop .., h | fuel, .absent, h
  | fuel, .rest _, h | fuel, .interval .., h => by cases fuel <;> cases h

/-- The Reference Record of `o[x]` for a Number `x`, before anyone has looked at it. -/
structure RefersTo (σ : M.Store) (ref o : Ref) (x : M.Number) : Prop where
  kind : M.kind σ ref = some n%"Reference Record"
  base : M.field σ ref n%"Base" = .obj o
  this : M.field σ ref n%"ThisValue" = .enum n%"empty"
  name : M.field σ ref n%"ReferencedName" = .num x

section
variable (has : HasReferring P) (keys : HasKeys P)
include has keys

/-- spec 025 FR5 (§6.2.5.5): **`o[x]` for a Number `x` is the value that `found` says for the text of `x`**, whatever properties the objects have. The text is in the Reference Record then, and
else only new Lists and Records are left behind. -/
theorem get_value_at (room : 100 ≤ M.limits.stringLength) {ref o : Ref} {x : M.Number} {v : LanguageValue M.toSorts} {fuel : Nat} (refers : RefersTo σ ref o x)
    (h : found σ (.str (textOf x)) fuel (.obj o) = some v) :
    EndsIn P H cx ag σ n%"GetValue" [.record ref] fun w σ' => w = .normal v.val ∧ Wrote [.field ref n%"ReferencedName" (.str (textOf x))] σ σ' := by
  obtain ⟨n, moved⟩ := has.get
  obtain ⟨q, q', hq, hq', plain, id, size, params⟩ := moved.proc
  obtain ⟨p, skip, branch, to⟩ := moved.branch
  have at₀ (pc : Nat) (h : pc < 3) := moved.first pc h
  have at_ := moved.rest
  cases hq'
  have kind : M.kind σ ref ≠ none := by rw [refers.kind]; exact nofun
  refine ⟨q, hq, plain, by rw [params]; rfl, ?_⟩
  rw [id, size]
  refine .no (at₀ 0 (by decide)) (fun E _ => test_not (b := true) (Variables.test_record rfl (Variables.isReference refers.kind))) (.gives (at₀ 2 (by decide)) (fun _ _ => rfl) (resolvable has refers.base) fun w σ₁ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  refine .no branch (fun E _ => rfl) ?_
  rw [to]
  refine .gives (pc := n + 0) (at_ 0) (fun _ _ => rfl) (is_property has refers.base) fun w σ₁ ⟨e, s⟩ => ?_
  subst e; replace s := s.symm; subst s
  refine .yes (at_ 1) (fun E _ => rfl) (.gives (at_ 2) (vs := [.obj o]) (fun E _ => evalArgs_one (eval_field rfl refers.base nofun) rfl) (to_object has) fun w σ₁ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  have private_ : EndsIn P H cx ag σ n%"IsPrivateReference" [.record ref] fun v σ' => v = .bool false ∧ σ' = σ := by
    have at_ := has.fetch (a := n%"IsPrivateReference") (by decide)
    exact ⟨_, has.steps n%"IsPrivateReference" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_isA (eval_field rfl refers.name nofun) rfl) (.ret (at_ 2) (fun _ _ => rfl) ⟨rfl, rfl⟩)⟩
  refine .unwrap (at_ 3) rfl (.gives (at_ 4) (vs := [.record ref]) (fun E _ => rfl) private_ fun w σ₁ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  refine .no (at_ 5) (fun E _ => rfl) (.yes (at_ 9) (fun E _ => test_not (b := false) (test_isA (eval_field rfl refers.name nofun) rfl)) (.gives (at_ 10) (vs := [.num x])
    (fun E _ => evalArgs_one (eval_field rfl refers.name nofun) rfl) (key_of_number keys room x) fun w σ₁ ⟨e, adds⟩ => ?_))
  subst e
  -- the text of the Number is written into the reference
  have kind₁ : M.kind σ₁ ref ≠ none := by rw [kept_kind adds.keeps (there_of_kind kind)]; exact kind
  refine .unwrap (at_ 11) rfl (.put (at_ 12) (r := ref) (v := .str (textOf x)) (fun E _ => rfl) ?_)
  let σ₂ := M.setField σ₁ ref n%"ReferencedName" (.str (textOf x))
  have alike : Alike σ σ₂ := (alike_of_keeps adds.keeps).trans (alike_named kind₁ _)
  have there := there_of_kind kind
  have base : M.field σ₂ ref n%"Base" = .obj o := (alike.field ref there _ (by decide)).trans refers.base
  have this : M.field σ₂ ref n%"ThisValue" = .enum n%"empty" := (alike.field ref there _ (by decide)).trans refers.this
  have name : M.field σ₂ ref n%"ReferencedName" = .str (textOf x) := by rw [M.laws.field_setField σ₁ ref _ _ _ kind₁]; exact ite_eq_left rfl
  have wrote : Wrote [.field ref n%"ReferencedName" (.str (textOf x))] σ σ₂ := .one adds (.field ..) kind
  have h₂ := found_alike alike _ _ h
  have method : hasOrdinary σ₂ o n%"Get" = true := by
    cases fuel with
    | zero => cases h₂
    | succ n =>
      unfold found at h₂
      split at h₂
      · next hm => rw [Bool.and_eq_true] at hm; exact hm.1
      · cases h₂
  refine .eval (at_ 13) (v := .str (textOf x)) (fun E _ => eval_field rfl name nofun) (.gives (at_ 14) (vs := [.record ref]) (fun E _ => rfl) (this_value has base this) fun w σ₃ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  refine .internal (at_ 15) (vs := [.str (textOf x), .obj o]) (fun E _ => args_var rfl (args_var rfl (args_var rfl rfl))) rfl (ordinary_is has.looking.writing.objects method rfl) (gets has.looking fuel o h₂)
    fun w σ₃ ⟨e, adds₂⟩ => ?_
  subst e
  exact .unwrap (at_ 16) rfl (.ret (at_ 17) (fun E _ => Entries.completion_value v (eval_var rfl (value_there v))) ⟨rfl, wrote.adds adds₂⟩)

end

end Facts.Elements
