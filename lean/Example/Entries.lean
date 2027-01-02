import EcmaEngine.KernelProgram
import Facts.Entries

/-!
# A Map with a key that nobody knows

What `map.get(k)` returns after `map.set(k, v)`, for a Map with any entries and any key, and the same on lean-web's machine for a few. A statement that `get` still finds what was there before, or an entry that
was deleted, could not be proved (spec 025 FR5).
-/

namespace Example.Entries

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect Facts Facts.Entries

theorem has_mapping : HasMapping es2026.plain := fun a _ => by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]

/-- Whatever the model is, whatever entries the Map has, and whatever the name is: after `aliases.set(name, v)`, `aliases.get(name)` returns `v`, and `get` of another name returns what it did before. -/
example {M : Model} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ : M.Store} {aliases data : Ref} {es : List (Entry M)} (lives : Lives σ aliases data es) (name other : M.Str) (v : LanguageValue M.toSorts)
    (ne : M.strIs name other = false) :
    EndsIn es2026.plain H cx ag σ n%"%Map.prototype.set%" [.obj aliases, .undefined, .str name, v.val] fun x σ' => x = .normal (.obj aliases) ∧
      EndsIn es2026.plain H cx ag σ' n%"%Map.prototype.get%" [.obj aliases, .undefined, .str name] (fun x _ => x = .normal v.val) ∧
      EndsIn es2026.plain H cx ag σ' n%"%Map.prototype.get%" [.obj aliases, .undefined, .str other] (fun x _ => x = .normal (valueAt ⟨.str other, rfl⟩ es)) := by
  refine (set_gives has_mapping lives.toIsMap (by rw [lives.list]; exact nofun) ⟨.str name, rfl⟩ v).imp fun x σ' ⟨e, put⟩ => ⟨e, ?_⟩
  obtain ⟨r, after⟩ := put.lives lives
  refine ⟨(get_gives has_mapping after.toIsMap ⟨.str name, rfl⟩).imp fun x _ h => ?_, (get_gives has_mapping after.toIsMap ⟨.str other, rfl⟩).imp fun x _ h => ?_⟩
  · rw [h.1]; exact congrArg _ (valueAt_putIn ..)
  · rw [h.1]; exact congrArg _ (valueAt_putIn_apart (k := ⟨.str name, rfl⟩) (k' := ⟨.str other, rfl⟩) v r ne es)

/-! ## On the machine -/

/-- JavaScript in one engine. -/
abbrev Js : Model := model .v8

def str (s : Utf16) : Value Js := .str (Js.strLit s)

/-- A Map without entries. -/
def start : Ref × Js.Store :=
  let (data, σ) := Js.alloc Js.empty n%"List" []
  Js.alloc σ n%"Object" [(n%"MapData", .list data)]

/-- The store after a call of an algorithm, and what it returns. -/
def run (a : AlgId) (args : List (Value Js)) (σ : Js.Store) : Option (Value Js × Js.Store) :=
  match activate (M := Js) es2026 a args σ with
  | .ok (frame, σ) => go 400 ⟨[frame], [], 0, σ, (), 0⟩
  | .error _ => none
where
  go : Nat → Config Js host → Option (Value Js × Js.Store)
    | 0, _ => none
    | n + 1, c => match Machine.step es2026 host c with
      | .next c => go n c
      | .done v c => some (v, c.store)
      | _ => none

/-- A call of a method of the Map after others. -/
inductive Call where
  | set (k v : Value Js)
  | get (k : Value Js)
  | has (k : Value Js)
  | delete (k : Value Js)

def Call.run (σ : Js.Store) : Call → Option (Value Js × Js.Store)
  | .set k v => Entries.run n%"%Map.prototype.set%" [.obj start.1, .undefined, k, v] σ
  | .get k => Entries.run n%"%Map.prototype.get%" [.obj start.1, .undefined, k] σ
  | .has k => Entries.run n%"%Map.prototype.has%" [.obj start.1, .undefined, k] σ
  | .delete k => Entries.run n%"%Map.prototype.delete%" [.obj start.1, .undefined, k] σ

/-- What the last of some calls returns. -/
def last : List Call → (σ : Js.Store) → Option (Value Js)
  | [], _ => none
  | [c], σ => (c.run σ).map (·.1)
  | c :: cs, σ => (c.run σ).bind fun r => last cs r.2

def zero : Value Js := .num (Js.numOf (.int 0))
def minusZero : Value Js := .num Js.numNegZero

#guard last [.get (str u%"className")] start.2 == some (.normal .undefined)
#guard last [.set (str u%"className") (str u%"class"), .get (str u%"className")] start.2 == some (.normal (str u%"class"))
#guard last [.set (str u%"a") (str u%"1"), .set (str u%"b") (str u%"2"), .set (str u%"a") (str u%"3"), .get (str u%"a")] start.2 == some (.normal (str u%"3"))
#guard last [.set (str u%"a") (str u%"1"), .set (str u%"b") (str u%"2"), .delete (str u%"a"), .has (str u%"a")] start.2 == some (.normal (.bool false))
#guard last [.set (str u%"a") (str u%"1"), .delete (str u%"a"), .set (str u%"a") (str u%"2"), .get (str u%"a")] start.2 == some (.normal (str u%"2"))
-- -0 and +0 are one key, and NaN is found.
#guard last [.set minusZero (str u%"zero"), .get zero] start.2 == some (.normal (str u%"zero"))
#guard last [.set (.num Js.numNaN) (str u%"nan"), .has (.num Js.numNaN)] start.2 == some (.normal (.bool true))

-- Wrong statements: `get` finds the value that a key had first, or the key of an entry that was deleted, or a String as if it were a Number.
#guard last [.set (str u%"a") (str u%"1"), .set (str u%"a") (str u%"2"), .get (str u%"a")] start.2 != some (.normal (str u%"1"))
#guard last [.set (str u%"a") (str u%"1"), .delete (str u%"a"), .get (str u%"a")] start.2 != some (.normal (str u%"1"))
#guard last [.set (str u%"0") (str u%"1"), .has zero] start.2 != some (.normal (.bool true))

end Example.Entries
