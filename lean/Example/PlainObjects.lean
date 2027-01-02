import EcmaEngine.KernelProgram
import Facts.PlainObjects

/-!
# An object as a list of names and values

What `cache[name]`, `cache[name] = v`, `name in cache` and `hasOwnProperty.call(cache, name)` do with an object of any size and a name that nobody knows, and the same on lean-web's machine for a small one. Names and
values are a list, and a program's own functions can be proved about that list. It could not be proved that a write leaves another name with another value, or that a name comes first that is new (spec 025 FR5).
-/

namespace Example.PlainObjects

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect Facts Facts.Json Facts.Referring Facts.PlainObjects

/-- JavaScript in one engine, whose implementation answers nothing of its own. -/
def answers : Answers := fun _ _ _ => none
abbrev Js : Model := withAnswers .v8 answers

def text (s : Utf16) : Text := .ofLiteral s
def yes : Lang := ⟨.bool true, rfl⟩
def no : Lang := ⟨.bool false, rfl⟩

/-- Whatever names and values an object has, and whatever the names `s` and `t` are: after `o[s] = v` it has `v` for `s`, and for `t` what it had. -/
example {H : HostOps Js} {P : Machine.Program} {cx : List Ref} {ag : Ref} {σ : Js.Store} {ref o proto : Ref} {ps : List (Text × Lang)} {s t : Text} {v : Lang} (has : HasReferring P)
    (refers : Refers (M := Js) σ ref o (.str s)) (h : IsPlainAt σ o proto ps) (there : (valueIn s ps).isSome = true) (ne : t ≠ s) :
    EndsIn P H cx ag σ n%"PutValue" [.record ref, v.val] fun _ τ => ∃ qs, IsPlainAt τ o proto qs ∧ valueIn s qs = some v ∧ valueIn t qs = valueIn t ps :=
  (writes (fuel := 0) has refers h fun e => by rw [e] at there; cases there).imp fun _ _ ⟨_, h⟩ =>
    ⟨_, h.here, (valueIn_writeIn s s v ps).trans (ite_eq_left rfl), (valueIn_writeIn s t v ps).trans (ite_eq_right ne)⟩

/-! ## On the machine -/

/-- The engine without any answers of its own, for a run. -/
abbrev Engine : Model := model .v8

/-- `{a: true, b: false}`, whose prototype has nothing, and a reference to one of its names. -/
def start (name : Utf16) : Ref × Ref × Engine.Store :=
  let (above, σ) := Engine.alloc Engine.empty n%"Object" [(n%"Prototype", .null), (n%"Extensible", .bool true)]
  let (l, σ) := Engine.alloc σ n%"List" []
  let (o, σ) := Engine.alloc σ n%"Object" (objectFields above l)
  let σ := Engine.setProps σ o (Json.named [(text u%"a", yes), (text u%"b", no)])
  let (ref, σ) := Engine.alloc σ n%"Reference Record" [(n%"Base", .obj o), (n%"ReferencedName", .str (text name)), (n%"Strict", .bool true), (n%"ThisValue", .enum n%"empty")]
  (o, ref, σ)

/-- What a call of an algorithm returns, and the store then. -/
def run (a : AlgId) (args : List (Value Engine)) (σ : Engine.Store) : Option (Value Engine × Engine.Store) :=
  match activate (M := Engine) es2026 a args σ with
  | .ok (frame, σ) => go 600 ⟨[frame], [], 0, σ, (), 0⟩
  | .error _ => none
where
  go : Nat → Config Engine host → Option (Value Engine × Engine.Store)
    | 0, _ => none
    | n + 1, c => match Machine.step es2026 host c with
      | .next c => go n c
      | .done v c => some (v, c.store)
      | _ => none

def read (name : Utf16) : Option (Value Engine) := let (_, ref, σ) := start name; (run n%"GetValue" [.record ref] σ).map (·.1)
def isThere (name : Utf16) : Option (Value Engine) := let (o, _, σ) := start name; (run n%"HasProperty" [.obj o, .str (text name)] σ).map (·.1)

/-- The names and values after a write. -/
def write (name : Utf16) (v : Lang) : Option (List (Key sorts × Property sorts)) := let (o, ref, σ) := start name; (run n%"PutValue" [.record ref, v.val] σ).map fun r => (Store.props r.2 o).toList

#guard read u%"a" == some (.normal (.bool true))
#guard read u%"c" == some (.normal .undefined)
#guard isThere u%"b" == some (.normal (.bool true))
#guard isThere u%"c" == some (.normal (.bool false))
#guard write u%"a" no == some (Json.named [(text u%"a", no), (text u%"b", no)])
#guard write u%"c" yes == some (Json.named [(text u%"a", yes), (text u%"b", no), (text u%"c", yes)])

-- Wrong statements: a name that is new comes first, a write moves a name to the end, and a name without a value is there.
#guard write u%"c" yes != some (Json.named [(text u%"c", yes), (text u%"a", yes), (text u%"b", no)])
#guard write u%"a" no != some (Json.named [(text u%"b", no), (text u%"a", no)])
#guard isThere u%"c" != some (.normal (.bool true))

end Example.PlainObjects
