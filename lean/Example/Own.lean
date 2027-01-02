import EcmaEngine.KernelProgram
import Facts.Setting

/-!
# A property with a name that nobody knows

What `hasOwnProperty.call(o, k)` returns and what `o[k] = v` leaves, for an object with any properties, and the same on lean-web's machine for some objects. A statement that an object has a property which
it only inherits, or that a write leaves another property changed, could not be proved (spec 025 FR5).
-/

namespace Example.Own

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect Facts Facts.Own Facts.Setting

theorem has_steps (a : AlgId) : es2026.plain.def? a = (Es2026.def? a).map Def.plain := by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]

theorem has_objects : es2026.plain.objects.find? n%"ordinary object" = Es2026.objects.find? n%"ordinary object" := by rw [show es2026 = Es2026 from Es2026.eq_lower]; rfl

/-- Whatever the model is, whatever properties the object has, and whatever the name is: `hasOwnProperty.call(cache, name)` is whether it has that one. -/
example {M : Model} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ : M.Store} {cache : Ref} (there : There σ cache) (ordinary : hasOrdinary σ cache n%"GetOwnProperty" = true) (name : M.Str) :
    EndsIn es2026.plain H cx ag σ n%"%Object.prototype.hasOwnProperty%" [.obj cache, .undefined, .str name] fun v σ' => v = .normal (.bool (M.prop σ cache (.str name)).isSome) ∧ Adds σ σ' :=
  hasOwnProperty (k := .str name) (asks_of_steps ⟨fun a _ => has_steps a, has_objects⟩ (fun a _ => has_steps a) there ordinary)

/-- `cache[name] = true`, when it has no such property yet and nothing above it has one that keeps it from being written: one property is new, and everything else is as it was. -/
example {M : Model} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ : M.Store} {cache : Ref} (takes : Takes σ cache true) (name : M.Str) (new : M.prop σ cache (.str name) = none) {fuel : Nat}
    (free : isFreeAbove σ (.str name) fuel (.obj cache) = true) :
    EndsIn es2026.plain H cx ag σ n%"ordinary object.[[Set]]" [.obj cache, .str name, .bool true, .obj cache] fun x σ' =>
      x = .normal (.bool true) ∧ Wrote [.prop cache (.str name) (.data ⟨.bool true, rfl⟩ true true true)] σ σ' :=
  have has : HasWriting es2026.plain := ⟨fun a _ => has_steps a, has_objects⟩
  sets has (k := .str name) (v := ⟨.bool true, rfl⟩) fuel cache takes.toIsPlain (takes_defines has takes) (.new rfl new) free

/-! ## On the machine -/

/-- JavaScript in one engine. -/
abbrev Js : Model := model .v8

def key (s : Utf16) : Key Js.toSorts := .str (Js.strLit s)

/-- An object without any internal method of its own, with a prototype. -/
def object (σ : Js.Store) (above : Value Js) : Ref × Js.Store := Js.alloc σ n%"Object" [(n%"Prototype", above), (n%"Extensible", .bool true)]

def yes : LanguageValue Js.toSorts := ⟨.bool true, rfl⟩

/-- `class="a"`: an object with a property and with an accessor, which inherits from one with another property. -/
def start : Ref × Js.Store :=
  let (above, σ) := object Js.empty .null
  let σ := Js.setProp σ above (key u%"inherited") (.data yes true true true)
  let (o, σ) := object σ (.obj above)
  let σ := Js.setProp σ o (key u%"class") (.data yes false false false)
  (o, Js.setProp σ o (key u%"read") (.accessor .undefined .undefined true true))

/-- What a call of an algorithm returns, and the store then. -/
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

def hasOwn (s : Utf16) : Option (Value Js) := (run n%"%Object.prototype.hasOwnProperty%" [.obj start.1, .undefined, .str (Js.strLit s)] start.2).map (·.1)

#guard hasOwn u%"class" == some (.normal (.bool true))
#guard hasOwn u%"read" == some (.normal (.bool true))
#guard hasOwn u%"id" == some (.normal (.bool false))

-- A wrong statement: what an object inherits is no property of its own.
#guard (Js.prop start.2 start.1 (key u%"inherited")).isSome == false
#guard hasOwn u%"inherited" != some (.normal (.bool true))

/-- What a [[Set]] returns, and which keys the object has then. -/
def write (s : Utf16) : Option (Value Js × List (Option (Value Js))) :=
  (run n%"ordinary object.[[Set]]" [.obj start.1, .str (Js.strLit s), .bool true, .obj start.1] start.2).map fun (v, σ) => (v, (Js.propKeys σ start.1).map fun k => some k.val)

#guard write u%"seen" == some (.normal (.bool true), [u%"class", u%"read", u%"seen"].map fun s => some (.str (Js.strLit s)))
#guard write u%"inherited" == some (.normal (.bool true), [u%"class", u%"read", u%"inherited"].map fun s => some (.str (Js.strLit s)))

-- A wrong statement: a property that can't be written isn't, and an accessor without a setter takes nothing. `Sets` and `isFreeAbove` leave both out.
#guard isFreeAbove start.2 (key u%"class") 5 (.obj start.1) == false
#guard isFreeAbove start.2 (key u%"read") 5 (.obj start.1) == false
#guard isFreeAbove start.2 (key u%"seen") 5 (.obj start.1) == true
#guard write u%"class" == some (.normal (.bool false), [u%"class", u%"read"].map fun s => some (.str (Js.strLit s)))
#guard write u%"read" == some (.normal (.bool false), [u%"class", u%"read"].map fun s => some (.str (Js.strLit s)))

end Example.Own
