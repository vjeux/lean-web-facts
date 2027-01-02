import EcmaEngine.ShortcutCorrect
import Facts.ArrayCells

/-!
# An Array that nobody knows the length of

`xs[i]`, `xs.length` and `xs.push` in the steps of ES2026, for an Array with any elements (spec 031 FR10), and the same on lean-web's machine for an Array with three. What is said of every Array
can only be used when a program has the steps that are spoken of, so here is that ES2026 has them.
-/

namespace Example.Reading

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect Facts Facts.Elements Facts.Exact Facts.Json Facts.Looking Facts.Referring Facts.Setting

theorem has_steps (a : AlgId) : es2026.plain.def? a = (Es2026.def? a).map Def.plain := by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]

/-- GetValue and PutValue of ES2026 are where they are. -/
theorem moved {a : AlgId} {x m skip : Nat} {size : Nat} {params : List Notation.ParamMode} {is js : List Line}
    (h : movedOf es2026 a m = some (a, size, params, is, some (.branch (.is (.var x) (.lit (.bool true))) skip), js)) (hn : 3 + 1 + skip = m) : Moved es2026.plain a x m m :=
  moved_of h (by rw [show movedOf Es2026 a m = movedOf es2026 a m by rw [show es2026 = Es2026 from Es2026.eq_lower], h]; rfl) hn

/-- ES2026 has the steps that are spoken of. -/
theorem has_referring : HasReferring es2026.plain where
  looking := ⟨fun a _ => has_steps a, fun a _ => has_steps a, by rw [show es2026 = Es2026 from Es2026.eq_lower]; rfl⟩
  steps a _ := has_steps a
  get := ⟨5, by
    have same : movedOf es2026 n%"GetValue" 5 = movedOf Es2026 n%"GetValue" 5 := by rw [show es2026 = Es2026 from Es2026.eq_lower]
    exact moved (skip := 1) (same.trans rfl) rfl⟩
  put := ⟨10, by
    have same : movedOf es2026 n%"PutValue" 10 = movedOf Es2026 n%"PutValue" 10 := by rw [show es2026 = Es2026 from Es2026.eq_lower]
    exact moved (skip := 6) (same.trans rfl) rfl⟩

variable {answers : Answers} {H : HostOps (withAnswers .v8 answers)} {cx : List Ref} {ag : Ref} {σ : (withAnswers .v8 answers).Store} {ref children proto : Ref} {elements : List Lang}

/-- Whatever the elements are and however many: `children[i]` is the element with the number *i*. -/
example {i : Nat} (refers : RefersTo (M := withAnswers .v8 answers) σ ref children ((withAnswers .v8 answers).numOf (.int i))) (is : IsArrayAt σ children proto elements) (below : i < elements.length) :
    EndsIn es2026.plain H cx ag σ n%"GetValue" [.record ref] fun w τ => w = .normal elements[i].val ∧
      Wrote (M := withAnswers .v8 answers) [.field ref n%"ReferencedName" (.str (Json.indexText i))] σ τ :=
  element_value has_referring the_standard_has_properties.keys (by decide) refers is (List.getElem?_eq_getElem below)

/-- `children.length` is how many there are. -/
example (refers : Refers (M := withAnswers .v8 answers) σ ref children (lengthKey (M := withAnswers .v8 answers))) (is : IsArrayAt σ children proto elements) :
    EndsIn es2026.plain H cx ag σ n%"GetValue" [.record ref] fun w τ => w = .normal (.num ((withAnswers .v8 answers).numOf (.int elements.length))) ∧ Adds (M := withAnswers .v8 answers) σ τ :=
  length_value has_referring refers is

/-! ## On the machine -/

/-- JavaScript in one engine. -/
abbrev Js : Model := model .v8

def text (s : Utf16) : LanguageValue Js.toSorts := ⟨.str (Js.strLit s), rfl⟩

/-- `["a", "b", "c"]`, whose prototype has one property. -/
def start : Ref × Js.Store :=
  let (proto, σ) := Js.alloc Js.empty n%"Object" [(n%"Prototype", .null), (n%"Extensible", .bool true)]
  let σ := Js.setProp σ proto (.str (Js.strLit u%"push")) (.data (text u%"the function") true false true)
  let (list, σ) := Js.alloc σ n%"List" []
  let (o, σ) := Js.alloc σ n%"Object" (arrayFields proto list)
  (o, Js.setProps σ o (Json.elements [text u%"a", text u%"b", text u%"c"]))

/-- What GetValue returns for a reference with this name, and the name that the reference has then. -/
def read (name : Value Js) : Option (Value Js × Value Js) :=
  let (ref, σ) := Js.alloc start.2 n%"Reference Record" [(n%"Base", .obj start.1), (n%"ReferencedName", name), (n%"Strict", .bool true), (n%"ThisValue", .enum n%"empty")]
  match activate (M := Js) es2026 n%"GetValue" [.record ref] σ with
  | .ok (frame, σ) => (go 400 ⟨[frame], [], 0, σ, (), 0⟩).map fun (v, σ) => (v, Js.field σ ref n%"ReferencedName")
  | .error _ => none
where
  go : Nat → Config Js host → Option (Value Js × Js.Store)
    | 0, _ => none
    | n + 1, c => match Machine.step es2026 host c with
      | .next c => go n c
      | .done v c => some (v, c.store)
      | _ => none

def num (i : Int) : Value Js := .num (Js.numOf (.int i))

#guard read (num 1) == some (.normal (text u%"b").val, (text u%"1").val)
#guard read (text u%"length").val == some (.normal (num 3), (text u%"length").val)
#guard read (text u%"push").val == some (.normal (text u%"the function").val, (text u%"push").val)

-- Wrong statements: behind the last element there is none, and the reference doesn't keep the Number.
#guard read (num 3) == some (.normal .undefined, (text u%"3").val)
#guard read (num 1) != some (.normal (text u%"b").val, num 1)

end Example.Reading
