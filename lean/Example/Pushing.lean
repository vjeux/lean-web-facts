import EcmaEngine.ShortcutCorrect
import Facts.ArrayPush

/-!
# `push` on an Array that nobody knows the length of

`target.push(text)` in the steps of ES2026, for an Array with any elements (spec 031 FR10), and the same on lean-web's machine for an Array with three. ES2026 has all the steps that the theorem asks
for, with the parser without Annex B.
-/

namespace Example.Pushing

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect Facts Facts.Elements Facts.Exact Facts.Json Facts.Looking Facts.Setting

/-- ES2026 as its steps alone, with the parser that lean-web has for it. -/
abbrev standard : Machine.Program := (lower Ecma.Gen.Es2026.program EcmaParse.Es2026.edition.ops).plain

theorem has_steps (a : AlgId) : standard.def? a = (Es2026.def? a).map Def.plain := by
  rw [def?_plain, show (lower Ecma.Gen.Es2026.program EcmaParse.Es2026.edition.ops).def? a = es2026.def? a from rfl, show es2026 = Es2026 from Es2026.eq_lower]

theorem has_writing : HasWriting standard := ⟨fun a _ => has_steps a, by
  show es2026.objects.find? n%"ordinary object" = _
  rw [show es2026 = Es2026 from Es2026.eq_lower]; rfl⟩

theorem has_keys : Keys.HasKeys standard where
  steps a _ := has_steps a
  names := ⟨fun a _ => has_steps a, fun op ho alt ha => the_standard_has_names.rules op ho alt ha⟩
  points a _ := has_steps a
  early a ha := the_standard_has_properties.keys.early a ha

/-- ES2026 has the steps of `push`, and its parser reads every index. -/
theorem has_push : HasPush standard where
  own a _ := has_steps a
  arrays := ⟨fun a _ => has_steps a, has_writing, has_keys, IndexText.es2026_reads⟩
  looking := ⟨fun a _ => has_steps a, has_writing⟩
  steps := ⟨⟨fun a _ => has_steps a, has_keys⟩, fun a _ => has_steps a⟩

variable {answers : Answers} {H : HostOps (withAnswers .v8 answers)} {cx : List Ref} {ag : Ref} {σ : (withAnswers .v8 answers).Store} {target proto args : Ref} {texts : List Lang}

/-- Whatever `target` has in it, and however much: after `target.push(text)` it has one element more. -/
example {text : Lang} (is : IsArrayAt σ target proto texts) (clear : isClear (M := withAnswers .v8 answers) σ 5 (.obj proto) = true) (less : texts.length < mostLength)
    (there : There (M := withAnswers .v8 answers) σ args) (one : (withAnswers .v8 answers).elems σ args = [text.val]) :
    Called standard H cx ag σ n%"%Array.prototype.push%" [.obj target, .undefined, .list args] fun x τ =>
      x = .normal (.num ((withAnswers .v8 answers).numOf (.int (texts.length + 1 : Nat)))) ∧ Fills σ target proto (texts ++ [text]) τ :=
  push_gives (vs := [text]) has_push (by decide) (by decide) is clear less there one

/-! ## On the machine -/

/-- JavaScript in one engine. -/
abbrev Js : Model := model .v8

def text (s : Utf16) : LanguageValue Js.toSorts := ⟨.str (Js.strLit s), rfl⟩

def num (i : Int) : Value Js := .num (Js.numOf (.int i))

/-- An Array with the elements *"a"*, *"b"* and *"c"*. Its prototype is an object in which `has` are the names. -/
def start (has : List Utf16) : (Ref × Ref) × Js.Store :=
  let (proto, σ) := Js.alloc Js.empty n%"Object" [(n%"Prototype", .null), (n%"Extensible", .bool true)]
  let σ := Js.setProps σ proto (has.map fun s => (.str (Js.strLit s), .data (text u%"above") false false true))
  let (list, σ) := Js.alloc σ n%"List" []
  let (o, σ) := Js.alloc σ n%"Object" (arrayFields proto list)
  ((o, proto), Js.setProps σ o (Json.elements [text u%"a", text u%"b", text u%"c"]))

/-- What `push` returns on the Array of `start has`, and the names and values of the Array then. The program is the one that the theorem is about, with its parser. -/
def push (has : List Utf16) (vs : List (Value Js)) : Option (Value Js × List (Option (Value Js) × Option (Value Js))) :=
  let ((o, _), σ) := start has
  match activate (M := Js) standard n%"%Array.prototype.push%" (.obj o :: .undefined :: vs) σ with
  | .ok (frame, σ) => (go 20000 ⟨[frame], [], 0, σ, (), 0⟩).map fun (v, σ) => (v, (Js.propKeys σ o).map fun k => (some k.val, (Js.prop σ o k).bind fun | .data v .. => some v.val | _ => none))
  | .error _ => none
where
  go : Nat → Config Js host → Option (Value Js × Js.Store)
    | 0, _ => none
    | n + 1, c => match Machine.step standard host c with
      | .next c => go n c
      | .done v c => some (v, c.store)
      | _ => none

/-- The names and values of an Array with these elements. -/
def holds (vs : List (Value Js)) : List (Option (Value Js) × Option (Value Js)) :=
  (some (text u%"length").val, some (num vs.length)) :: vs.zipIdx.map fun (v, i) => (some (.str (Json.indexText i)), some v)

#guard push [] [num 1, .undefined] == some (.normal (num 5), holds [(text u%"a").val, (text u%"b").val, (text u%"c").val, num 1, .undefined])
#guard push [] [] == some (.normal (num 3), holds [(text u%"a").val, (text u%"b").val, (text u%"c").val])

-- Wrong statements: the new length isn't the old one, and an element isn't put in front.
#guard push [] [num 1] != some (.normal (num 3), holds [(text u%"a").val, (text u%"b").val, (text u%"c").val, num 1])
#guard push [] [num 1] != some (.normal (num 4), holds [num 1, (text u%"a").val, (text u%"b").val, (text u%"c").val])

-- And the theorem's condition is needed: where the prototype has a property *"3"* that can't be written, the Array can't get one (§10.1.9.2), so `push` wants to throw. With the name *"4"* there, one element
-- can be pushed, but the condition is about all indices.
#guard isClear (start []).2 5 (.obj (start []).1.2)
#guard !isClear (start [u%"3"]).2 5 (.obj (start [u%"3"]).1.2)
#guard push [u%"3"] [num 1] != some (.normal (num 4), holds [(text u%"a").val, (text u%"b").val, (text u%"c").val, num 1])
#guard push [u%"4"] [num 1] == some (.normal (num 4), holds [(text u%"a").val, (text u%"b").val, (text u%"c").val, num 1])

end Example.Pushing
