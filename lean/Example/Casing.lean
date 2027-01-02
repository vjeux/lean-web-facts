import EcmaEngine.KernelProgram
import Facts.Casing

/-!
What `toUpperCase` and `toLowerCase` return, on lean-web's machine: the String that `Facts.mapped` says, for letters that become several, a sigma at the end of a word, letters outside the
Basic Multilingual Plane, and a surrogate without its other half. A statement that each code point becomes one, that a sigma is the same everywhere, or that each code unit is mapped by itself,
could not be proved (spec 025 FR5).
-/

namespace Example.Casing

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := model .v8

/-- What a function of `String.prototype` returns for a String with these code units. -/
def run (a : AlgId) (us : List Nat) : Option (Value Js) :=
  match activate (M := Js) es2026 a [.str (Js.strOfUnits us), .undefined] Js.empty with
  | .ok (frame, σ) => go 400 ⟨[frame], [], 0, σ, (), 0⟩
  | .error _ => none
where
  go : Nat → Config Js host → Option (Value Js)
    | 0, _ => none
    | n + 1, c => match Machine.step es2026 host c with
      | .next c => go n c
      | .done v _ => some v
      | _ => none

def upper (us : List Nat) : Option (Value Js) := run n%"%String.prototype.toUpperCase%" us
def lower (us : List Nat) : Option (Value Js) := run n%"%String.prototype.toLowerCase%" us

/-- A String with these code units, as the functions return it. -/
def text (us : List Nat) : Option (Value Js) := some (.normal (.str (Js.strOfUnits us)))

/-- The String that `upper_steps` says. -/
def wantedUpper (us : List Nat) : Option (Value Js) := text (mapped (M := Js) Js.unicode.toUppercase (Js.strOfUnits us))

/-- The String that `lower_steps` says. -/
def wantedLower (us : List Nat) : Option (Value Js) := text (mapped (M := Js) Js.unicode.toLowercase (Js.strOfUnits us))

-- Nothing, "aZ1", "ß", "ŉ", "ﬃ", "İ", "ΑΣ", "ΑΣΑ", "Σ", "𐐨", "𐐀", a leading surrogate before "a", a trailing one after it, and both in the wrong order.
#guard [[], [0x61, 0x5A, 0x31], [0xDF], [0x149], [0xFB03], [0x130], [0x391, 0x3A3], [0x391, 0x3A3, 0x391], [0x3A3], [0xD801, 0xDC28], [0xD801, 0xDC00], [0xD801, 0x61], [0x61, 0xDC28],
  [0xDC28, 0xD801]].all fun us => upper us == wantedUpper us && lower us == wantedLower us

-- "ß" is "SS", "ΑΣ" is "ας", and "𐐨" is "𐐀".
#guard upper [0xDF] == text [0x53, 0x53]
#guard lower [0x391, 0x3A3] == text [0x3B1, 0x3C2]
#guard upper [0xD801, 0xDC28] == text [0xD801, 0xDC00]

-- Wrong statements: "ß" stays as it is, the sigma at the end of "ΑΣ" is "σ", and "𐐨" stays as it is, since none of its two code units is a letter.
#guard upper [0xDF] != text [0xDF]
#guard lower [0x391, 0x3A3] != text [0x3B1, 0x3C3]
#guard upper [0xD801, 0xDC28] != text ([0xD801, 0xDC28].flatMap Js.unicode.upper)

/-- In this engine the mappings give code points, so that condition is gone. What is left is that the result is no longer than a String can be. -/
theorem upper_of (has : HasSteps Es2026.plain) (s : Js.Str) (room : (mapped Js.unicode.toUppercase s).length ≤ Js.limits.stringLength) :
    EndsIn Es2026.plain host [] 0 Js.empty n%"%String.prototype.toUpperCase%" [.str s, .undefined] fun v σ' =>
      v = .normal (.str (Js.strOfUnits (mapped Js.unicode.toUppercase s))) ∧ Keeps Js.empty σ' :=
  upper_steps has (fun _ _ => def?_plain ..) (upper_keeps .v8) _ s room

end Example.Casing
