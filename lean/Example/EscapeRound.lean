import EcmaEngine.KernelProgram
import Facts.EscapeRound

/-!
# The loop that escapes a text, for one text

`Facts.EscapeRound.escapes_from_first` says what the loop of React DOM leaves for every text. Here is one text, and the kernel goes through the rounds (spec 031 FR7).
-/

namespace Example.EscapeRound

open Ecma Ecma.Machine Facts Facts.EscapeRound

/-- JavaScript in one engine. -/
abbrev Js : Model := EcmaEngine.model .v8

def text (s : Utf16) : Value Js := .str (Js.strLit s)

/-- `Ada & <b>` has its first such character at 4. After 5 rounds, and one that leaves the loop, `html` is the text up to the last one, and nothing is behind that. -/
example : (Op.rounds round 3 2).value [.num (num Js 4), .num (num Js 0), text u%"", text u%"Ada & <b>"] = some (text u%"Ada &amp; &lt;b&gt;") :=
  Op.rounds_value (n := 6) (ws := [.num (num Js 9), .num (num Js 9), text u%"Ada &amp; &lt;b&gt;"]) (by decide +kernel)

end Example.EscapeRound
