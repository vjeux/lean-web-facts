import EcmaEngine.KernelProgram
import Facts.Cases

/-!
# A loop as an operation

The loop that puts `&lt;` in the place of each `<` of a text, as one operation: `Op.rounds` with what one round does. Its value for a text is what the loop leaves (spec 028 DEC-5). Two
scripts that go through such a loop have the same value there when their rounds are equal, whatever the text is.
-/

namespace Example.Round

open Ecma Ecma.Machine Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := EcmaEngine.model .v8

/-- `for (; index < text.length; index++) html += text.charCodeAt(index) === 60 ? "&lt;" : text.slice(index, index + 1)`

The values are `index` and `html`, and then the text, which is the same in every round. What is computed in a round follows them. -/
def escape : Facts.Round :=
  .term .length [.at 2] <| .ask .less [.at 0, .at 3]
    (.term .sum [.at 0, .int 1] <| .term .unit [.at 2, .at 0] <| .term .toNumber [.at 5] <| .ask (.same .strict) [.at 6, .num 60]
      (.term .concat [.at 1, .text (u%"&lt;").units] <| .again [.at 4, .at 7])
      (.term .part [.at 2, .at 0, .at 4] <| .term .concat [.at 1, .at 7] <| .again [.at 4, .at 8]))
    (.leave [.at 0, .at 1])

def text (s : Utf16) : Value Js := .str (Js.strLit s)

/-- After four rounds and one that leaves the loop it has made this text. -/
example : (Op.rounds escape 2 1).value [.math (.int 0), text u%"", text u%"a<b<"] = some (text u%"a&lt;b&lt;") :=
  Op.rounds_value (n := 5) (ws := [.math (.int 4), text u%"a&lt;b&lt;"]) (by decide +kernel)

/-- A loop that does something else is another operation. -/
example : Op.rounds escape 2 1 ≠ Op.rounds (.leave [.at 0, .at 1]) 2 1 := by decide

end Example.Round
