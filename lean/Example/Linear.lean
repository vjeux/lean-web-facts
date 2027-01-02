import EcmaEngine.KernelProgram
import Facts.Cases
import Facts.Linear

/-!
Facts between the values of a loop (spec 028 FR3). React's function that escapes a text reads it from a place `index` on, and keeps the place `last` behind the last code
unit that it has replaced. At the beginning of each round `last` is not behind `index`, and the new text has 6 code units at most for each one that was read. From that
follows that both are so again after a round. That the new text has 5 code units at most for each one doesn't follow, since `&quot;` has 6.
-/

namespace Example.Linear

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := EcmaEngine.model .v8

instance : DecidableEq (Value Js) := inferInstanceAs (DecidableEq (Val EcmaEngine.sorts))

/-- The text, the two places, and the new text until now. -/
def text : Value Js := .sym 1
def index : Value Js := mark 2
def last : Value Js := mark 3
def html : Value Js := .sym 4

/-- What is known of them one by one, and with these terms: how long the text is, the next place, and the new text with `&quot;` behind it. -/
def atRound : Knowledge Js.toSorts :=
  let K : Knowledge Js.toSorts := { Knowledge.nothing with
    shape := fun r => if (r : Nat) = 1 then some (.string 1000) else if (r : Nat) = 4 then some (.string 100000) else none
    marks := fun r => if r = 2 ∨ r = 3 then .integer (some 0) (some 1000) else .unused }
  let K := K.also ⟨5, .length, [text], .integer (some 0) (some 1000)⟩
  let K := K.also ⟨6, .sum, [index, .math (.int 1)], .integer (some 1) (some 1001)⟩
  K.also ⟨7, .concat, [html, .str (Js.strLit u%"&quot;")], .string 100006⟩

/-- A fact: so many times the first size is not less than the second one. -/
def over (c : Int) (v w : Value Js) : Linear Js.toSorts := ⟨0, [(c, v), (-1, w)]⟩

/-- What holds at the beginning of each round. -/
def facts : List (Linear Js.toSorts) := [over 1 index last, over 6 last html]

-- After a round that replaces a code unit, both places are the next one, and the new text has 6 code units more.
#guard atRound.proves facts [] [] (over 1 (mark 6) (mark 6))
#guard atRound.proves facts [] [(6, .fact 0), (1, .fact 1)] (over 6 (mark 6) (.sym 7))

-- After one that goes on, only the index is the next one.
#guard atRound.proves facts [] [(1, .fact 0)] (over 1 (mark 6) last)

-- With 5 it would be wrong, and these reasons don't say it.
#guard !atRound.proves facts [] [(5, .fact 0), (1, .fact 1)] (over 5 (mark 6) (.sym 7))

-- Nor is there a reason for what isn't known: that the last place is not behind the index, when nobody says so.
#guard !atRound.proves [] [index, last] [(1, .above 0), (1, .below 1)] (over 1 index last)

-- The length of the text is that of the term for it, and no text has less than 0 code units.
#guard atRound.proves [] [] [] (over 1 text (mark 5))
#guard atRound.proves [] [text] [(1, .above 0)] (.of text)

/-! No text of a Number has a character that HTML would read. So the first of `"&'<>` is at the text's end, and a page that shows a number has nothing to escape. -/

/-- The characters `"`, `&`, `'`, `<` and `>`, and the digits. -/
def markup : Chars := [34, 35, 38, 40, 60, 61, 62, 63]
def digits : Chars := [48, 58]

/-- A Number of which nothing else is known, its text, and the place of the first of these characters in it. -/
def withPlace (A : Chars) : Knowledge Js.toSorts :=
  let K : Knowledge Js.toSorts := { Knowledge.nothing with shape := fun r => if (r : Nat) = 1 then some .number else none }
  let K := K.also ⟨2, .text, [.sym 1], .string 100⟩
  K.also ⟨3, .first A, [.sym 2], .integer (some 0) (some 100)⟩

#guard (withPlace markup).proves [] [mark 3] [(1, .unfound 0)] (over 1 (mark 3) (.sym 2))

-- A digit can be there, so nobody knows where the first one is.
#guard !(withPlace digits).proves [] [mark 3] [(1, .unfound 0)] (over 1 (mark 3) (.sym 2))

end Example.Linear
