import Facts.Syntax.LiteralsProof

/-!
What stands between the quotes of a String literal, and of a template without expressions: the String that `quotedBy` printed. A statement that the quotes themselves are that
String, or that `n` without a backslash is a line feed, could not be proved (spec 050 FR5).
-/

namespace Example.Literals

open Facts.Syntax

/-- The text between the quotes of a printed String. -/
def body (q : Nat) (us : Units) : Units := ((quotedBy q us).drop 1).dropLast

#guard unescaped false (body 0x22 [0x61]) == some [0x61]
#guard unescaped false (body 0x27 [0x61, 0x27]) == some [0x61, 0x27]
#guard unescaped false (body 0x22 [0x61, 0x22, 0x5C, 0x0A]) == some [0x61, 0x22, 0x5C, 0x0A]
#guard unescaped false (body 0x22 [0x00, 0x31]) == some [0x00, 0x31]
#guard unescaped false (body 0x22 [0xD800]) == some [0xD800]
#guard unescaped false (body 0x22 [0xFEFF]) == some [0xFEFF]
#guard unescaped false (body 0x22 [0x3C, 0x2F, 0x73, 0x63, 0x72, 0x69, 0x70, 0x74]) ==
  some [0x3C, 0x2F, 0x73, 0x63, 0x72, 0x69, 0x70, 0x74]
#guard unescaped true (rawText (body 0x60 [0x61, 0x0A, 0x0D, 0x24, 0x7B])) == some [0x61, 0x0A, 0x0D, 0x24, 0x7B]

-- A wrong statement: the quotes are not the String, and `n` is not a line feed.
#guard unescaped false (quotedBy 0x22 [0x61]) != some [0x61]
#guard unescaped false [0x6E] != some [0x0A]

end Example.Literals
