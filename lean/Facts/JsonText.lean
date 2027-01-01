import EcmaEngine.Model
import Facts.Json

/-!
# What a text is as JSON

`read` says which JSON value some code units are, or that they are none. It's what `JSON.parse` gives for a text without a reviver (§25.5.2), as a plain function: nothing here knows of a machine or of
JavaScript's objects. So a program in another language can be proved to read the same value, and that `JSON.parse` does is one theorem for all pages (spec 027 FR5).

The grammar is that of ECMA-404. A Number is the one that is closest to what its digits say (§7.1.4.1.3). An object has each name once: where a text has it twice, the last value stands at the place of
the first one. `"__proto__"` is a name like any other. A `\ud800` that no other half follows stays what it is.

`lake exe json-check` holds `read` against `JSON.parse` of Node with random texts, to find mistakes in it before anything is proved.
-/

namespace Facts.Json

open Ecma Ecma.Machine EcmaEngine EcmaEngine.Pairs

/-- The code units of a text that aren't read yet. -/
abbrev Rest := List Nat

/-- Whether a code unit is one of the four that can stand between two parts of a JSON text. -/
def isBlank (u : Nat) : Bool := u == 0x20 || u == 0x0A || u == 0x0D || u == 0x09

def skipBlanks : Rest → Rest
  | [] => []
  | u :: us => if isBlank u then skipBlanks us else u :: us

theorem skipBlanks_le : ∀ us : Rest, (skipBlanks us).length ≤ us.length
  | [] => Nat.le_refl _
  | u :: us => by
    unfold skipBlanks
    split
    · exact Nat.le_succ_of_le (skipBlanks_le us)
    · exact Nat.le_refl _

/-! ## Numbers -/

/-- The digits at the beginning, each as its value, and what comes behind them. -/
def digits : Rest → List Nat × Rest
  | [] => ([], [])
  | u :: us => if 0x30 ≤ u && u ≤ 0x39 then let (ds, rest) := digits us; ((u - 0x30) :: ds, rest) else ([], u :: us)

theorem digits_length : ∀ us : Rest, (digits us).1.length + (digits us).2.length = us.length
  | [] => rfl
  | u :: us => by
    have ih := digits_length us
    unfold digits
    split
    · simp only [List.length_cons]; omega
    · simp

/-- The number that some digits spell. -/
def spelled (ds : List Nat) : Nat := ds.foldl (fun n d => 10 * n + d) 0

/-- A digit, or more without a 0 in front. -/
def whole (us : Rest) : Option (List Nat × Rest) :=
  match digits us with
  | ([], _) => none
  | (0 :: _ :: _, _) => none
  | (ds, rest) => some (ds, rest)

/-- The digits behind a point, if there is one. -/
def fraction : Rest → Option (List Nat × Rest)
  | 0x2E :: us => match digits us with
    | ([], _) => none
    | (ds, rest) => some (ds, rest)
  | us => some ([], us)

/-- An exponent, if there is one. -/
def exponent : Rest → Option (Int × Rest)
  | u :: us => if u == 0x65 || u == 0x45 then
      let (isNegative, us) := match us with
        | 0x2D :: us => (true, us)
        | 0x2B :: us => (false, us)
        | us => (false, us)
      match digits us with
      | ([], _) => none
      | (ds, rest) => some (if isNegative then -(spelled ds : Int) else spelled ds, rest)
    else some (0, u :: us)
  | [] => some (0, [])

/-- The Number for some digits, with so many of them behind the point, and an exponent. -/
def numberOf (isNegative : Bool) (n places : Nat) (e : Int) : sorts.Number :=
  let x := if n = 0 then Binary64.ofMath (.int 0) else Prim.numOfDecimal (M := EcmaEngine.model .v8) n (e - places)
  if isNegative then Binary64.neg x else x

/-- A Number behind its sign. -/
def readNumber (isNegative : Bool) (us : Rest) : Option (sorts.Number × Rest) := do
  let (ds, us) ← whole us
  let (fs, us) ← fraction us
  let (e, us) ← exponent us
  return (numberOf isNegative (spelled (ds ++ fs)) fs.length e, us)

/-! ## Strings -/

def hexOf (u : Nat) : Option Nat :=
  if 0x30 ≤ u && u ≤ 0x39 then some (u - 0x30) else if 0x41 ≤ u && u ≤ 0x46 then some (u - 0x37) else if 0x61 ≤ u && u ≤ 0x66 then some (u - 0x57) else none

/-- What stands for a code unit behind a backslash, but for `u`. -/
def escapeOf : Nat → Option Nat
  | 0x22 => some 0x22
  | 0x5C => some 0x5C
  | 0x2F => some 0x2F
  | 0x62 => some 0x08
  | 0x66 => some 0x0C
  | 0x6E => some 0x0A
  | 0x72 => some 0x0D
  | 0x74 => some 0x09
  | _ => none

/-- The code units of a String behind its first quote, and what comes behind its last one. -/
def readString : Rest → Option (List Nat × Rest)
  | [] => none
  | 0x22 :: us => some ([], us)
  | 0x5C :: 0x75 :: a :: b :: c :: d :: us => match hexOf a, hexOf b, hexOf c, hexOf d with
    | some a, some b, some c, some d => (readString us).map fun (s, rest) => ((((a * 16 + b) * 16 + c) * 16 + d) :: s, rest)
    | _, _, _, _ => none
  | 0x5C :: u :: us => match escapeOf u with
    | some v => (readString us).map fun (s, rest) => (v :: s, rest)
    | none => none
  | u :: us => if u < 0x20 || u == 0x5C then none else (readString us).map fun (s, rest) => (u :: s, rest)

/-! ## Values -/

/-- What comes behind this word. -/
def behind : List Nat → Rest → Option Rest
  | [], us => some us
  | _ :: _, [] => none
  | w :: ws, u :: us => if w = u then behind ws us else none

mutual
/-- A value without blanks before it, and what comes behind it. The first argument is how much there is left to do at most; a text is never longer than that. -/
def readValue : Nat → Rest → Option (Value × Rest)
  | 0, _ => none
  | n + 1, us => match us with
    | 0x22 :: us => (readString us).map fun (s, rest) => (.string (Text.ofUnits s), rest)
    | 0x7B :: us => match skipBlanks us with
      | 0x7D :: us => some (.object [], us)
      | us => (readMembers n us).map fun (ps, rest) => (.object (ps.foldl (fun ps p => write Hashed.same p.1 p.2 ps) []), rest)
    | 0x5B :: us => match skipBlanks us with
      | 0x5D :: us => some (.array [], us)
      | us => (readElements n us).map fun (vs, rest) => (.array vs, rest)
    | 0x74 :: us => (behind [0x72, 0x75, 0x65] us).map (.bool true, ·)
    | 0x66 :: us => (behind [0x61, 0x6C, 0x73, 0x65] us).map (.bool false, ·)
    | 0x6E :: us => (behind [0x75, 0x6C, 0x6C] us).map (.null, ·)
    | 0x2D :: us => (readNumber true us).map fun (x, rest) => (.number x, rest)
    | us => (readNumber false us).map fun (x, rest) => (.number x, rest)
/-- The elements of an array up to its end, one at least, and what comes behind it. No blank comes first. -/
def readElements : Nat → Rest → Option (List Value × Rest)
  | 0, _ => none
  | n + 1, us => do
    let (v, us) ← readValue n us
    match skipBlanks us with
    | 0x2C :: us => do
      let (vs, rest) ← readElements n (skipBlanks us)
      return (v :: vs, rest)
    | 0x5D :: us => return ([v], us)
    | _ => none
/-- The members of an object up to its end, one at least, in the order of the text, and what comes behind it. No blank comes first. -/
def readMembers : Nat → Rest → Option (List (Text × Value) × Rest)
  | 0, _ => none
  | n + 1, us => match us with
    | 0x22 :: us => do
      let (name, us) ← readString us
      match skipBlanks us with
      | 0x3A :: us => do
        let (v, us) ← readValue n (skipBlanks us)
        match skipBlanks us with
        | 0x2C :: us => do
          let (ps, rest) ← readMembers n (skipBlanks us)
          return ((Text.ofUnits name, v) :: ps, rest)
        | 0x7D :: us => return ([(Text.ofUnits name, v)], us)
        | _ => none
      | _ => none
    | _ => none
end

/-- The JSON value that some code units are, or none. -/
def read (us : List Nat) : Option Value :=
  match readValue (us.length + 1) (skipBlanks us) with
  | some (v, rest) => if (skipBlanks rest).isEmpty then some v else none
  | none => none

end Facts.Json
