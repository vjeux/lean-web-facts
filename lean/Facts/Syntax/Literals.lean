import EcmaEngine.Binary64.Bits
import EcmaEngine.Binary64.Digits
import EcmaEngine.Unicode.Identifiers
import Facts.Syntax.Tree

/-!
# Literals

What a literal of the source says, and the shortest one that says the same (spec 050 FR5).
-/

namespace Facts.Syntax

/-! ## Reading -/

def hexValue (c : Nat) : Option Nat :=
  if 0x30 ≤ c && c ≤ 0x39 then some (c - 0x30)
  else if 0x41 ≤ c && c ≤ 0x46 then some (c - 0x37)
  else if 0x61 ≤ c && c ≤ 0x66 then some (c - 0x57)
  else none

def isOctal (c : Nat) : Bool := 0x30 ≤ c && c ≤ 0x37

def isLineEnd (c : Nat) : Bool := c == 0x0A || c == 0x0D || c == 0x2028 || c == 0x2029

/-- A number in some digits. -/
def digitsIn (radix : Nat) (us : List Nat) : Option Nat :=
  us.foldlM (fun n c => (hexValue c).bind fun d => if d < radix then some (n * radix + d) else none) 0

/-- The code units of a code point. -/
def unitsOfPoint (c : Nat) : Units :=
  if c < 0x10000 then [c] else [0xD800 + (c - 0x10000) / 0x400, 0xDC00 + (c - 0x10000) % 0x400]

/-- What stands between the braces of `\u{…}`, and what comes after. -/
def braced : List Nat → (digits : List Nat) → Option (Nat × List Nat)
  | [], _ => none
  | 0x7D :: rest, ds => (digitsIn 16 ds.reverse).map (·, rest)
  | c :: rest, ds => braced rest (c :: ds)

/-- What is left after `\u{…}` is shorter than the text that had the braces. -/
theorem braced_shorter : ∀ (us ds : List Nat) {c : Nat} {rest : List Nat}, braced us ds = some (c, rest) → rest.length < us.length
  | [], _, _, _, h => by cases h
  | d :: us, ds, c, rest, h => by
    by_cases hd : d = 0x7D
    · rw [hd] at h
      cases hdig : digitsIn 16 ds.reverse with
      | none =>
        simp [braced, hdig] at h
      | some n =>
        simp [braced, hdig] at h
        obtain ⟨_, rfl⟩ := h
        exact Nat.lt_succ_self _
    · have h' : braced us (d :: ds) = some (c, rest) := by simpa [braced, hd] using h
      exact Nat.lt_succ_of_lt (braced_shorter us (d :: ds) h')

/-- The value of a text with escapes (§12.9.4.2). In a template the octal ones are errors (§12.9.6). `fuel` is at least the length of what is left. -/
def unescaped (inTemplate : Bool) (us : List Nat) : Option Units :=
  go inTemplate us.length us #[]
where
  go (inTemplate : Bool) : Nat → List Nat → Array Nat → Option Units
    | _, [], out => some out.toList
    | 0, _ :: _, _ => none
    | fuel + 1, c :: rest, out =>
      if c != 0x5C then go inTemplate fuel rest (out.push c)
      else match rest with
      | [] => none
      | 0x0D :: 0x0A :: rest => go inTemplate fuel rest out
      | 0x75 :: rest₀ =>
        match rest₀ with
        | [] => none
        | a :: rest₁ =>
          if a == 0x7B then
            match braced rest₁ [] with
            | none => none
            | some (n, rest) => if n > 0x10FFFF then none else go inTemplate fuel rest (out ++ (unitsOfPoint n).toArray)
          else match rest₁ with
            | b :: c :: d :: rest => (digitsIn 16 [a, b, c, d]).bind fun n => go inTemplate fuel rest (out.push n)
            | _ => none
      | 0x78 :: a :: b :: rest => (digitsIn 16 [a, b]).bind fun n => go inTemplate fuel rest (out.push n)
      | 0x78 :: _ => none
      | c :: rest =>
        if isLineEnd c then go inTemplate fuel rest out
        else if isOctal c then
          let next := rest.head?.getD 0
          if c == 0x30 && !(0x30 ≤ next && next ≤ 0x39) then go inTemplate fuel rest (out.push 0)
          else if inTemplate then none
          else match rest with
            | a :: b :: rest' =>
              if isOctal a then
                if c ≤ 0x33 && isOctal b then go inTemplate fuel rest' (out.push ((c - 0x30) * 64 + (a - 0x30) * 8 + (b - 0x30)))
                else go inTemplate fuel (b :: rest') (out.push ((c - 0x30) * 8 + (a - 0x30)))
              else go inTemplate fuel rest (out.push (c - 0x30))
            | [a] => if isOctal a then go inTemplate fuel [] (out.push ((c - 0x30) * 8 + (a - 0x30))) else go inTemplate fuel rest (out.push (c - 0x30))
            | [] => go inTemplate fuel [] (out.push (c - 0x30))
        else if inTemplate && (c == 0x38 || c == 0x39) then none
        else go inTemplate fuel rest (out.push (match c with | 0x62 => 8 | 0x74 => 9 | 0x6E => 10 | 0x76 => 11 | 0x66 => 12 | 0x72 => 13 | c => c))

/-- The raw text of a part of a template: line ends are all alike in it (§12.9.6.1). -/
def rawText : List Nat → Units
  | 0x0D :: 0x0A :: rest => 0x0A :: rawText rest
  | 0x0D :: rest => 0x0A :: rawText rest
  | c :: rest => c :: rawText rest
  | [] => []

/-- The Number that is the closest to `m * 10 ^ e`. -/
def floatOf (m : Nat) (e : Int) : Float :=
  if m == 0 || e < -2000 then 0
  else if e > 400 then 1.0 / 0.0
  else
    let q : Rat := if e < 0 then mkRat m (10 ^ (-e).toNat) else (m * 10 ^ e.toNat : Nat)
    .ofBits (EcmaEngine.Binary64.ofRat q).toBits.toUInt64

/-- What a numeric literal says (§12.9.3.3). One that is too large is a division by zero. -/
def numberOf (text : List Nat) : Option Expr := do
  let us := text.filter (· != 0x5F)
  let isBig := us.getLast? == some 0x6E
  let us := if isBig then us.dropLast else us
  let whole (n : Nat) : Expr := if isBig then .big n else finite (floatOf n 0)
  match us with
  | 0x30 :: c :: rest =>
    if c == 0x78 || c == 0x58 then return whole (← digitsIn 16 rest)
    if c == 0x6F || c == 0x4F then return whole (← digitsIn 8 rest)
    if c == 0x62 || c == 0x42 then return whole (← digitsIn 2 rest)
    if us.all isOctal then return whole (← digitsIn 8 us)
    decimal isBig us
  | _ => decimal isBig us
where
  finite (x : Float) : Expr := if x.isFinite then .num x else .binary .div (.num 1) (.num 0)
  decimal (isBig : Bool) (us : List Nat) : Option Expr := do
    let isExponent (c : Nat) := c == 0x65 || c == 0x45
    let mantissa := us.takeWhile (!isExponent ·)
    let exponent ← match (us.dropWhile (!isExponent ·)).drop 1 with
      | [] => some 0
      | 0x2D :: ds => (digitsIn 10 ds).map fun n => -(n : Int)
      | 0x2B :: ds => (digitsIn 10 ds).map Int.ofNat
      | ds => (digitsIn 10 ds).map Int.ofNat
    let before := mantissa.takeWhile (· != 0x2E)
    let after := (mantissa.dropWhile (· != 0x2E)).drop 1
    let m ← digitsIn 10 (before ++ after)
    return if isBig then .big m else finite (floatOf m (exponent - after.length))

/-- A name without its escapes. -/
def nameOf (us : List Nat) : Option String := (if us.contains 0x5C then unescaped false us else some us).map Source.toText

/-! ## Printing -/

def decimalText (n : Nat) : Units := (toString n).toList.map Char.toNat

def hexText (n : Nat) : Units := (Nat.toDigits 16 n).map Char.toNat

def shortest (first : Units) (others : List Units) : Units := others.foldl (fun a b => if b.length < a.length then b else a) first

/-- The shortest literal of a finite Number that isn't negative. -/
def numberText (x : Float) : Units :=
  if x == 0 then [0x30] else
  let (n, k, s) := EcmaEngine.Binary64.digits (.ofBits x.toBits.toNat) 10
  let ds := decimalText s
  let zeros (i : Int) : Units := .replicate i.toNat 0x30
  let withExponent := ds ++ [0x65] ++ (if n < k then 0x2D :: decimalText (k - n).toNat else decimalText (n - k).toNat)
  if n ≥ k then
    let hex := if n ≥ 12 then [[0x30, 0x78] ++ hexText (s * 10 ^ (n - k).toNat)] else []
    shortest (ds ++ zeros (n - k)) ((if n > k then [withExponent] else []) ++ hex)
  else if n > 0 then shortest (ds.take n.toNat ++ [0x2E] ++ ds.drop n.toNat) [withExponent]
  else shortest ([0x2E] ++ zeros (-n) ++ ds) [withExponent]

/-- Number::toString (§6.1.6.1.20), for the names that are written as numbers. -/
def numberName (x : Float) : String :=
  if x.isNaN then "NaN" else if x == 0 then "0" else if x < 0 then "-" ++ positive (-x) else positive x
where
  positive (x : Float) : String :=
    if x.isInf then "Infinity" else
    let (n, k, s) := EcmaEngine.Binary64.digits (.ofBits x.toBits.toNat) 10
    let ds := (toString s).toList
    let zeros (i : Int) : List Char := .replicate i.toNat '0'
    .ofList <|
      if (k : Int) ≤ n && n ≤ 21 then ds ++ zeros (n - k)
      else if 0 < n && n ≤ 21 then ds.take n.toNat ++ '.' :: ds.drop n.toNat
      else if -6 < n && n ≤ 0 then '0' :: '.' :: zeros (-n) ++ ds
      else ds.take 1 ++ (if k == 1 then [] else '.' :: ds.drop 1) ++ 'e' :: (if n - 1 < 0 then s!"-{1 - n}" else s!"+{n - 1}").toList

/-- A text between the quotes `q`, with the fewest escapes. Between back quotes a line end stands for itself. -/
def quotedBy (q : Nat) (us : Units) : Units :=
  let hex (n : Nat) : Nat := if n < 10 then 0x30 + n else 0x57 + n
  let rec go (before : Nat) : List Nat → List Nat
    | [] => [q]
    | u :: us =>
      let next := us.head?.getD 0
      (if u == q || u == 0x5C then [0x5C, u]
       else if u == 0x0A then (if q == 0x60 then [u] else [0x5C, 0x6E])
       else if u == 0x0D then [0x5C, 0x72]
       else if u == 0 then (if 0x30 ≤ next && next ≤ 0x39 then [0x5C, 0x78, 0x30, 0x30] else [0x5C, 0x30])
       else if q == 0x60 && u == 0x24 && next == 0x7B then [0x5C, u]
       -- `</script` would end a script that stands in a page.
       else if u == 0x2F && before == 0x3C && ((us.take 6).map fun c => if c < 0x60 then c + 0x20 else c) == [0x73, 0x63, 0x72, 0x69, 0x70, 0x74] then [0x5C, u]
       else if (0xD800 ≤ u && u ≤ 0xDBFF && !(0xDC00 ≤ next && next ≤ 0xDFFF)) || (0xDC00 ≤ u && u ≤ 0xDFFF && !(0xD800 ≤ before && before ≤ 0xDBFF)) || u == 0xFEFF then
         [0x5C, 0x75, hex (u / 4096), hex (u / 256 % 16), hex (u / 16 % 16), hex (u % 16)]
       else [u]) ++ go u us
  q :: go 0 us

/-- The shortest literal of a String. Not everywhere can that be a template. -/
def stringText (us : Units) (canBeTemplate : Bool) : Units :=
  shortest (quotedBy 0x22 us) (quotedBy 0x27 us :: if canBeTemplate then [quotedBy 0x60 us] else [])

/-- Whether a text is an |IdentifierName|. -/
def isIdentifier (x : String) : Bool :=
  let isStart (c : Char) := c.isAlpha || c == '$' || c == '_' || (c.toNat ≥ 0x80 && EcmaEngine.Unicode.idStart c.toNat)
  let isPart (c : Char) := isStart c || c.isDigit || (c.toNat ≥ 0x80 && (EcmaEngine.Unicode.idContinue c.toNat || c.toNat == 0x200C || c.toNat == 0x200D))
  match x.toList with
  | [] => false
  | c :: cs => isStart c && cs.all isPart

/-- The name of a property in an object or a class, as a literal: an identifier, a number that is printed as this name, or a String. -/
def keyText (x : String) : Units :=
  if isIdentifier x then Source.ofString x
  else
    let us := Source.ofString x
    let isNumber := us.all (fun c => 0x30 ≤ c && c ≤ 0x39) && !us.isEmpty && us.length ≤ 15 && (us == [0x30] || us.head? != some 0x30)
    if isNumber then numberText (floatOf ((digitsIn 10 us).getD 0) 0) else stringText us false

end Facts.Syntax
