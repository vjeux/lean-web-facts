import EcmaEngine.Binary64.Bits
import Facts.JsonText
import Facts.Syntax.Random

/-!
# `json-check`

`lake exe json-check [count] [seed]` makes random texts and compares what `JSON.parse` of Node gives for each with `Facts.Json.read`, to find mistakes in that function. It shows nothing more: that
`JSON.parse` does what `read` says is for a proof to say (spec 027 FR5). `node` has to be there.
-/

namespace JsonCheck

open EcmaEngine Facts.Json Facts.Syntax.Random

/-! ## What a value is, as `parse.js` writes it -/

def hex (width n : Nat) : String := let digits := Nat.toDigits 16 n; String.ofList (List.replicate (width - digits.length) '0' ++ digits)

def plain (us : List Nat) : String := us.foldl (init := "") fun out u => if 0x20 ≤ u && u ≤ 0x7E && u != 0x22 && u != 0x5C then out.push (Char.ofNat u) else out ++ "\\u" ++ hex 4 u

/-- Whether some code units come before others. -/
def before : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then before as bs else a < b

partial def shown : Value → String
  | .null => "null"
  | .bool b => toString b
  | .number x => "#" ++ hex 16 (Binary64.toBits x)
  | .string s => "\"" ++ plain s.units ++ "\""
  | .array vs => "[" ++ ",".intercalate (vs.map shown) ++ "]"
  | .object ps => "{" ++ ",".intercalate ((ps.mergeSort fun a b => before a.1.units b.1.units).map fun (s, v) => "\"" ++ plain s.units ++ "\":" ++ shown v) ++ "}"

/-! ## Random texts -/

def units (s : String) : List Nat := Facts.Source.ofString s

def blanks : Gen (List Nat) := do if (← below 4) == 0 then listOf 1 3 (oneOf [0x20, 0x0A, 0x0D, 0x09]) else return []

def someDigits (least most : Nat) : Gen (List Nat) := listOf least most (return 0x30 + (← below 10))

def someNumber : Gen (List Nat) := do
  let whole ← match ← below 6 with
    | 0 => pure [0x30]
    | 1 => pure ((0x31 + (← below 9)) :: (← someDigits 0 25))
    | _ => pure ((0x31 + (← below 9)) :: (← someDigits 0 4))
  let fraction ← match ← below 4 with
    | 0 => pure (0x2E :: (← someDigits 1 25))
    | 1 => pure (0x2E :: (← someDigits 1 3))
    | _ => pure []
  let exponent ← if (← below 3) == 0 then
      pure ((← oneOf [[0x65], [0x45], [0x65, 0x2B], [0x45, 0x2B], [0x65, 0x2D], [0x45, 0x2D]]) ++ (← match ← below 4 with
        | 0 => someDigits 1 3
        | 1 => return units (← oneOf ["308", "309", "323", "324", "325", "0", "00", "007", "1000000000"])
        | _ => someDigits 1 2))
    else pure []
  let edge ← oneOf ["9007199254740993", "4.9406564584124654e-324", "2.4703282292062327e-324", "2.4703282292062328e-324", "1.7976931348623157e308", "1.7976931348623158e308", "1.7976931348623159e308",
    "2.2250738585072014e-308", "0.1", "1e23", "123456789012345680000", "5e-324", "0e5", "0.0e-400"]
  let sign ← if (← below 3) == 0 then pure [0x2D] else pure []
  return sign ++ (← if (← below 8) == 0 then pure (units edge) else pure (whole ++ fraction ++ exponent))

def someUnit : Gen (List Nat) := do
  match ← below 12 with
  | 0 => return 0x5C :: (← oneOf ["\"", "\\", "/", "b", "f", "n", "r", "t"] >>= fun s => return units s)
  | 1 => return units "\\u" ++ (← listOf 4 4 (return (← oneOf (units "0123456789abcdefABCDEF"))))
  | 2 => return units "\\u" ++ units (← oneOf ["d83d", "DE00", "0000", "0022", "005c", "2028", "ffff"])
  | 3 => return [← oneOf [0xD83D, 0xDE00, 0x7F, 0x2028, 0xFEFF, 0xFFFF, 0xE9]]
  | 4 => return [← below 0x10000]
  | _ => return [0x23 + (← below 0x39)]

def someString : Gen (List Nat) := return 0x22 :: (← listOf 0 5 someUnit).flatten ++ [0x22]

def someName : Gen (List Nat) := do
  if (← below 3) == 0 then someString else return units (← oneOf ["\"a\"", "\"b\"", "\"__proto__\"", "\"0\"", "\"10\"", "\"2\"", "\"\"", "\"\\u0061\"", "\"toString\"", "\"length\"", "\"4294967295\"", "\"01\""])

partial def someValue (depth : Nat) : Gen (List Nat) := do
  let joined (parts : List (List Nat)) : List Nat := ([0x2C] : List Nat).intercalate parts
  if depth == 0 then
    match ← below 6 with
    | 0 => return units (← oneOf ["null", "true", "false"])
    | 1 | 2 => return ← someString
    | _ => return ← someNumber
  match ← below 7 with
  | 0 | 1 => someValue 0
  | 2 | 3 | 4 =>
    let members ← listOf 0 4 do return (← blanks) ++ (← someName) ++ (← blanks) ++ [0x3A] ++ (← blanks) ++ (← someValue (depth - 1)) ++ (← blanks)
    return [0x7B] ++ joined members ++ (← blanks) ++ [0x7D]
  | _ =>
    let elements ← listOf 0 4 do return (← blanks) ++ (← someValue (depth - 1)) ++ (← blanks)
    return [0x5B] ++ joined elements ++ (← blanks) ++ [0x5D]

/-- A text with a mistake in it, most of the time: something is missing, or too much, or another one. -/
def spoiled (us : List Nat) : Gen (List Nat) := do
  let i ← below (us.length + 1)
  let other : Gen Nat := do if ← flag then oneOf (units "{}[]\",:\\.-+eE0123456789utfn/ ") else oneOf [0x00, 0x0B, 0xA0, 0xFEFF, 0x27, 0x0A, 0x1F, 0x85]
  match ← below 4 with
  | 0 => return us.take i ++ us.drop (i + 1)
  | 1 => return us.take i
  | 2 => return us.take i ++ [← other] ++ us.drop (i + 1)
  | _ => return us.take i ++ [← other] ++ us.drop i

def someText (i : Nat) : Gen (List Nat) := do
  let us := (← blanks) ++ (← someValue (i % 4)) ++ (← blanks)
  if (← below 3) == 0 then spoiled us else return us

/-! ## The comparison -/

def check (count seed : Nat) : IO UInt32 := do
  let texts := ((List.range count).mapM someText : Gen (List (List Nat))).run (UInt64.ofNat (2 * seed + 1)) |>.1
  let node ← IO.Process.spawn { cmd := "node", args := #["tests/json/parse.js"], stdin := .piped, stdout := .piped }
  let (input, node) ← node.takeStdin
  let output ← IO.asTask node.stdout.readToEnd
  input.putStr ("\n".intercalate (texts.map fun us => "\"" ++ plain us ++ "\"") ++ "\n")
  input.flush
  drop input
  let lines := (← IO.ofExcept (← IO.wait output)).splitOn "\n"
  let code ← node.wait
  let said := texts.map fun us => match read us with
    | some v => shown v
    | none => "none"
  let wrong := ((texts.zip (said.zip lines)).filter fun (_, a, b) => a != b).mergeSort fun a b => a.1.length ≤ b.1.length
  for (us, a, b) in wrong.take 5 do IO.println s!"{plain us}\n  JSON.parse: {b}\n  read:       {a}"
  IO.println s!"{texts.length - wrong.length} of {texts.length} texts are the same, and {(said.filter (· == "none")).length} are no JSON"
  return if wrong.isEmpty && code == 0 && lines.length == texts.length + 1 then 0 else 1
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

end JsonCheck

def main (args : List String) : IO UInt32 := do
  match args.mapM String.toNat? with
  | some ns => JsonCheck.check (ns[0]?.getD 20000) (ns[1]?.getD 1)
  | none => IO.eprintln "usage: json-check [count] [seed]"; return 2
