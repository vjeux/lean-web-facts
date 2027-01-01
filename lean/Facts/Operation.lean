import Ecma.Machine.Step

/-!
# What is computed of unknowns

The operations whose result can stay unknown: the sum of some number and 1 is some number, too, and two runs that add the same have the same one. `Op.value` says what
each gives for values that are known (spec 025 FR4). Some are conditions, such as whether that number is less than 10: they give a Boolean, and a run with unknowns is
done once for each answer (`Facts.Cases`, spec 025 FR6).
-/

namespace Facts

open Ecma Ecma.Machine

/-- The operations on two Numbers as 32 bits (§6.1.6.1.9 to §6.1.6.1.19): &, ^, |, <<, >> and >>>. -/
inductive Bits where
  | and | xor | or | left | right | rightZero
deriving DecidableEq, Repr

/-- The functions of Math that give an integer (§21.3.2.10, §21.3.2.16, §21.3.2.28, §21.3.2.35): the least one that is not less, the greatest one that is not greater, the
closest one, and what is left without the fraction. -/
inductive Rounding where
  | ceil | floor | round | trunc
deriving DecidableEq, Repr

/-- Where white space is taken away from a String (§22.1.3.32.1): where it begins, where it ends, or at both ends. -/
inductive Side where
  | start | stop | both
deriving DecidableEq, Repr

mutual
/-- An operation on values of the language, or on integers that are mathematical values. -/
inductive Op where
  /-- Number::add (§6.1.6.1.7), or the sum of two integers -/
  | sum
  /-- a Number (§6.1.6.1.1) or an integer with the other sign -/
  | minus
  /-- the product of two Numbers (§6.1.6.1.4) or of two integers -/
  | product
  /-- the quotient of two Numbers (§6.1.6.1.5) -/
  | quotient
  /-- what is left of a Number after a division (§6.1.6.1.6) -/
  | remainder
  /-- the operations on two Numbers as 32 bits (§6.1.6.1.9 to §6.1.6.1.19) -/
  | bits (op : Bits)
  /-- the 32 bits of a Number, each turned into the other one (§6.1.6.1.2) -/
  | bitNot
  /-- an integer that is close to a Number -/
  | rounded (how : Rounding)
  /-- a Number without its sign (§21.3.2.1) -/
  | magnitude
  /-- the square root of a Number (§21.3.2.32) -/
  | root
  /-- the text of a Number (§6.1.6.1.20) with the radix 10 -/
  | text
  /-- the concatenation of some Strings (§6.1.4) -/
  | concat
  /-- how many code units a String has, which is an integer -/
  | length
  /-- what is in a String from one place up to another one (§6.1.4, substring). The places are integers -/
  | part
  /-- the numeric value of the code unit at a place of a String, which is an integer. Where none is, it counts as 0 -/
  | unit
  /-- the place of the first code unit of a String that is in a set of characters, or how many it has when none is. It's an integer -/
  | first (set : Chars)
  /-- 𝔽(_x_) of an integer (§6.1.6.1) -/
  | toNumber
  /-- ℝ(_x_) of a Number (§5.2.6) -/
  | toMath
  /-- a String without the white space at an end, or at both -/
  | trim (side : Side)
  /-- whether a Number is *NaN* -/
  | isNaN
  /-- whether a Number is an integral one (§6.1.6.1) -/
  | isWhole
  /-- whether a Number is less than another one (§6.1.6.1.12), and not when one of them is *NaN*; whether an integer is less than another one; or whether a String comes
  before another one (§7.2.12) -/
  | less
  /-- whether two Numbers or two Strings are the same, for one of the operations of §7.2 that say it -/
  | same (how : Sameness)
  /-- ToBoolean (§7.1.2) -/
  | truth
  /-- what a loop leaves at a place, when it begins with the first `vars` of the arguments. The others are the same in every round -/
  | rounds (round : Round) (vars i : Nat)
/-- What a round of a loop works with: one of the values that it has, a text or a number that is always the same, or what an operation gives for some of these. The values
are those that the round begins with, and then those that are the same in every round, by their places. So two loops that do the same are equal, whatever their variables
are called, in which order they compute, and what else they compute on the way. -/
inductive Atom where
  | at (i : Nat)
  | text (units : List Nat)
  /-- an integer that is a mathematical value -/
  | int (n : Int)
  /-- the Number of an integer -/
  | num (n : Int)
  | bool (b : Bool)
  | app (op : Op) (args : Atoms)
/-- Some of them, one after the other. -/
inductive Atoms where
  | nil
  | cons (a : Atom) (as : Atoms)
/-- One round of a loop: which questions are asked, until it leaves the loop or the next round begins, with these values. -/
inductive Round where
  | leave (to : Atoms)
  | again (to : Atoms)
  | ask (op : Op) (args : Atoms) (yes no : Round)
end

deriving instance DecidableEq for Op, Atom, Atoms, Round
deriving instance Repr for Op, Atom, Atoms, Round

def Atoms.of : List Atom → Atoms
  | [] => .nil
  | a :: as => .cons a (.of as)
instance : Inhabited Op := ⟨.sum⟩
instance : Inhabited Round := ⟨.leave .nil⟩

variable {M : Model}

/-- The code units of the text of a Number that isn't negative, by step 5 to 12 of Number::toString: from where the point is, how many digits there are, and the integer
that they make. -/
def digitsText : Int × Nat × Nat → List Nat
  | (n, k, s) =>
    let ds := Prim.digitUnits 10 s
    match decide (-5 ≤ n) && decide (n ≤ 21) with
    | true => match decide (k ≤ n) with
      | true => ds ++ List.replicate (n - k).toNat 0x30
      | false => match decide (0 < n) with
        | true => ds.take n.toNat ++ [0x2E] ++ ds.drop n.toNat
        | false => [0x30, 0x2E] ++ List.replicate (-n).toNat 0x30 ++ ds
    | false =>
      let sign := if n < 0 then 0x2D else 0x2B
      let exponent := Prim.digitUnits 10 (n - 1).natAbs
      match Nat.beq k 1 with
      | true => ds ++ [0x65, sign] ++ exponent
      | false => ds.take 1 ++ [0x2E] ++ ds.drop 1 ++ [0x65, sign] ++ exponent

/-- The code units of the text of a Number (§6.1.6.1.20) with the radix 10. -/
def numberUnits (x : M.Number) : List Nat :=
  let positive (x : M.Number) := match M.numIs x (M.numOf .posInf) with
    | true => (u%"Infinity").units
    | false => digitsText (M.numDigits x 10)
  match M.numIs x M.numNaN, M.numIs x (M.numOf (.int 0)) || M.numIs x M.numNegZero, M.numLt x M.numNegZero with
  | true, _, _ => (u%"NaN").units
  | false, true, _ => (u%"0").units
  | false, false, true => 0x2D :: positive (M.numNeg x)
  | false, false, false => positive x

/-- The Strings among some values, when all are Strings. -/
def strings : List (Value M) → Option (List M.Str)
  | [] => some []
  | .str s :: vs => (strings vs).map (s :: ·)
  | _ => none

/-- Whether some code units come before others (§7.2.12, step 3): by the first that differ, or because there are less of them. -/
def unitsLess : List Nat → List Nat → Bool
  | _, [] => false
  | [], _ :: _ => true
  | u :: us, v :: vs => match Nat.blt u v, Nat.blt v u with
    | true, _ => true
    | false, true => false
    | false, false => unitsLess us vs

/-- How many code units there are before the first one that is in a set. -/
def firstOf (A : Chars) : List Nat → Nat
  | [] => 0
  | u :: us => match A.contains u with
    | true => 0
    | false => firstOf A us + 1

theorem firstOf_le (A : Chars) : ∀ us : List Nat, firstOf A us ≤ us.length
  | [] => Nat.le_refl 0
  | u :: us => by
    unfold firstOf
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (firstOf_le A us)

/-- A rational number without its fraction (§5.2.6, truncate). -/
def truncated (q : Rat) : Int := if q < 0 then -(-q).floor else q.floor

/-- Number::remainder (§6.1.6.1.6) of `n` and `d`. Of finite Numbers that are no zeros it is ℝ(_n_) − ℝ(_d_) × truncate(ℝ(_n_) / ℝ(_d_)), with the sign of _n_ also when
it is 0. -/
def remainderOf (n d : M.Number) : M.Number :=
  match M.numView n, M.numView d with
  | .nan, _ | _, .nan | .posInf, _ | .negInf, _ => M.numNaN
  | _, .posInf | _, .negInf => n
  | v, w => match w.isZero, v.isZero with
    | true, _ => M.numNaN
    | false, true => n
    | false, false =>
      let r := v.value - w.value * truncated (v.value / w.value)
      if r = 0 ∧ v.value < 0 then M.numNegZero else M.numOf (.ofRat r)

/-- A Number without its fraction, and 0 for one that is not finite. -/
def wholePart (x : M.Number) : Int :=
  match M.numMath x with
  | some m => m.truncate.getD 0
  | none => 0

/-- ℝ(ToInt32(_x_)) (§7.1.6) -/
def int32 (x : M.Number) : Int := Prim.signed32 (wholePart x)

/-- ℝ(ToUint32(_x_)) (§7.1.7), which is also the number that the 32 bits of _x_ spell. -/
def bits32 (x : M.Number) : Nat := (Int.emod (wholePart x) 4294967296).toNat

/-- The integer that comes of two Numbers as 32 bits. -/
def Bits.value (op : Bits) (x y : M.Number) : Int :=
  match op with
  | .and => Prim.signed32 (Nat.land (bits32 x) (bits32 y))
  | .xor => Prim.signed32 (Nat.xor (bits32 x) (bits32 y))
  | .or => Prim.signed32 (Nat.lor (bits32 x) (bits32 y))
  | .left => Prim.signed32 (int32 x * (2 ^ (bits32 y % 32) : Nat))
  | .right => Int.fdiv (int32 x) (2 ^ (bits32 y % 32) : Nat)
  | .rightZero => (bits32 x / 2 ^ (bits32 y % 32) : Nat)

/-- The side that an enum of the text means. -/
def sideOf (w : Name) : Side :=
  match Nat.beq w n%"start", Nat.beq w n%"end" with
  | true, _ => .start
  | false, true => .stop
  | false, false => .both

/-- Some code units without the white space that is there. They are read as code points (§22.1.3.32.1). -/
def trimUnits (spaces : Chars) (side : Side) (us : List Nat) : List Nat :=
  let cs := Prim.codePointsOf us
  Prim.encode (match side with
    | .start => Prim.trimStart spaces cs
    | .stop => (Prim.trimStart spaces cs.reverse).reverse
    | .both => (Prim.trimStart spaces (Prim.trimStart spaces cs).reverse).reverse)

/-- A String without the white space at an end, or at both. -/
def trimmed (side : Side) (s : M.Str) : M.Str := M.strOfUnits (trimUnits M.unicode.spaceSeparators side (M.strUnits s))

/-- The integer that is close to a rational number. -/
def Rounding.of : Rounding → Rat → Int
  | .ceil, q => q.ceil
  | .floor, q => q.floor
  | .round, q => (q + mkRat 1 2).floor
  | .trunc, q => truncated q

/-- What the functions of Math give for a Number. A result of 0 keeps the sign of the Number. -/
def roundedOf (how : Rounding) (x : M.Number) : M.Number :=
  match M.numView x with
  | .real q => if how.of q = 0 ∧ q < 0 then M.numNegZero else M.numOf (.int (how.of q))
  | _ => x

/-- Math.abs (§21.3.2.1) -/
def magnitudeOf (x : M.Number) : M.Number :=
  match (M.numView x).isNeg with
  | true => M.numNeg x
  | false => x

/-- Math.sqrt (§21.3.2.32) -/
def rootOf (x : M.Number) : M.Number :=
  match M.numView x with
  | .real q => if q < 0 then M.numNaN else if q = 0 then x else M.numSqrt x
  | .negInf => M.numNaN
  | _ => x

/-! ## What a loop gives -/

/-- Where a round comes to: out of the loop, or to the next round, with these values. -/
inductive Went (M : Model) where
  | left (vs : List (Value M))
  | again (vs : List (Value M))

/-- At most `n` rounds, until one leaves the loop. -/
def roundsOf (round : List (Value M) → Option (Went M)) : (n : Nat) → List (Value M) → Option (List (Value M))
  | 0, _ => none
  | n + 1, vs => match round vs with
    | some (.left ws) => some ws
    | some (.again ws) => roundsOf round n ws
    | none => none

/-- More rounds change nothing. -/
theorem roundsOf_more {round : List (Value M) → Option (Went M)} : ∀ {n m : Nat} {vs ws : List (Value M)}, roundsOf round n vs = some ws → n ≤ m → roundsOf round m vs = some ws
  | 0, _, _, _, h, _ => by cases h
  | n + 1, 0, _, _, _, hm => absurd hm (Nat.not_succ_le_zero n)
  | n + 1, m + 1, vs, ws, h, hm => by
    unfold roundsOf at h ⊢
    split at h
    · exact h
    · exact roundsOf_more h (Nat.le_of_succ_le_succ hm)
    · cases h

open Classical in
/-- What a loop leaves, if it ever does. -/
noncomputable def leaves (round : List (Value M) → Option (Went M)) (vs : List (Value M)) : Option (List (Value M)) :=
  if h : ∃ n, (roundsOf round n vs).isSome = true then roundsOf round h.choose vs else none

theorem leaves_of {round : List (Value M) → Option (Went M)} {n : Nat} {vs ws : List (Value M)} (h : roundsOf round n vs = some ws) : leaves round vs = some ws := by
  have ex : ∃ n, (roundsOf round n vs).isSome = true := ⟨n, by rw [h]; rfl⟩
  unfold leaves
  rw [dite_eq_left ex]
  obtain ⟨us, hu⟩ := Option.isSome_iff_exists.1 ex.choose_spec
  rcases Nat.le_total n ex.choose with le | le
  · exact roundsOf_more h le
  · rw [hu]; rw [roundsOf_more hu le] at h; exact h

mutual
/-- What an operation gives. -/
noncomputable def Op.value : Op → List (Value M) → Option (Value M)
  | .sum, [.num x, .num y] => some (.num (M.numAdd x y))
  | .sum, [.math (.int m), .math (.int n)] => some (.math (.int (m + n)))
  | .minus, [.num x] => some (.num (M.numNeg x))
  | .minus, [.math (.int n)] => some (.math (.int (-n)))
  | .product, [.num x, .num y] => some (.num (M.numMul x y))
  | .product, [.math (.int m), .math (.int n)] => some (.math (.int (m * n)))
  | .quotient, [.num x, .num y] => some (.num (M.numDiv x y))
  | .remainder, [.num x, .num y] => some (.num (remainderOf x y))
  | .bits op, [.num x, .num y] => some (.num (M.numOf (.int (op.value x y))))
  | .bitNot, [.num x] => some (.num (M.numOf (.int (-int32 x - 1))))
  | .rounded how, [.num x] => some (.num (roundedOf how x))
  | .magnitude, [.num x] => some (.num (magnitudeOf x))
  | .root, [.num x] => some (.num (rootOf x))
  | .text, [.num x] => some (.str (M.strOfUnits (numberUnits x)))
  | .concat, vs => (strings vs).map fun ss => .str (Prim.concatAll 64 ss)
  | .length, [.str s] => some (.math (.int (M.strLength s)))
  | .part, [.str s, .math (.int m), .math (.int n)] => some (.str (M.strSub s m.toNat n.toNat))
  | .unit, [.str s, .math (.int n)] => some (.math (.int (((M.strUnits s)[n.toNat]?.getD 0 : Nat) : Int)))
  | .first A, [.str s] => some (.math (.int (firstOf A (M.strUnits s))))
  | .toNumber, [.math (.int n)] => some (.num (M.numOf (.int n)))
  | .toMath, [.num x] => (M.numMath x).map .math
  | .trim side, [.str s] => some (.str (trimmed side s))
  | .isNaN, [.num x] => some (.bool (M.numIs x M.numNaN))
  | .isWhole, [.num x] => some (.bool (Prim.intOfNum x).isSome)
  | .less, [.num x, .num y] => some (.bool (M.numLt x y))
  | .less, [.math (.int m), .math (.int n)] => some (.bool (decide (m < n)))
  | .less, [.str s, .str t] => some (.bool (unitsLess (M.strUnits s) (M.strUnits t)))
  | .same how, [v, w] => some (.bool (compared how v w))
  | .truth, [.num x] => some (.bool (!(isZero x || M.numIs x M.numNaN)))
  | .truth, [.str s] => some (.bool (!(M.strUnits s).isEmpty))
  | .rounds round vars i, vs => (leaves (fun ws => round.goes (ws ++ vs.drop vars)) (vs.take vars)).bind (·[i]?)
  | _, _ => none
/-- What an atom is, when the round has these values. -/
noncomputable def Atom.value (vs : List (Value M)) : Atom → Option (Value M)
  | .at i => vs[i]?
  | .text us => some (.str (M.strOfUnits us))
  | .int n => some (.math (.int n))
  | .num n => some (.num (M.numOf (.int n)))
  | .bool b => some (.bool b)
  | .app op args => match args.values vs with
    | some ws => op.value ws
    | none => none
noncomputable def Atoms.values (vs : List (Value M)) : Atoms → Option (List (Value M))
  | .nil => some []
  | .cons a as => match a.value vs, as.values vs with
    | some w, some ws => some (w :: ws)
    | _, _ => none
/-- Where a round comes to with these values. -/
noncomputable def Round.goes : Round → List (Value M) → Option (Went M)
  | .leave to, vs => (to.values vs).map .left
  | .again to, vs => (to.values vs).map .again
  | .ask op args yes no, vs => match args.values vs with
    | some ws => match op.value ws with
      | some (.bool true) => yes.goes vs
      | some (.bool false) => no.goes vs
      | _ => none
    | none => none
end

/-- What a loop gives is what it has when it leaves, in whatever number of rounds. -/
theorem Op.rounds_value {round : Round} {vars i n : Nat} {vs ws : List (Value M)} (h : roundsOf (fun us => round.goes (us ++ vs.drop vars)) n (vs.take vars) = some ws) :
    (Op.rounds round vars i).value vs = ws[i]? := by
  show (leaves (fun us => round.goes (us ++ vs.drop vars)) (vs.take vars)).bind (·[i]?) = _
  rw [leaves_of h]; rfl

end Facts
