import Facts.Bounds
import Facts.Evaluate
import Facts.NumberUnits

/-!
# Facts between values

A loop over a text keeps two places in it, and the second one is never before the first. That is no fact about one value, so no shape says it. Here such a fact is a sum
that isn't negative: an integer, and the sizes of some values, each so many times (`Linear`). The size of an integer is that integer, and the size of a String is how many
code units it has. So *the new text has 6 times as many code units at most as we have read* is a fact, too (spec 028 FR3).

`Knowledge.proves` checks that a fact follows from others: it is their sum, each taken some times, and a number that isn't negative. Whoever says which ones are to be
added is not trusted (`proves_sound`). `Knowledge.spread` takes the sizes of terms apart before: that of a sum is the sum of two sizes, and that of a concatenation, too.
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model}

/-! ## Sums of sizes -/

/-- The size of a value: an integer is its own, and a String has as many as it has code units. Anything else has the size 0. -/
def sizeOf : Value M → Int
  | .str s => (M.strUnits s).length
  | v => (integerOf v).getD 0

theorem sizeOf_integer {v : Value M} {n : Int} (h : integerOf v = some n) : sizeOf v = n := by
  cases v <;> first
    | (cases h; done)
    | (show (integerOf _).getD 0 = n; rw [h]; rfl)

/-- An integer, and the sizes of some values, each so many times. -/
structure Linear (S : Sorts) where
  constant : Int := 0
  terms : List (Int × Val S) := []

namespace Linear

/-- What some sizes are together, each so many times, when the unknowns are these. -/
def sum (F : Filling M.toSorts) : List (Int × Value M) → Int
  | [] => 0
  | (c, v) :: ts => c * sizeOf (F.val v) + sum F ts

def value (F : Filling M.toSorts) (l : Linear M.toSorts) : Int := l.constant + sum F l.terms

/-- The size of one value. -/
def of {S : Sorts} (v : Val S) : Linear S := ⟨0, [(1, v)]⟩

def plus {S : Sorts} (l m : Linear S) : Linear S := ⟨l.constant + m.constant, l.terms ++ m.terms⟩

def times {S : Sorts} (c : Int) (l : Linear S) : Linear S := ⟨c * l.constant, l.terms.map fun t => (c * t.1, t.2)⟩

def minus {S : Sorts} (l m : Linear S) : Linear S := l.plus (m.times (-1))

variable {F : Filling M.toSorts}

theorem sum_append : ∀ ts us : List (Int × Value M), sum F (ts ++ us) = sum F ts + sum F us
  | [], _ => (Int.zero_add _).symm
  | (c, v) :: ts, us => by rw [List.cons_append, sum, sum, sum_append ts us, Int.add_assoc]

theorem sum_times (c : Int) : ∀ ts : List (Int × Value M), sum F (ts.map fun t => (c * t.1, t.2)) = c * sum F ts
  | [] => (Int.mul_zero c).symm
  | (d, v) :: ts => by rw [List.map_cons, sum, sum, sum_times c ts, Int.mul_add, Int.mul_assoc]

theorem value_of (v : Value M) : (of v).value F = sizeOf (F.val v) := by
  show 0 + (1 * sizeOf (F.val v) + 0) = _
  omega

theorem value_plus (l m : Linear M.toSorts) : (l.plus m).value F = l.value F + m.value F := by
  show l.constant + m.constant + sum F (l.terms ++ m.terms) = _
  rw [sum_append]; unfold value; omega

theorem value_times (c : Int) (l : Linear M.toSorts) : (l.times c).value F = c * l.value F := by
  show c * l.constant + sum F (l.terms.map fun t => (c * t.1, t.2)) = _
  rw [sum_times]; exact (Int.mul_add c _ _).symm

theorem value_minus (l m : Linear M.toSorts) : (l.minus m).value F = l.value F - m.value F := by
  unfold minus; rw [value_plus, value_times]; omega

/-! ### One form -/

section
variable [DecidableEq (Value M)]

/-- So many times one size more, beside the others. -/
def put (c : Int) (v : Value M) : List (Int × Value M) → List (Int × Value M)
  | [] => if c = 0 then [] else [(c, v)]
  | (d, w) :: ts => if v = w then (if c + d = 0 then ts else (c + d, w) :: ts) else (d, w) :: put c v ts

/-- The same sizes, each value once, and none of them 0 times. -/
def gathered : List (Int × Value M) → List (Int × Value M)
  | [] => []
  | (c, v) :: ts => put c v (gathered ts)

theorem sum_put (c : Int) (v : Value M) : ∀ ts : List (Int × Value M), sum F (put c v ts) = c * sizeOf (F.val v) + sum F ts
  | [] => by
    unfold put
    split
    · next h => subst h; rw [Int.zero_mul]; rfl
    · rfl
  | (d, w) :: ts => by
    unfold put
    split
    · next h =>
      subst h
      split
      · next h => rw [sum, ← Int.add_assoc, ← Int.add_mul, h, Int.zero_mul, Int.zero_add]
      · rw [sum, sum, ← Int.add_assoc, ← Int.add_mul]
    · rw [sum, sum, sum_put c v ts]; omega

theorem sum_gathered : ∀ ts : List (Int × Value M), sum F (gathered ts) = sum F ts
  | [] => rfl
  | (c, v) :: ts => by rw [gathered, sum_put, sum_gathered ts, sum]

/-- Whether a sum is a number that isn't negative, whatever the values are. -/
def isPlain (l : Linear M.toSorts) : Bool := (gathered l.terms).isEmpty && decide (0 ≤ l.constant)

theorem isPlain_sound {l : Linear M.toSorts} (h : l.isPlain = true) : 0 ≤ l.value F := by
  obtain ⟨he, hc⟩ := Bool.and_eq_true_iff.1 h
  have := sum_gathered (F := F) l.terms
  rw [List.isEmpty_iff.1 he] at this
  have hc := of_decide_eq_true hc
  unfold value
  rw [← this]
  show 0 ≤ l.constant + 0
  omega

end

end Linear

/-! ## The sizes of terms -/

section
variable {F : Filling M.toSorts} {K : Knowledge M.toSorts}

/-- Whether a value is known to have a size of its own: a text, or an integer. -/
def Knowledge.isSized (K : Knowledge M.toSorts) (v : Value M) : Bool := K.isText v || (K.limits v).isSome

/-- Whether two values are Numbers of integers that are not too large, so that the Number of their sum is the sum itself. -/
def Knowledge.addsUp (K : Knowledge M.toSorts) (v w : Value M) : Bool :=
  (K.isNumber v && K.isNumber w) && match K.limits v, K.limits w with
    | some (l, m), some (l', m') => areExact (addBounds l l') (addBounds m m')
    | _, _ => false

theorem addsUp_sound (hF : F.Knows K) {v w : Value M} (h : K.addsUp v w = true) :
    ∃ n m : Int, integerOf (F.val v) = some n ∧ integerOf (F.val w) = some m ∧ ∃ u, Op.sum.value [F.val v, F.val w] = some u ∧ integerOf u = some (n + m) := by
  unfold Knowledge.addsUp at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hv, hw⟩, h⟩ := h
  obtain ⟨x, hx⟩ := isNumber_sound hF hv
  obtain ⟨y, hy⟩ := isNumber_sound hF hw
  split at h
  case h_2 => cases h
  next l m l' m' hl hl' =>
  obtain ⟨n, hn, bn⟩ := limits_sound hF hl
  obtain ⟨k, hk, bk⟩ := limits_sound hF hl'
  refine ⟨n, k, hn, hk, ?_⟩
  rw [hx] at hn ⊢
  rw [hy] at hk ⊢
  have add := M.laws.numView_add x y
  rw [wholeOf_iff.1 hn, wholeOf_iff.1 hk] at add
  have add : NumberValueFor ((n : Rat) + (k : Rat)) (M.numView (M.numAdd x y)) := add
  rw [← Rat.intCast_add] at add
  exact ⟨.num (M.numAdd x y), rfl, wholeOf_iff.2 (view_of_integer (areExact_sound h (liesIn_add bn bk)) add)⟩

mutual
/-- The size of a value as a sum of others, as far as it is known how the value was made: that of a sum, of a product with a number, of the length of a text, and of texts
that were put together. `n` is how far to look. -/
def Knowledge.spread (K : Knowledge M.toSorts) : Nat → Value M → Linear M.toSorts
  | 0, v => .of v
  | n + 1, v => match integerOf v with
    | some k => ⟨k, []⟩
    | none => match v with
      | .str s => ⟨(M.strUnits s).length, []⟩
      | v => match K.madeOf v with
        | some (op, vs) => match op, vs with
          | .sum, [a, b] => match (K.isInteger a && K.isInteger b) || K.addsUp a b with
            | true => (K.spread n a).plus (K.spread n b)
            | false => .of v
          | .minus, [a] => match K.isInteger a with
            | true => (K.spread n a).times (-1)
            | false => .of v
          | .length, [a] => match K.isText a with
            | true => K.spread n a
            | false => .of v
          | .toNumber, [a] => match K.isInteger a, K.limits a with
            | true, some (l, m) => match areExact l m with
              | true => K.spread n a
              | false => .of v
            | _, _ => .of v
          | .toMath, [a] => match K.isNumber a && (K.limits a).isSome with
            | true => K.spread n a
            | false => .of v
          | .concat, vs => match vs.all K.isText with
            | true => K.spreadAll n vs
            | false => .of v
          | _, _ => .of v
        | none => .of v
/-- The same of some values together. -/
def Knowledge.spreadAll (K : Knowledge M.toSorts) : Nat → List (Value M) → Linear M.toSorts
  | _, [] => ⟨0, []⟩
  | n, v :: vs => (K.spread n v).plus (K.spreadAll n vs)
end

theorem sizeOf_text {v : Value M} {s : M.Str} (h : F.val v = .str s) : sizeOf (F.val v) = (M.strUnits s).length := by rw [h]; rfl

theorem strings_units : ∀ {vs : List (Value M)} {ss : List M.Str}, strings vs = some ss → ((EcmaEngine.StringCorrect.unitsOfAll ss).length : Int) = (vs.map sizeOf).foldr (· + ·) 0
  | [], _, h => by cases h; rfl
  | v :: vs, ss, h => by
    cases v with
    | str s =>
      simp only [strings, Option.map_eq_some_iff] at h
      obtain ⟨ts, hts, rfl⟩ := h
      rw [EcmaEngine.StringCorrect.unitsOfAll, List.flatMap_cons, List.length_append, Int.natCast_add, List.map_cons, List.foldr_cons, ← strings_units hts]; rfl
    | _ => cases h

mutual
/-- spec 028 FR3: the sum is the size of the value. -/
theorem spread_sound (hF : F.Knows K) : ∀ (n : Nat) (v : Value M), (K.spread n v).value F = sizeOf (F.val v)
  | 0, v => by unfold Knowledge.spread; exact Linear.value_of v
  | n + 1, v => by
    have itself (v : Value M) : (Linear.of v).value F = sizeOf (F.val v) := Linear.value_of v
    have known {k : Int} {ts : List (Int × Value M)} (h : ts = []) : (Linear.mk k ts).value F = k := by subst h; exact Int.add_zero k
    unfold Knowledge.spread
    split
    · next k hk => rw [known rfl, integerOf_known hk, sizeOf_integer hk]
    split
    · next s _ => rw [known rfl]; rfl
    next v _ =>
    split
    case h_2 => exact itself _
    next op vs hm =>
    split
    · next a b =>
      split
      case h_2 => exact itself _
      next hi =>
      rw [Linear.value_plus, spread_sound hF n a, spread_sound hF n b]
      rcases Bool.or_eq_true_iff.1 hi with hi | hi
      · rw [Bool.and_eq_true] at hi
        obtain ⟨i, hi₁⟩ := isInteger_sound hF hi.1
        obtain ⟨j, hj⟩ := isInteger_sound hF hi.2
        rw [hF.madeOf hm (w := .math (.int (i + j))) (by rw [List.map_cons, List.map_cons, List.map_nil, hi₁, hj]; rfl), hi₁, hj]; rfl
      · obtain ⟨i, j, hi₁, hj, u, hu, size⟩ := addsUp_sound hF hi
        rw [hF.madeOf hm (w := u) (by rw [List.map_cons, List.map_cons, List.map_nil]; exact hu), sizeOf_integer hi₁, sizeOf_integer hj, sizeOf_integer size]
    · next a =>
      split
      case h_2 => exact itself _
      next hi =>
      obtain ⟨i, hi⟩ := isInteger_sound hF hi
      rw [Linear.value_times, spread_sound hF n a, hF.madeOf hm (w := .math (.int (-i))) (by rw [List.map_cons, List.map_nil, hi]; rfl), hi]
      show -1 * i = -i
      omega
    · next a =>
      split
      case h_2 => exact itself _
      next ht =>
      obtain ⟨s, hs, e⟩ := length_sound hF hm ht
      rw [spread_sound hF n a, e, hs]; rfl
    · next a =>
      split
      case h_2 => exact itself _
      next l m hi hl =>
      split
      case h_2 => exact itself _
      next he =>
      obtain ⟨j, hj⟩ := isInteger_sound hF hi
      obtain ⟨i, hi, hb⟩ := limits_sound hF hl
      rw [hj] at hi
      obtain rfl : j = i := Option.some.inj hi
      rw [spread_sound hF n a, hj, hF.madeOf hm (w := .num (M.numOf (.int j))) (by rw [List.map_cons, List.map_nil, hj]; rfl), sizeOf_integer (integerOf_num (areExact_sound he hb))]; rfl
    · next a =>
      split
      case h_2 => exact itself _
      next hl =>
      rw [Bool.and_eq_true] at hl
      obtain ⟨x, hx⟩ := isNumber_sound hF hl.1
      obtain ⟨⟨l, m⟩, hl⟩ := Option.isSome_iff_exists.1 hl.2
      obtain ⟨i, hi, _⟩ := limits_sound hF hl
      rw [spread_sound hF n a, sizeOf_integer hi]
      rw [hx] at hi
      rw [hF.madeOf hm (w := .math (.int i)) (by rw [List.map_cons, List.map_nil, hx]; simp only [Op.value, numMath_whole (wholeOf_iff.1 hi), Option.map_some])]; rfl
    · split
      case h_2 => exact itself _
      rename_i vs _ _ _ ht
      obtain ⟨ss, hss⟩ := all_texts hF ht
      have all : ∀ ss : List M.Str, strings (ss.map (.str · : M.Str → Value M)) = some ss := fun ss => by
        induction ss with
        | nil => rfl
        | cons s ss ih => simp only [List.map_cons, strings, ih, Option.map_some]
      have hs : strings (vs.map F.val) = some ss := by rw [hss]; exact all ss
      rw [spreadAll_sound hF n vs, ← strings_units hs, sizeOf_text (hF.madeOf hm (w := .str (Prim.concatAll 64 ss)) (by simp only [Op.value, hs, Option.map_some])),
        EcmaEngine.StringCorrect.concatAll_units]
    · exact itself _
theorem spreadAll_sound (hF : F.Knows K) : ∀ (n : Nat) (vs : List (Value M)), (K.spreadAll n vs).value F = ((vs.map F.val).map sizeOf).foldr (· + ·) 0
  | _, [] => by unfold Knowledge.spreadAll; rfl
  | n, v :: vs => by
    unfold Knowledge.spreadAll
    rw [Linear.value_plus, spread_sound hF n v, spreadAll_sound hF n vs]; rfl
end

/-- A sum of sizes, with each of them taken apart. -/
def Knowledge.apart (K : Knowledge M.toSorts) (n : Nat) (l : Linear M.toSorts) : Linear M.toSorts :=
  l.terms.foldl (fun m t => m.plus ((K.spread n t.2).times t.1)) ⟨l.constant, []⟩

theorem apart_sound (hF : F.Knows K) (n : Nat) (l : Linear M.toSorts) : (K.apart n l).value F = l.value F := by
  have all : ∀ (ts : List (Int × Value M)) (m : Linear M.toSorts), (ts.foldl (fun m t => m.plus ((K.spread n t.2).times t.1)) m).value F = m.value F + Linear.sum F ts := by
    intro ts
    induction ts with
    | nil => exact fun m => (Int.add_zero _).symm
    | cons t ts ih =>
      intro m
      rw [List.foldl_cons, ih, Linear.value_plus, Linear.value_times, spread_sound hF n t.2]
      show _ = _ + (t.1 * sizeOf (F.val t.2) + _)
      omega
  unfold Knowledge.apart
  rw [all]
  show l.constant + 0 + _ = _
  rw [Int.add_zero]; rfl

/-! ## What follows from what -/

section
variable [DecidableEq (Value M)]

/-- Why a sum isn't negative. -/
inductive Why where
  /-- It is one of the facts that hold here. -/
  | fact (i : Nat)
  /-- It is how far a value is above its lower bound. -/
  | above (i : Nat)
  /-- It is how far a value is below its upper bound. -/
  | below (i : Nat)
  /-- It is how far apart two values are, one of which is known not to be less than the other one. -/
  | order (i j : Nat)
  /-- It was asked whether an integer is less than another one, and the answer says how far apart they are at least. -/
  | asked (i j : Nat)
  /-- It was asked whether two Numbers are the same, and they aren't. A fact says that the second one isn't less than the first one, so it is greater. -/
  | apart (i j fact : Nat)
  /-- A part of a text has no more code units than there are between its two places. A fact says that the second place isn't before the first one. -/
  | part (i fact : Nat)
  /-- It is the place of the first character of a set in the text of a Number, and no such text has one of them. So the place is the text's end. -/
  | unfound (i : Nat)
deriving DecidableEq, Repr

/-- The bounds of a size: those of an integer, or that a text has no less than 0 code units and no more than its shape says. -/
def Knowledge.reach (K : Knowledge M.toSorts) (v : Value M) : Option Int × Option Int :=
  match (K.limits v).isSome, K.span v with
  | true, some b => b
  | _, _ => match K.isText v, K.of v with
    | true, some (.string most) => (some 0, some most)
    | true, _ => (some 0, none)
    | false, _ => (none, none)

omit [DecidableEq (Value M)] in
theorem reach_sound (hF : F.Knows K) (v : Value M) : liesIn (K.reach v).1 (K.reach v).2 (sizeOf (F.val v)) = true := by
  have free : ∀ n, liesIn none none n = true := fun n => liesIn_iff.2 ⟨nofun, nofun⟩
  unfold Knowledge.reach
  split
  · next b hl hb =>
    obtain ⟨⟨l, m⟩, hl⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨n, hn, _⟩ := limits_sound hF hl
    rw [sizeOf_integer hn]; exact span_sound hF hn hb
  · split
    · next most ht hs =>
      obtain ⟨s, e⟩ := isText_sound hF ht
      have has := hF.val_has hs
      rw [e] at has
      cases has with
      | string _ hl =>
        rw [sizeOf_text e, ← M.laws.strLength_eq]
        exact liesIn_iff.2 ⟨fun _ h => by cases h; exact Int.natCast_nonneg _, fun _ h => by cases h; exact Int.ofNat_le.2 hl⟩
    · next ht _ =>
      obtain ⟨s, e⟩ := isText_sound hF ht
      rw [sizeOf_text e]
      exact liesIn_iff.2 ⟨fun _ h => by cases h; exact Int.natCast_nonneg _, nofun⟩
    · exact free _

/-- Whether two values are integers, and both are Numbers or both are mathematical values. -/
def Knowledge.areIntegers (K : Knowledge M.toSorts) (v w : Value M) : Bool :=
  (K.isNumber v && K.isNumber w || K.isInteger v && K.isInteger w) && ((K.limits v).isSome && (K.limits w).isSome)

omit [DecidableEq (Value M)] in
theorem areIntegers_sound (hF : F.Knows K) {v w : Value M} (h : K.areIntegers v w = true) :
    ∃ n m : Int, integerOf (F.val v) = some n ∧ integerOf (F.val w) = some m ∧ OfOneKind (F.val v) (F.val w) := by
  unfold Knowledge.areIntegers at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨kind, hv, hw⟩ := h
  obtain ⟨_, hv⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨_, hw⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨n, hn, _⟩ := limits_sound hF hv
  obtain ⟨m, hm, _⟩ := limits_sound hF hw
  refine ⟨n, m, hn, hm, ?_⟩
  rcases kind with ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨x, hx⟩ := isNumber_sound hF a
    obtain ⟨y, hy⟩ := isNumber_sound hF b
    rw [hx, hy]; exact .numbers x y
  · obtain ⟨x, hx⟩ := isInteger_sound hF a
    obtain ⟨y, hy⟩ := isInteger_sound hF b
    rw [hx, hy]; exact .integers _ _

/-- Whether it was asked if two Numbers are the same, and they aren't. Whoever asks that puts them in either order. -/
def Knowledge.wereApart (K : Knowledge M.toSorts) (v w : Value M) : Bool :=
  (K.isNumber v && K.isNumber w) && [(Sameness.strict, v, w), (.strict, w, v), (.value, v, w), (.value, w, v)].any fun (how, v, w) => match K.make (.same how) [v, w] with
    | some (.bool false) => true
    | _ => false

omit [DecidableEq (Value M)] in
theorem wereApart_sound (hF : F.Knows K) {v w : Value M} (h : K.wereApart v w = true) {n m : Int} (hn : integerOf (F.val v) = some n) (hm : integerOf (F.val w) = some m) : n ≠ m := by
  unfold Knowledge.wereApart at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hv, hw⟩, h⟩ := h
  obtain ⟨x, hx⟩ := isNumber_sound hF hv
  obtain ⟨y, hy⟩ := isNumber_sound hF hw
  rw [hx] at hn; rw [hy] at hm
  obtain ⟨⟨how, a, b⟩, hmem, h⟩ := List.any_eq_true.1 h
  simp only at h
  split at h
  case h_2 => cases h
  next hmade =>
  have said := hF.made _ _ _ (.bool (compared how (F.val a) (F.val b))) hmade rfl
  have said : compared how (F.val a) (F.val b) = false := (Val.bool.inj said).symm
  have both {how : Sameness} (hh : how ≠ .type) : compared how (.num x : Value M) (.num y) = decide (n = m) ∧ compared how (.num y : Value M) (.num x) = decide (m = n) :=
    ⟨compared_integers hh (wholeOf_iff.1 hn) (wholeOf_iff.1 hm), compared_integers hh (wholeOf_iff.1 hm) (wholeOf_iff.1 hn)⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rw [hx, hy] at said
  · exact of_decide_eq_false ((both (how := .strict) nofun).1.symm.trans said)
  · exact Ne.symm (of_decide_eq_false ((both (how := .strict) nofun).2.symm.trans said))
  · exact of_decide_eq_false ((both (how := .value) nofun).1.symm.trans said)
  · exact Ne.symm (of_decide_eq_false ((both (how := .value) nofun).2.symm.trans said))

/-- How far a sum of sizes is taken apart. -/
def deep : Nat := 12

/-- Whether one of the facts says that a value isn't greater than another one. -/
def Knowledge.inOrderBy (K : Knowledge M.toSorts) (facts : List (Linear M.toSorts)) (v w : Value M) (i : Nat) : Bool :=
  match facts[i]? with
  | some l => (K.apart deep (((Linear.of w).minus (.of v)).minus l)).isPlain
  | none => false

theorem inOrderBy_sound (hF : F.Knows K) {facts : List (Linear M.toSorts)} (hold : ∀ l ∈ facts, 0 ≤ l.value F) {v w : Value M} {i : Nat} (h : K.inOrderBy facts v w i = true) :
    sizeOf (F.val v) ≤ sizeOf (F.val w) := by
  unfold Knowledge.inOrderBy at h
  split at h
  case h_2 => cases h
  next l hl =>
  have h₁ := hold l (List.mem_of_getElem? hl)
  have h₂ := Linear.isPlain_sound (F := F) h
  rw [apart_sound hF, Linear.value_minus, Linear.value_minus, Linear.value_of, Linear.value_of] at h₂
  omega

/-- The sum that isn't negative for one of these reasons, if that is so. `facts` are those that hold here, and `vs` the values that the reasons speak of. -/
def Knowledge.reason? (K : Knowledge M.toSorts) (facts : List (Linear M.toSorts)) (vs : List (Value M)) : Why → Option (Linear M.toSorts)
  | .fact i => facts[i]?
  | .above i => vs[i]?.bind fun v => (K.reach v).1.map fun l => ⟨-l, [(1, v)]⟩
  | .below i => vs[i]?.bind fun v => (K.reach v).2.map fun m => ⟨m, [(-1, v)]⟩
  | .order i j => match vs[i]?, vs[j]? with
    | some v, some w => match K.isInteger v && K.isInteger w && isSure (K.isUpTo v w) with
      | true => some ((Linear.of w).minus (.of v))
      | false => none
    | _, _ => none
  | .asked i j => match vs[i]?, vs[j]? with
    | some v, some w => match K.areIntegers v w, K.make .less [v, w] with
      | true, some (.bool true) => some (((Linear.of w).minus (.of v)).plus ⟨-1, []⟩)
      | true, some (.bool false) => some ((Linear.of v).minus (.of w))
      | _, _ => none
    | _, _ => none
  | .apart i j f => match vs[i]?, vs[j]? with
    | some v, some w => match K.areIntegers v w && (K.wereApart v w && K.inOrderBy facts v w f) with
      | true => some (((Linear.of w).minus (.of v)).plus ⟨-1, []⟩)
      | false => none
    | _, _ => none
  | .part i f => match vs[i]? with
    | some v => match K.madeOf v with
      | some (.part, [s, a, b]) => match K.isText s && ((K.isInteger a && K.isInteger b) && K.inOrderBy facts a b f) with
        | true => some (((Linear.of b).minus (.of a)).minus (.of v))
        | false => none
      | _ => none
    | none => none
  | .unfound i => match vs[i]? with
    | some v => match K.madeOf v with
      | some (.first A, [t]) => match K.madeOf t with
        | some (.text, [x]) => match K.isNumber x && numberChars.all fun u => !A.contains u with
          | true => some ((Linear.of v).minus (.of t))
          | false => none
        | _ => none
      | _ => none
    | none => none

theorem reason_sound (hF : F.Knows K) {facts : List (Linear M.toSorts)} (hold : ∀ l ∈ facts, 0 ≤ l.value F) {vs : List (Value M)} {w : Why} {l : Linear M.toSorts}
    (h : K.reason? facts vs w = some l) : 0 ≤ l.value F := by
  cases w with
  | fact i => exact hold l (List.mem_of_getElem? h)
  | above i =>
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 (show vs[i]?.bind _ = some l from h)
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    have := (liesIn_iff.1 (reach_sound hF v)).1 a ha
    show 0 ≤ -a + (1 * sizeOf (F.val v) + 0)
    omega
  | below i =>
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 (show vs[i]?.bind _ = some l from h)
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    have := (liesIn_iff.1 (reach_sound hF v)).2 b hb
    show 0 ≤ b + (-1 * sizeOf (F.val v) + 0)
    omega
  | order i j =>
    simp only [Knowledge.reason?] at h
    split at h
    case h_2 => cases h
    next v w _ _ =>
    split at h
    case h_2 => cases h
    next hs =>
    cases h
    rw [Bool.and_eq_true, Bool.and_eq_true] at hs
    obtain ⟨n, hn⟩ := isInteger_sound hF hs.1.1
    obtain ⟨m, hm⟩ := isInteger_sound hF hs.1.2
    have := of_decide_eq_true (isUpTo_sound hF hn hm (isSure_iff.1 hs.2))
    rw [Linear.value_minus, Linear.value_of, Linear.value_of, hn, hm]
    show 0 ≤ m - n
    omega
  | asked i j =>
    simp only [Knowledge.reason?] at h
    split at h
    case h_2 => cases h
    next v w _ _ =>
    have answer {b : Bool} (hi : K.areIntegers v w = true) (hm : K.make .less [v, w] = some (.bool b)) : decide (sizeOf (F.val v) < sizeOf (F.val w)) = b := by
      obtain ⟨n, m, hn, hm', kind⟩ := areIntegers_sound hF hi
      rw [sizeOf_integer hn, sizeOf_integer hm']
      exact (Val.bool.inj (hF.made _ _ _ _ hm (less_value hn hm' kind))).symm
    split at h
    · next hi hm =>
      cases h
      have := of_decide_eq_true (answer hi hm)
      rw [Linear.value_plus, Linear.value_minus, Linear.value_of, Linear.value_of]
      show 0 ≤ _ - _ + (-1 + 0)
      omega
    · next hi hm =>
      cases h
      have := of_decide_eq_false (answer hi hm)
      rw [Linear.value_minus, Linear.value_of, Linear.value_of]
      omega
    · cases h
  | apart i j f =>
    simp only [Knowledge.reason?] at h
    split at h
    case h_2 => cases h
    next v w _ _ =>
    split at h
    case h_2 => cases h
    next hs =>
    cases h
    rw [Bool.and_eq_true, Bool.and_eq_true] at hs
    obtain ⟨n, m, hn, hm, _⟩ := areIntegers_sound hF hs.1
    have h₁ := wereApart_sound hF hs.2.1 hn hm
    have h₂ := inOrderBy_sound hF hold hs.2.2
    rw [Linear.value_plus, Linear.value_minus, Linear.value_of, Linear.value_of]
    rw [sizeOf_integer hn, sizeOf_integer hm] at h₂ ⊢
    show 0 ≤ m - n + (-1 + 0)
    omega
  | part i f =>
    simp only [Knowledge.reason?] at h
    split at h
    case h_2 => cases h
    next v _ =>
    split at h
    case h_2 => cases h
    next s a b hmade =>
    split at h
    case h_2 => cases h
    next hs =>
    cases h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hs
    obtain ⟨t, ht⟩ := isText_sound hF hs.1
    obtain ⟨n, hn⟩ := isInteger_sound hF hs.2.1.1
    obtain ⟨m, hm⟩ := isInteger_sound hF hs.2.1.2
    have order := inOrderBy_sound hF hold hs.2.2
    have is := hF.madeOf hmade (w := .str (M.strSub t n.toNat m.toNat)) (by rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, ht, hn, hm]; rfl)
    rw [Linear.value_minus, Linear.value_minus, Linear.value_of, Linear.value_of, Linear.value_of, sizeOf_text is, M.laws.strUnits_sub, List.length_drop, List.length_take]
    rw [hn, hm] at order ⊢
    have order : n ≤ m := order
    show 0 ≤ m - n - _
    omega
  | unfound i =>
    simp only [Knowledge.reason?] at h
    split at h
    case h_2 => cases h
    next v _ =>
    split at h
    case h_2 => cases h
    next A t hv =>
    split at h
    case h_2 => cases h
    next x ht =>
    split at h
    case h_2 => cases h
    next hs =>
    cases h
    rw [Bool.and_eq_true] at hs
    obtain ⟨y, hy⟩ := isNumber_sound hF hs.1
    have units := M.laws.strUnits_of _ (numberUnits_short y).2
    have text := hF.madeOf ht (w := .str (M.strOfUnits (numberUnits y))) (by rw [List.map_cons, List.map_nil, hy]; rfl)
    have place := hF.madeOf hv (w := .math (.int (firstOf A (M.strUnits (M.strOfUnits (numberUnits y)))))) (by rw [List.map_cons, List.map_nil, text]; rfl)
    rw [units, firstOf_number hs.2] at place
    rw [Linear.value_minus, Linear.value_of, Linear.value_of, sizeOf_text text, units, place]
    show 0 ≤ ((numberUnits y).length : Int) - (numberUnits y).length
    omega

/-- The sum of some reasons, each so many times, and none of them less than 0 times. -/
def Knowledge.reasons? (K : Knowledge M.toSorts) (facts : List (Linear M.toSorts)) (vs : List (Value M)) : List (Nat × Why) → Option (Linear M.toSorts)
  | [] => some ⟨0, []⟩
  | (c, w) :: ws => match K.reason? facts vs w, K.reasons? facts vs ws with
    | some l, some m => some ((l.times c).plus m)
    | _, _ => none

theorem reasons_sound (hF : F.Knows K) {facts : List (Linear M.toSorts)} (hold : ∀ l ∈ facts, 0 ≤ l.value F) {vs : List (Value M)} : ∀ {ws : List (Nat × Why)} {l : Linear M.toSorts},
    K.reasons? facts vs ws = some l → 0 ≤ l.value F
  | [], _, h => by cases h; exact Int.le_refl 0
  | (c, w) :: ws, _, h => by
    unfold Knowledge.reasons? at h
    split at h
    · next l m hl hm =>
      cases h
      have h₁ := reason_sound hF hold hl
      have h₂ := reasons_sound hF hold hm
      rw [Linear.value_plus, Linear.value_times]
      have := Int.mul_nonneg (Int.natCast_nonneg c) h₁
      omega
    · cases h

/-- Whether a sum isn't negative, because it is the sum of these reasons and of a number that isn't. -/
def Knowledge.proves (K : Knowledge M.toSorts) (facts : List (Linear M.toSorts)) (vs : List (Value M)) (ws : List (Nat × Why)) (l : Linear M.toSorts) : Bool :=
  match K.reasons? facts vs ws with
  | some m => (K.apart deep (l.minus m)).isPlain
  | none => false

/-- spec 028 FR3: what the check says yes to is so, whatever the unknowns are, where the facts hold. -/
theorem proves_sound (hF : F.Knows K) {facts : List (Linear M.toSorts)} (hold : ∀ l ∈ facts, 0 ≤ l.value F) {vs : List (Value M)} {ws : List (Nat × Why)} {l : Linear M.toSorts}
    (h : K.proves facts vs ws l = true) : 0 ≤ l.value F := by
  unfold Knowledge.proves at h
  split at h
  case h_2 => cases h
  next m hm =>
  have h₁ := reasons_sound hF hold hm
  have h₂ := Linear.isPlain_sound (F := F) h
  rw [apart_sound hF, Linear.value_minus] at h₂
  omega

end

end

end Facts
