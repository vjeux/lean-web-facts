import Facts.Linear

/-!
# Looking for reasons

`Knowledge.proves` checks that a sum isn't negative, when somebody says why. Here the reasons are looked for, by adding facts up until one value after the other is gone
(Fourier and Motzkin's way). When what is left says that a negative number isn't negative, the facts can't all be so: the case that they belong to never happens. Nothing
here is trusted (spec 028 FR3).
-/

namespace Facts

open Ecma Ecma.Machine

section
variable {M : Model} [DecidableEq (Value M)]

/-- A sum that isn't negative, and how often each of the reasons is in it. -/
structure Because (S : Sorts) where
  constant : Int
  terms : List (Int × Val S)
  why : List (Nat × Why)

/-- How often a value is in a sum. -/
def Because.of (b : Because M.toSorts) (v : Value M) : Int := match b.terms.find? fun t => decide (t.2 = v) with
  | some t => t.1
  | none => 0

/-- Two lists of reasons together. -/
def joined (c : Nat) (ws : List (Nat × Why)) (d : Nat) (us : List (Nat × Why)) : List (Nat × Why) :=
  (us.map fun u => (d * u.1, u.2)).foldl (fun ws u => if ws.any (·.2 == u.2) then ws.map fun w => if w.2 == u.2 then (w.1 + u.1, w.2) else w else ws ++ [u]) (ws.map fun w => (c * w.1, w.2))

/-- The sum of two facts in which a value is gone: it is in the first one more than 0 times, and in the second one less. -/
def Because.without (a b : Because M.toSorts) (v : Value M) : Because M.toSorts :=
  let n := (b.of v).natAbs
  let m := (a.of v).natAbs
  let g := Nat.gcd n m
  let (c, d) := (n / g, m / g)
  { constant := c * a.constant + d * b.constant
    terms := Linear.gathered ((a.terms.map fun t => ((c : Int) * t.1, t.2)) ++ b.terms.map fun t => ((d : Int) * t.1, t.2))
    why := joined c a.why d b.why }

/-- The reasons for a contradiction among some facts, when there is one and it doesn't take too long. -/
partial def contradiction (facts : List (Because M.toSorts)) : Option (List (Nat × Why)) :=
  match facts.find? fun f => f.terms.isEmpty && decide (f.constant < 0) with
  | some f => some f.why
  | none =>
    let facts := facts.filter fun f => !f.terms.isEmpty
    match (facts.head?.bind (·.terms.head?)) with
    | none => none
    | some (_, first) =>
      -- the value that makes the fewest new sums
      let values := (facts.flatMap fun f => f.terms.map (·.2)).foldl (fun vs v => if vs.any fun w => decide (v = w) then vs else vs ++ [v]) []
      let cost (v : Value M) : Nat := (facts.filter fun f => f.of v > 0).length * (facts.filter fun f => f.of v < 0).length
      let v := values.foldl (fun best v => if cost v < cost best then v else best) first
      let more := facts.filter fun f => f.of v > 0
      let less := facts.filter fun f => f.of v < 0
      let others := facts.filter fun f => f.of v = 0
      if more.length * less.length > 4000 then none else contradiction (others ++ more.flatMap fun a => less.map fun b => a.without b v)

/-- How often a reason is in a sum. -/
def Because.times (b : Because M.toSorts) (w : Why) : Nat := ((b.why.find? fun u => decide (u.2 = w)).map (·.1)).getD 0

/-- A contradiction that this sum is a part of, when it can be seen with `n` of the facts at most: each takes one value out of it. `w` is a reason that may be in it only
once. The number that comes back is how many sums may still be looked at. -/
partial def Because.refuted (facts : List (Because M.toSorts)) (w : Option Why) : (n left : Nat) → Because M.toSorts → Option (List (Nat × Why)) × Nat
  | _, 0, _ => (none, 0)
  | n, left + 1, b =>
    if w.any fun w => 1 < b.times w then (none, left) else
    if b.terms.isEmpty then (if b.constant < 0 then some b.why else none, left) else
    match n with
    | 0 => (none, left)
    | n + 1 =>
      -- the value that the fewest facts can take out
      let against (c : Int) (v : Value M) : List (Because M.toSorts) := facts.filter fun f => if c > 0 then f.of v < 0 else f.of v > 0
      let each := b.terms.map fun (c, v) => (v, against c v)
      match each.head? with
      | none => (none, left)
      | some first =>
        let (v, fs) := each.foldl (fun best e => if e.2.length < best.2.length then e else best) first
        fs.foldl (fun (found, left) f => match found with
          | some ws => (some ws, left)
          | none => (b.without f v).refuted facts w n left) (none, left)

/-- The same, with few facts first. -/
def Because.contradicts (facts : List (Because M.toSorts)) (w : Option Why) (b : Because M.toSorts) : Option (List (Nat × Why)) :=
  [1, 2, 3, 4, 5, 6, 8].findSome? fun n => (b.refuted facts w n 1500).1

/-- A fact without its one reason, when its size is put together of others. -/
def becauseOf (K : Knowledge M.toSorts) (l : Linear M.toSorts) (w : Why) : Because M.toSorts :=
  let l := K.apart deep l
  { constant := l.constant, terms := Linear.gathered l.terms, why := [(1, w)] }

/-- All that can be a reason: the facts, what is known of each of these values, and what was answered about these pairs of them. The reasons name the values by their
places in the list. -/
def Knowledge.causes (K : Knowledge M.toSorts) (facts : List (Linear M.toSorts)) (vs : List (Value M)) (pairs : List (Value M × Value M)) : List (Because M.toSorts) :=
  let cause (w : Why) : Option (Because M.toSorts) := (K.reason? facts vs w).map fun l => becauseOf K l w
  let first (ws : List Why) : List (Because M.toSorts) := (ws.findSome? cause).toList
  let isPart (v : Value M) : Bool := match K.madeOf v with
    | some (.part, _) => true
    | _ => false
  let isPlace (v : Value M) : Bool := match K.madeOf v with
    | some (.first _, _) => true
    | _ => false
  let places := List.range facts.length
  places.filterMap (fun i => cause (.fact i)) ++
    (vs.zipIdx.flatMap fun (v, i) => first [.above i] ++ first [.below i] ++ (if isPart v then first (places.map (.part i)) else []) ++ if isPlace v then first [.unfound i] else []) ++
    pairs.flatMap fun (v, w) => match vs.findIdx? fun u => decide (u = v), vs.findIdx? fun u => decide (u = w) with
      | some i, some j => first [.asked i j] ++ first [.asked j i] ++ if K.wereApart v w then first (places.map (.apart i j)) ++ first (places.map (.apart j i)) else []
      | _, _ => []

/-- Why what is known can't be so, where these facts hold, if that is seen. -/
def Knowledge.whyNever (K : Knowledge M.toSorts) (facts : List (Linear M.toSorts)) (vs : List (Value M)) (pairs : List (Value M × Value M)) : Option (List (Nat × Why)) :=
  contradiction (K.causes facts vs pairs)

/-- Why a sum isn't negative, where these facts hold, if that is seen: with the contrary, which says that it is -1 at most, the facts don't go together. -/
def Knowledge.why (K : Knowledge M.toSorts) (facts : List (Linear M.toSorts)) (vs : List (Value M)) (pairs : List (Value M × Value M)) (l : Linear M.toSorts) : Option (List (Nat × Why)) := do
  let contrary := Why.fact facts.length
  let ws ← (becauseOf K ((l.times (-1)).plus ⟨-1, []⟩) contrary).contradicts (K.causes facts vs pairs) (some contrary)
  let ws := ws.filter fun w => w.2 ≠ contrary
  if K.proves facts vs ws l then some ws else none

end

end Facts
