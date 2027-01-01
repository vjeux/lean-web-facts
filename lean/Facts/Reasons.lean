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

/-- A fact without its one reason, when its size is put together of others. -/
def becauseOf (K : Knowledge M.toSorts) (l : Linear M.toSorts) (w : Why) : Because M.toSorts :=
  let l := K.apart deep l
  { constant := l.constant, terms := Linear.gathered l.terms, why := [(1, w)] }

/-- Why what is known can't be so, if that is seen: what is known of each of these values alone doesn't go together. The answer names some of the values by their places
in the list. -/
def Knowledge.whyNever (K : Knowledge M.toSorts) (vs : List (Value M)) : Option (List (Nat × Why)) :=
  contradiction (vs.zipIdx.flatMap fun (_, i) =>
    (match K.reason? [] vs (.above i) with | some l => [becauseOf K l (.above i)] | none => []) ++ (match K.reason? [] vs (.below i) with | some l => [becauseOf K l (.below i)] | none => []))

end

end Facts
