import Ecma.Machine.Prim.Pattern

/-!
# What a regular expression matches

`Pattern` is a regular expression as a tree: sets of characters, `^` and `$`, one behind the other, `|`, and something that is repeated. `Pattern.run` says where a match ends that begins at a
place of a text. It's an ordinary function, without a machine, and goes the way of the standard (§22.2.2): whoever matches a part gets a function that goes on behind it, and tries another way when that
finds nothing. So what comes first counts, as in `a*` or `a|ab`.

This is for patterns without a flag for Unicode, where a character is a code unit, and without groups that are remembered. That the standard's closures do just this is in `PatternSteps.lean`.
-/

namespace Facts

open Ecma Ecma.Machine

/-- A regular expression. -/
inductive Pattern where
  /-- nothing at all -/
  | empty
  /-- a character of a set, or with `invert` one that isn't in it, where small letters and large ones can be the same -/
  | set (A : Chars) (invert ignoreCase : Bool)
  /-- `^` without the flag `m` -/
  | start
  /-- `$` without the flag `m` -/
  | stop
  /-- one behind the other -/
  | seq (a b : Pattern)
  /-- `a|b` -/
  | either (a b : Pattern)
  /-- `a{min,max}`, where no `max` means as often as one likes. Without `greedy` it's as seldom as possible. -/
  | many (a : Pattern) (min : Nat) (max : Option Nat) (greedy : Bool)
deriving DecidableEq

/-- Whether a code unit is taken for one of a set (§22.2.2.7.1): a member of the set and the code unit are the same for Canonicalize (§22.2.2.7.3). -/
def takes (U : Unicode) (A : Chars) (invert ignoreCase : Bool) (u : Nat) : Bool :=
  Prim.hasCanonical U false ignoreCase A (Prim.canonicalize U false ignoreCase u) != invert

/-- The first one that finds something. -/
def orElse {α : Type} (x : Option α) (y : Option α) : Option α := match x with
  | some a => some a
  | none => y

/-- RepeatMatcher (§22.2.2.3.1): what `m` matches, again and again, and then what `k` says. A round that took no character isn't followed by another one. With more than `min` and the rest of the text as
`fuel` it never ends for lack of that (`repeated_enough`). -/
def repeated (m : Nat → (Nat → Option Nat) → Option Nat) (greedy : Bool) (k : Nat → Option Nat) : (fuel min : Nat) → (max : Option Nat) → (i : Nat) → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, min, max, i =>
    if max = some 0 then k i
    else
      let again : Nat → Option Nat := fun j => if min = 0 ∧ j = i then none else repeated m greedy k fuel (min - 1) (max.map (· - 1)) j
      if min ≠ 0 then m i again
      else if greedy then orElse (m i again) (k i)
      else orElse (k i) (m i again)

section
variable (U : Unicode) (us : List Nat)

/-- Where a match in the text `us` ends that begins at `i`, when `k` says for each place where something else that comes behind it ends. -/
def Pattern.run : Pattern → (i : Nat) → (k : Nat → Option Nat) → Option Nat
  | .empty, i, k => k i
  | .set A invert ignoreCase, i, k => match us[i]? with
    | some u => if takes U A invert ignoreCase u then k (i + 1) else none
    | none => none
  | .start, i, k => if i = 0 then k i else none
  | .stop, i, k => if i = us.length then k i else none
  | .seq a b, i, k => a.run i fun j => b.run j k
  | .either a b, i, k => orElse (a.run i k) (b.run i k)
  | .many a min max greedy, i, k => repeated a.run greedy k (min + us.length + 1) min max i

/-- The first match from the place `i` on, and where it ends, when so many places are left to try. -/
def Pattern.search (p : Pattern) : (left i : Nat) → Option (Nat × Nat)
  | 0, _ => none
  | left + 1, i => match p.run U us i some with
    | some e => some (i, e)
    | none => p.search left (i + 1)

/-- RegExpBuiltinExec (§22.2.7.2) for an expression without the flags `g` and `y`: the first place where the pattern matches, and where that match ends. A match can begin at the end of the text. -/
def Pattern.exec (p : Pattern) : Option (Nat × Nat) := p.search U us (us.length + 1) 0

end

/-! ## Patterns that only match at the beginning -/

section
variable {U : Unicode} {us : List Nat}

/-- It finds nothing behind the beginning, whatever comes then. -/
def Pattern.IsAnchored (U : Unicode) (us : List Nat) (p : Pattern) : Prop := ∀ i k, 0 < i → p.run U us i k = none

theorem Pattern.IsAnchored.start : Pattern.start.IsAnchored U us := fun i _ h => by
  unfold Pattern.run; exact ite_eq_right (Nat.ne_of_gt h)

theorem Pattern.IsAnchored.seq {a : Pattern} (h : a.IsAnchored U us) (b : Pattern) : (Pattern.seq a b).IsAnchored U us := fun i _ hi => by
  unfold Pattern.run; exact h i _ hi

theorem Pattern.IsAnchored.search {p : Pattern} (h : p.IsAnchored U us) : ∀ left i : Nat, 0 < i → p.search U us left i = none
  | 0, _, _ => rfl
  | left + 1, i, hi => by unfold Pattern.search; rw [h i _ hi]; exact h.search left (i + 1) (Nat.succ_pos i)

/-- So it's enough to look there. -/
theorem Pattern.IsAnchored.exec {p : Pattern} (h : p.IsAnchored U us) : p.exec U us = (p.run U us 0 some).map (0, ·) := by
  unfold Pattern.exec Pattern.search
  cases p.run U us 0 some with
  | some e => rfl
  | none => exact h.search _ 1 Nat.one_pos

/-! ## A set that is repeated -/

/-- How many code units from `i` on are of a set. -/
def leading (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | u :: us => if p u then leading p us + 1 else 0

theorem leading_le (p : Nat → Bool) : ∀ us : List Nat, leading p us ≤ us.length
  | [] => Nat.le_refl 0
  | u :: us => by
    unfold leading
    split
    · exact Nat.succ_le_succ (leading_le p us)
    · exact Nat.zero_le _

/-- Behind the end of a text no character is taken. -/
theorem set_end {A : Chars} {invert ignoreCase : Bool} {i : Nat} (h : us.length ≤ i) (k : Nat → Option Nat) : Pattern.run U us (.set A invert ignoreCase) i k = none := by
  unfold Pattern.run; rw [List.getElem?_eq_none h]

theorem set_at {A : Chars} {invert ignoreCase : Bool} {i u : Nat} (h : us[i]? = some u) (k : Nat → Option Nat) :
    Pattern.run U us (.set A invert ignoreCase) i k = if takes U A invert ignoreCase u then k (i + 1) else none := by
  unfold Pattern.run; rw [h]

/-- One round of `[…]*`. -/
theorem star_round {m : Nat → (Nat → Option Nat) → Option Nat} {k : Nat → Option Nat} {fuel i : Nat} :
    repeated m true k (fuel + 1) 0 none i = orElse (m i fun j => if j = i then none else repeated m true k fuel 0 none j) (k i) := by
  conv => lhs; unfold repeated
  simp

/-- `[…]*` takes all that it can, when what comes behind it can't begin with a character of the set: a shorter way leads nowhere then. -/
theorem star_is {A : Chars} {invert ignoreCase : Bool} {k : Nat → Option Nat} (apart : ∀ j u, us[j]? = some u → takes U A invert ignoreCase u = true → k j = none) :
    ∀ (fuel i : Nat), us.length < i + fuel → i ≤ us.length → repeated (Pattern.run U us (.set A invert ignoreCase)) true k fuel 0 none i = k (i + leading (takes U A invert ignoreCase) (us.drop i))
  | 0, i, h, le => by omega
  | fuel + 1, i, h, le => by
    rw [star_round]
    cases hu : us[i]? with
    | none =>
      have le' : us.length ≤ i := List.getElem?_eq_none_iff.1 hu
      rw [set_end le', List.drop_eq_nil_of_le le']; rfl
    | some u =>
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hu
      rw [set_at hu, List.drop_eq_getElem_cons hi, leading]
      cases ht : takes U A invert ignoreCase us[i] with
      | false => simp only [Bool.false_eq_true, ite_false]; rfl
      | true =>
        simp only [ite_true]
        rw [ite_eq_right (Nat.succ_ne_self i), star_is apart fuel (i + 1) (by omega) hi, apart i _ hu ht, Nat.add_assoc, Nat.add_comm 1]
        cases k (i + (leading (takes U A invert ignoreCase) (us.drop (i + 1)) + 1)) <;> rfl

/-- The same for the pattern. -/
theorem run_star {A : Chars} {invert ignoreCase : Bool} {k : Nat → Option Nat} (apart : ∀ j u, us[j]? = some u → takes U A invert ignoreCase u = true → k j = none) {i : Nat} (le : i ≤ us.length) :
    Pattern.run U us (.many (.set A invert ignoreCase) 0 none true) i k = k (i + leading (takes U A invert ignoreCase) (us.drop i)) := by
  unfold Pattern.run
  exact star_is apart _ i (by omega) le

/-- `^[…][…]*$`: a text that begins with a character of one set and then has only characters of the other one. -/
def name (A B : Chars) : Pattern := .seq (.seq (.seq (.seq .empty .start) (.set A false false)) (.many (.set B false false) 0 none true)) .stop

theorem all_leading {p : Nat → Bool} : ∀ us : List Nat, (leading p us = us.length) = (us.all p = true)
  | [] => by simp [leading]
  | u :: us => by
    unfold leading
    rw [List.all_cons, List.length_cons]
    cases p u with
    | true => simp only [ite_true, Bool.true_and, Nat.add_right_cancel_iff]; exact all_leading us
    | false => simp

theorem takes_plain (A : Chars) (u : Nat) : takes U A false false u = A.contains u := by
  unfold takes Prim.hasCanonical Prim.canonicalize Prim.canonicalSources
  simp only [List.any_nil, Bool.or_false]
  rw [show Nat.beq u u = true from Nat.beq_refl u, Bool.and_true]
  cases A.contains u <;> rfl

theorem name_anchored (A B : Chars) : (name A B).IsAnchored U us := by
  refine .seq (.seq (.seq ?_ _) _) _
  intro i k hi
  unfold Pattern.run Pattern.run
  exact ite_eq_right (Nat.ne_of_gt hi)

/-- What such an expression says of a text. -/
def nameSays (A B : Chars) : List Nat → Bool
  | [] => false
  | u :: us => A.contains u && us.all B.contains

theorem name_exec (A B : Chars) : (name A B).exec U us = if nameSays A B us then some (0, us.length) else none := by
  rw [(name_anchored A B).exec]
  show Option.map _ (Pattern.run U us (.set A false false) 0 fun j => Pattern.run U us (.many (.set B false false) 0 none true) j fun j => if j = us.length then some j else none) = _
  cases us with
  | nil => rfl
  | cons u rest =>
    rw [set_at (show (u :: rest)[0]? = some u from rfl), takes_plain, nameSays]
    cases A.contains u with
    | false => simp
    | true =>
      rw [ite_eq_left rfl, run_star (fun j v hv _ => ite_eq_right (Nat.ne_of_lt (List.getElem?_eq_some_iff.1 hv).1)) (Nat.succ_le_succ (Nat.zero_le _))]
      have is : (leading (takes U B false false) rest = rest.length) = (rest.all B.contains = true) := by
        rw [all_leading, show takes U B false false = B.contains from funext fun v => takes_plain B v]
      rw [List.drop_succ_cons, List.drop_zero, List.length_cons]
      cases hall : rest.all B.contains with
      | true =>
        have e : leading (takes U B false false) rest = rest.length := is.mpr hall
        rw [e]; simp [Nat.add_comm]
      | false =>
        have e : leading (takes U B false false) rest ≠ rest.length := fun h => by rw [is, hall] at h; cases h
        rw [ite_eq_right (by omega)]; simp

end

end Facts
