import EcmaEngine.KernelProgram
import EcmaEngine.SortedStepsTest
import Facts.Sorting

/-!
What `sort` comes to in every engine (`Facts.Exact.sortsTo_right`, spec 028 FR4). ES2026's CompareArrayElements is run once for each pair of elements, from the store at the beginning, and
what comes out is the List that every engine ends with. Where an engine could end with something else, there is no answer.
-/

namespace Example.Sorting

open Ecma Ecma.Machine Ecma.Terms EcmaEngine EcmaEngine.KernelTest Facts

/-! ## The condition is the standard's -/

/-- §23.1.3.30.1: a consistent comparator, in the words of the standard, says of each two elements what some ranks say. So the order that `SortsAsAsked` asks for is no other one than that
of the standard. -/
theorem ranks_of_consistent {M : Model} {n : Nat} {obj : Ref} {Calls : Nat → Nat → M.Store → Option (Value M × M.Store) → Prop} {compare : Nat → Nat → NumberView}
    (h : ConsistentComparator (M := M) (· < n) obj Calls compare) :
    ∃ rank : Nat → Nat, ∀ i j, i < n → j < n → Order.Says (compare i j) (Ord.compare (rank i) (rank j)) := by
  refine ⟨SortedTest.before n compare, fun i j hi hj => ?_⟩
  obtain ⟨less, equal⟩ := SortedTest.before_iff h hi hj
  rcases exactlyOne _ (h.isNumber i j hi hj) with ⟨lt, _⟩ | ⟨_, eq, _⟩ | ⟨nlt, neq, gt⟩
  · rw [Nat.compare_eq_lt.2 (less.1 lt)]; exact .less lt
  · rw [Nat.compare_eq_eq.2 (equal.1 eq)]; exact .equal eq
  · have a : ¬SortedTest.before n compare i < SortedTest.before n compare j := fun h => nlt (less.2 h)
    have b : SortedTest.before n compare i ≠ SortedTest.before n compare j := fun h => by rw [equal.2 h] at neq; cases neq
    rw [Nat.compare_eq_gt.2 (by omega)]; exact .more gt

/-! ## Sorts -/

/-- JavaScript in one engine, whose implementation answers nothing of its own. -/
def answers : Answers := fun _ _ _ => none
abbrev Js : Model := withAnswers .v8 answers

instance : DecidableEq (Value Js) := inferInstanceAs (DecidableEq (Val sorts))

def num (n : Int) : Value Js := .num (Js.numOf (.int n))
def text (s : Utf16) : Value Js := .str (Js.strLit s)

/-- The steps of ES2026, and what is left without lean-web's operation that sorts: there what is known of a sort is what the standard says. -/
abbrev steps : Machine.Program := es2026.plain
def open_ : Machine.Program := steps.without n%"SortItems"

#guard (open_.def? n%"SortItems").isNone && (open_.def? n%"CompareArrayElements").isSome

/-- So whatever is found there is so of ES2026 with V8's steps, which are lean-web's, and with those of any other engine: nobody who doesn't call the operation can tell. -/
theorem stands : Stands open_ steps :=
  stands_without ⟨_, _, rfl⟩ (fun _ _ => rfl) (by decide +kernel) fun a q h => by
    rw [ShortcutCorrect.def?_plain] at h
    obtain ⟨d, _, hd⟩ := Option.map_eq_some_iff.1 h
    cases d with
    | host => cases hd
    | proc q' => cases hd; rfl

/-- The closure of `sort` with no comparison function: the one in %Array.prototype.sort%, which holds *undefined*. -/
def texts : AlgId := closureId n%"%Array.prototype.sort%" 1

/-- What a sort of these values comes to, when nobody passes a function: in the order of their texts. -/
def sorted (vs : List (Value Js)) : Option (List (Value Js)) :=
  match open_.def? texts with
  | some (.proc q) => Exact.sortsTo (p := .v8) (answers := answers) .nothing [] open_ 8 400 [] 0 (Js.alloc Js.empty n%"Agent" []).2 vs q [.undefined]
  | _ => none

-- 10 comes before 9, since "10" comes before "9", and *undefined* comes last.
#guard sorted [num 9, .undefined, num 10, num 1] == some [num 1, num 10, num 9, .undefined]
-- Equal texts stay as they stood: the Number 1 and the text "1".
#guard sorted [text u%"2", text u%"1", num 1] == some [text u%"1", num 1, text u%"2"]
#guard sorted [num 1, text u%"1"] == some [num 1, text u%"1"]
-- More elements than the caller allows: no answer.
#guard (sorted ((List.range 9).map fun n => num (Int.ofNat n))).isNone
#guard (sorted ((List.range 8).map fun n => num (Int.ofNat n))).isSome
-- A Symbol has no text, so the comparison throws, and an engine may or may not ask for that pair.
#guard (sorted [num 2, .sym 0]).isNone
-- One element is compared with itself, since an engine could do that.
#guard (sorted [.sym 0]).isNone

/-! ## Orders -/

/-- What `says` comes to for three elements. -/
def order (says : Nat → Nat → Option Ordering) : Option (List Nat) := (Exact.orderOf 3 says).map (·.2)

#guard order (fun i j => some (Ord.compare j i)) == some [2, 1, 0]
#guard order (fun _ _ => some .eq) == some [0, 1, 2]
-- `a > b ? 1 : 0` says *0* where it should say that the first one comes before the second one.
#guard order (fun i j => some (if i > j then .gt else .eq)) == none
-- Rock, paper, scissors.
#guard order (fun i j => some (if i = j then .eq else if (i + 1) % 3 = j then .lt else .gt)) == none

end Example.Sorting
