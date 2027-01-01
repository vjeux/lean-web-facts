import Example.Sorting
import Facts.SortStep

/-!
A run with unknowns goes on behind a sort (`Facts.Exact.sort_skips`, spec 028 FR4). Here ES2026's SortIndexedProperties
has come to its call of `SortItems` with a List of known values, and nobody takes a step of an engine's sort. There is no example with unknown elements yet.
-/

namespace Example.SortStep

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts Example.Sorting

/-- An agent, and a List with these elements. -/
def start (vs : List (Value Js)) : Store × Ref :=
  let (_, σ) := Js.alloc Js.empty n%"Agent" []
  let (r, σ) := Js.alloc σ n%"List" []
  (Js.setElems σ r vs, r)

/-- An algorithm that sorts a List by the texts of its elements, and returns. -/
def sorter : AlgId := n%"SortIndexedProperties"

/-- Where the call of `SortItems` is in it. -/
def place : Option Nat := match open_.def? sorter with
  | some (.proc q) => q.code.findIdx? fun l => match l.instr with | .call _ (.alg f) _ => Nat.beq f n%"SortItems" | _ => false
  | _ => none

/-- The elements behind the sort, in a run with unknowns that comes to the call of it. -/
def behind (K : Knowledge sorts) (vs : List (Value Js)) : Option (List (Value Js)) :=
  match open_.def? sorter, place with
  | some (.proc q), some pc => match item? q.code pc with
    | some ⟨_, .call _ _ [.var i, .var j]⟩ =>
      let (σ, r) := start vs
      let L := setLocal (setLocal (initialLocals (M := Js) [] q.size) i (.list r)) j (.closure texts [.undefined])
      let c : Config Js nobody := ⟨[.alg sorter pc L 0], [], 0, σ, (), 0⟩
      (Exact.sortCall (p := .v8) (answers := answers) K [] open_ 8 400 c).map fun c => (Store.elems c.store r).toList
    | _ => none
  | _, _ => none

#guard place.isSome
#guard behind .nothing [num 9, .undefined, num 10, num 1] == some [num 1, num 10, num 9, .undefined]
-- It doesn't go on where a comparison throws.
#guard (behind .nothing [num 2, .sym 0]).isNone

end Example.SortStep
