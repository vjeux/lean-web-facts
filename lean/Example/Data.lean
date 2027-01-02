import Facts.Pages.Page
import Facts.Data

/-!
A theorem for every piece of data says which cells stand for a list (spec 031 DEC-5). These are the ones that the standard's own algorithms make: here `ArrayCreate` and `CreateDataProperty` of
ES2026 run, and the Array that they leave is looked at.
-/

namespace Example.Data

open Ecma Ecma.Machine EcmaEngine Facts Facts.Pieces Facts.Json

def answers : Answers := fun _ _ _ => none
abbrev Js : Model := withAnswers .v8 answers

/-- A call that is run alone: its value, and the store then. -/
def call (alg : AlgId) (args : List (Value Js)) (σ : Js.Store) : Option (Value Js × Js.Store) := do
  let .ok (frame, σ) := activate (M := Js) (Page.program .v8) alg args σ | none
  let .done v c _ := run 1000 (Page.program .v8) (nobody (M := Js)) ⟨[frame], [], 0, σ, (), 0⟩ [] | none
  return (match v with | .completion _ v _ => v | v => v, c.store)

/-- Cells that are the prototypes of all objects and of all Arrays. -/
def protos : Protos × Js.Store :=
  let (o, σ) := Js.alloc Js.empty n%"Object" []
  let (a, σ) := Js.alloc σ n%"Object" []
  (⟨o, a⟩, σ)

/-- `[true, "a"]` -/
def made : Option (Ref × Js.Store) := do
  let (.obj r, σ) ← call n%"ArrayCreate" [.math (.int 0), .obj protos.1.array] protos.2 | none
  let (_, σ) ← call n%"CreateDataProperty" [.obj r, .str (indexText 0), .bool true] σ
  let (_, σ) ← call n%"CreateDataProperty" [.obj r, .str (indexText 1), .str (.ofUnits [97])] σ
  return (r, σ)

/-- What `Stands` asks of the cells of a list with these values. -/
def isList (σ : Js.Store) (r : Ref) (ws : List Lang) : Bool :=
  match σ.cell? r with
  | some c => match c.fields.find? (·.1 = n%"PrivateElements") with
    | some (_, .list l) => decide (c = { objectCell (arrayFields protos.1.array l) (elements ws) with props := c.props }) && decide (c.props.toList = elements ws) &&
      decide (σ.cell? l = some listCell.cell)
    | _ => false
  | none => false

def t : Lang := ⟨.bool true, rfl⟩
def a : Lang := ⟨.str (.ofUnits [97]), rfl⟩

#guard made.any fun (r, σ) => isList σ r [t, a]

-- The order counts, and so does the length.
#guard made.any fun (r, σ) => !isList σ r [a, t] && !isList σ r [t]

/-- The same when an element was taken away again. -/
def holed : Option (Ref × Js.Store) := do
  let (r, σ) ← made
  let (_, σ) ← call n%"OrdinaryDelete" [.obj r, .str (indexText 1)] σ
  return (r, σ)

-- An Array with a hole stands for no list: its length says 2, and it has one element.
#guard holed.any fun (r, σ) => !isList σ r [t, a] && !isList σ r [t]

/-! A form takes a list apart. What is at its unknown places is there in the order of the elements. -/

def two : Pieces.Data := .list [.val t.val, .val a.val]

example : (Form.list [.exactly t, .text 10]).parts two = some [.val a.val] := rfl
example : (Form.list [.any, .any]).parts two = some [.val t.val, .val a.val] := rfl
-- A form with another length isn't the one of this list, and neither is an object.
example : (Form.list [.any]).parts two = none := rfl
example : (Form.object [(indexText 0, .any), (indexText 1, .any)]).parts two = none := rfl

end Example.Data
