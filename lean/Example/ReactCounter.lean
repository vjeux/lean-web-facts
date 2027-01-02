import ReactDom.Client.Tree.Calls

/-!
# A counter, as a page of React's own functions

`function Counter() { const [n, setN] = useState(0); return <div><a onClick={() => setN(n + 1)}>more</a><Shows count={n} /></div>; }` `function Shows({ count }) { return <p>{count}</p>; }`

Here are these two as a page of `ReactDom/Client`. While one of them renders it leaves the tree of fibers alone (`calm`), whatever React's variables are. That's all that the theorems about a render
ask of a page (`begun`).
-/

namespace Example.ReactCounter

open ReactDom ReactDom.Client ReactDom.Client.Tree

/-- `() => setN(n + 1)`, with the values of its variables -/
structure More where
  n : Val
  setN : Val

/-- What the page has of its own: the functions that it has made, by their numbers -/
abbrev Own := List (Nat × More)

def plusOne : Val → Val
  | .number x => .number (x.add (.ofMath (.int 1)))
  | v => v

/-- `<type {...props} />` -/
def jsx (type : Val) (props : List (Units × Val)) : React Own Val := do newObject (.element type none (← newObject (.object props)))

def counter : Val := .obj 0 .function
def shows : Val := .obj 1 .function

/-- What the functions of the page do. `Counter` has the number 0, and `Shows` 1. -/
def says (P : Page Own) (f : Nat) (args : List Val) : React Own Val := do
  match f with
  | 0 =>
    let (n, setN) ← useState P (.number (.ofMath (.int 0)))
    let k := (← get).nextObject
    let more ← newObject .function
    modify fun s => { s with page := (k, ⟨n, setN⟩) :: s.page }
    let children ← newObject (.list [← jsx (.text "a") [("onClick", more), ("children", .text "more")], ← jsx shows [("count", n)]])
    jsx (.text "div") [("children", children)]
  | 1 => jsx (.text "p") [("children", (args.headD .undefined).get "count")]
  | f => match (← get).page.lookup f with
    | some more => P.callVal more.setN [plusOne more.n]
    | none => stops

/-- These can call each other and React's functions, three deep: a click calls `() => setN(n + 1)`, and that calls `setN`. -/
def page : Page Own := pageOf says (fun _ _ => return) 3

/-- **While a component of this page renders, it leaves the tree alone,** whatever React's variables are. -/
theorem calm (f : Nat) (v : Val) (context : Nat) : CalmIn Calm page f v context := calm_page (fun P h g args => by unfold says jsx; quiet_steps [h, quiet_useState h]) 3 v

end Example.ReactCounter
