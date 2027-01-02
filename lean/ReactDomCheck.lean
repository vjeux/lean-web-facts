import ReactDom.TryElements

/-!
# `react-dom-check`

Holds what the theorems about React speak of against React 19.3.1 itself (spec 031 FR7). `node` has to be there, and the folder has to have `react` and `react-dom` as npm has them.

- `lake exe react-dom-check html <node_modules> [count] [seed]` makes random trees and compares what React DOM writes for each with `ReactDom.html`.
- `lake exe react-dom-check functions <node_modules> [count] [seed]` calls React's own functions one at a time with random arguments, and compares what each gives back, writes and remembers with the
  function of `ReactDom/Server.lean` that stands for it.
- `lake exe react-dom-check elements <node_modules> [count] [seed]` calls `jsx` and `createElement`, and compares what comes back with the functions of `ReactDom/Elements.lean`.
-/

def usage : IO UInt32 := do IO.eprintln "usage: react-dom-check html|functions|elements <node_modules> [count] [seed]"; return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | what :: folder :: rest => match what, rest.mapM String.toNat? with
    | "html", some ns => ReactDom.Try.check folder "tests/react-dom/render.js" (ns[0]?.getD 20000) (ns[1]?.getD 1)
    | "functions", some ns => ReactDom.Try.checkFunctions folder "tests/react-dom/functions.js" (ns[0]?.getD 50000) (ns[1]?.getD 1)
    | "elements", some ns => ReactDom.Elements.Try.check folder "tests/react-dom/elements.js" (ns[0]?.getD 20000) (ns[1]?.getD 1)
    | _, _ => usage
  | _ => usage
