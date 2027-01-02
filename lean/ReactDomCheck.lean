import ReactDom.Try

/-!
# `react-dom-check`

`lake exe react-dom-check html <node_modules> [count] [seed]` makes random trees and compares what React DOM 19.3.1 writes for each on a server with `ReactDom.html`, and `page` compares what it puts on a
page with `ReactDom.Page.nodes`. These are the descriptions that the theorems about React speak of (spec 031 FR7). `node` has to be there, and the folder has to have `react` and `react-dom` as npm has them,
and `jsdom` for `page`.

`lake exe react-dom-check updates <node_modules> [count] [seed]` renders some trees one after the other into the same container, and compares each operation that React asks of the DOM with
`ReactDom.Page.Root.render`.

`lake exe react-dom-check functions <node_modules> [count] [seed]` calls React's own functions one at a time with random arguments, and compares what each gives back, writes and remembers with the
function of `ReactDom/Server.lean` that stands for it.
-/

def usage : String := "usage: react-dom-check (html | page | updates | functions) <node_modules> [count] [seed]"

open ReactDom Try in
def main (args : List String) : IO UInt32 := do
  let what :: folder :: rest := args | IO.eprintln usage; return 2
  let some ns := rest.mapM String.toNat? | IO.eprintln usage; return 2
  let (count, seed) := (ns[0]?.getD 20000, ns[1]?.getD 1)
  match what with
  | "html" => check "tests/react-dom/render.js" server folder (·.isDescribed) (plain ∘ html) count seed
  | "page" => check "tests/react-dom/page.js" client folder (fun t => t.isDescribed && t.isOnPage) (nodesText ∘ Page.nodes) count seed
  | "updates" => checkRenders folder count seed
  | "functions" => checkFunctions folder "tests/react-dom/functions.js" (ns[0]?.getD 50000) seed
  | _ => IO.eprintln usage; return 2
