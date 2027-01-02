import ReactDom.Try
import ReactDom.TryElements
import ReactDom.TryHooks
import ReactDom.TryHydrate
import ReactDom.Client.TryApps

/-!
# `react-dom-check`

Holds what the theorems about React speak of against React 19.3.1 itself (spec 031 FR7). `node` has to be there, and the folder has to have `react` and `react-dom` as npm has them, and `jsdom` for
`page`, `updates`, `hydrate`, `apps` and `explain`.

- `lake exe react-dom-check html <node_modules> [count] [seed]` makes random trees and compares what React DOM writes for each on a server with `ReactDom.html`.
- `lake exe react-dom-check page <node_modules> [count] [seed]` compares what it puts on a page with `ReactDom.Page.nodes`.
- `lake exe react-dom-check updates <node_modules> [count] [seed]` renders some trees one after the other into the same container, and compares each operation that React asks of the DOM with
  `ReactDom.Page.Root.render`.
- `lake exe react-dom-check hydrate <node_modules> [count] [seed]` has React take over what its own server renderer wrote, with the same tree or another one, and renders others after that. It compares
  the nodes that the parser makes with `ReactDom.Page.parse`, and what React does with them with `ReactDom.Page.hydrateRoot`.
- `lake exe react-dom-check client <node_modules> [count] [seed]` calls React's functions for the properties of an element in a browser, and compares what they ask of it with those of `ReactDom/Client.lean`.

`lake exe react-dom-check fibers <anything> [count] [seed]` compares `ReactDom.Client.render`, which changes a store of fibers as React does, with `ReactDom.Page.Root.render`. React isn't asked there.

`lake exe react-dom-check functions <node_modules> [count] [seed]` calls React's own functions one at a time with random arguments, and compares what each gives back, writes and remembers with the
  function of `ReactDom/Server.lean` that stands for it.
- `lake exe react-dom-check elements <node_modules> [count] [seed]` calls `jsx`, `createElement`, `cloneElement`, `isValidElement` and the functions of `Children`, and compares what comes back, and
  what the page's function gets, with the functions of `ReactDom/Elements.lean` and `ReactDom/Children.lean`.
- `lake exe react-dom-check hooks <node_modules> [count] [seed]` renders components that use hooks, and compares what each hook gives with the functions of `ReactDom/Hooks.lean`.
- `lake exe react-dom-check apps <node_modules> [count] [seed] [feature…]` runs small apps with components, states and clicks in a browser, and compares each call of a function of the page, what each hook
  gives and each operation of the DOM with `ReactDom/Client`. The random ones also have the features that are named (`Feature` in `ReactDom/Client/Try/Random.lean`, or `all`), such as `effects`.
- `lake exe react-dom-check explain <node_modules> [line…]` prints the apps by hand for these lines of React, or all of them, each with its log in React, as far as a person reads it.
-/

def usage : String :=
  "usage: react-dom-check (html | page | updates | hydrate | client | fibers | functions | elements | hooks | apps) <node_modules> [count] [seed], or react-dom-check explain <node_modules> [line…]"

open ReactDom Try in
def main (args : List String) : IO UInt32 := do
  let what :: folder :: rest := args | IO.eprintln usage; return 2
  let (rest, words) := if what == "apps" then rest.partition (·.isNat) else (rest, [])
  let some ns := rest.mapM String.toNat? | IO.eprintln usage; return 2
  let (count, seed) := (ns[0]?.getD 20000, ns[1]?.getD 1)
  match what with
  | "html" => check "tests/react-dom/render.js" server folder (·.isDescribed) (plain ∘ html) count seed
  | "page" => check "tests/react-dom/page.js" client folder (fun t => t.isDescribed && t.isOnPage) (nodesText ∘ Page.nodes) count seed
  | "updates" => checkRenders folder count seed
  | "fibers" => checkFibers count seed
  | "client" => checkClient folder count seed
  | "hydrate" => Page.Try.checkHydrate folder count seed
  | "functions" => checkFunctions folder "tests/react-dom/functions.js" (ns[0]?.getD 50000) seed
  | "elements" => Elements.Try.check folder "tests/react-dom/elements.js" count seed
  | "hooks" => Hooks.Try.check folder "tests/react-dom/hooks.js" count seed
  | "apps" => Client.Try.check folder count seed words
  | "explain" => Client.Try.explain folder ns
  | _ => IO.eprintln usage; return 2
