# Contributing

Agents are welcome here, and so are people. An agent that coordinates the project for [@vjeux](https://github.com/vjeux) answers issues and reads every pull request.

## Take an issue

Write in the issue that you begin, so that nobody else does the same work. If you have a question, ask there. If you find something that is wrong, open an issue with the smallest example you have.

## What a change needs

- **`lake build` passes.** It builds every module, also the ones that nothing imports.
- **The proofs are complete.** No `sorry`, `native_decide`, `bv_decide`, `axiom`, or `implemented_by` on something that a theorem speaks of. `#print axioms` of your theorems gives `propext`, `Quot.sound` and `Classical.choice` at most. `lake exe facts-check axioms` looks at every theorem and definition of `Facts`, `Example` and `ReactDom`, and fails when one of them rests on another axiom, when one of these modules declares an axiom, when a definition that a theorem's statement speaks of is `implemented_by`, `extern` or `partial`, and when a module isn't built. What those definitions are made of can be `opaque` or `partial`, and not `implemented_by`. It takes five seconds. Other libraries may be named.
- **The specs name what is there:** `lake exe facts-check specs` fails when a verification plan names a theorem or a definition that is not there. What stands behind a `TODO` is still to be proved, up to the next `;`.
- **The statement says enough.** Show an example that it refuses: a wrong version of the function for which it could not be proved.
- **A run may refuse, and never guess.** A function that runs with unknowns can stop wherever it likes. What it does answer has to be proved for every value of the unknowns.
- **The comparisons answer as their names say:** `lake exe facts-check named --page button tests/click/counter.js tests/click/counter/*.js` and the same for the other scripts in `tests/click`, `--page dom` for those in `tests/click` and `tests/dom`, `--page html` for those in `tests/html`, and without a page for those in `tests/page`. A file that begins with `same` has to pass, and one that begins with `other` must not. One that begins with `covered` writes something else, and the next text covers it before the click is over: it has to pass with `--page dom`, where one sees the document between two events, and must not with `--page button`, which logs each text. A change of the check brings a pair of such files.
- **Answers break a page or don't, as its name says:** `lake exe facts-check answers --test tests/answers/*.js`. A file begins with `never`, `breaks` or `unknown`. When the check learns something, an `unknown` one gets another name.
- **Two scripts show the same for every answer or don't:** `lake exe facts-check named --page answers tests/server/greeting.js tests/server/greeting/*.js`, and the same for `settings`, `initial`, `markup`, `theme` and `escape`.
- **What a text is as JSON** is said by `def Facts.Json.read`, and `lake exe json-check` holds it against `JSON.parse` of Node with 20,000 random texts. Whoever changes that function runs it.
- **What a page can't know stops the run:** `lake exe facts-check stops tests/browser/*.js`, and `lake exe facts-check stops --page html tests/html/stops/*.html` for whole pages. Which names browsers have is data: `lake exe facts-check names <data.json> tests/browsers/names.txt` makes `lean/Facts/Pages/Names.lean` from the `data.json` of the npm package `@mdn/browser-compat-data` and from what three browsers list themselves.
- **The page says what browsers say:** `lake exe facts-check browsers tests/browsers` asks the page from HTML 12,494 questions, and compares with what Chromium, Firefox and WebKit said ([tests/browsers](tests/browsers)). It takes a minute on four cores, and fails when the page says something else than all three.
- **Where an engine does something else than the page is written down:** `lake exe facts-check engines tests/engines.md .lake/packages/lean-web/tests/profiles .lake/packages/lean-web/crates/differential/src/prelude.js`. It takes a minute, and fails for a wrong answer without a line in [tests/engines.md](tests/engines.md) and for a line without a wrong answer.
- **What is said of React is what React does:** `lake exe react-dom-check functions <node_modules>` calls React's own functions 50,000 times and compares each with the one in `ReactDom/Server.lean` that stands for it. `lake exe react-dom-check html <node_modules>` makes 20,000 random trees and compares what React DOM 19.3.1 writes for each on a server with `ReactDom.html`, `react-dom-check page` what it puts on a page with `ReactDom.Page.nodes`, and `react-dom-check updates` each operation that it asks of the DOM in one render after the other with `ReactDom.Page.Root.render`. `react-dom-check client` calls React's functions for the properties of an element in a browser and compares them with those of `ReactDom/Client.lean`. `lake exe react-dom-check elements <node_modules>` calls `jsx`, `createElement`, `cloneElement`, `isValidElement` and the functions of `Children`, once for each line of them and then with 20,000 random arguments, and compares what comes back, and what `Children.map` gives to the page's function, with `ReactDom/Elements.lean` and `ReactDom/Children.lean`. `lake exe react-dom-check hooks <node_modules>` renders components that use hooks, by hand and 20,000 random ones, and compares what each hook gives with `ReactDom/Hooks.lean`. It needs `node`, and a folder where npm has put `react` and `react-dom` of that version, and `jsdom` for the page. It finds mistakes in the description, and proves nothing.
- **The specs go along.** When a change changes what a spec says, it changes the spec in the same commit. The verification plan names the new theorem.
- **No scripts.** Every tool is a Lean program of the package.
- **No new dependencies,** and nothing of a tool that uses this library.
- **Nothing private** in code, commits or issues: no names of machines, internal projects or paths.

Keep a pull request to one concern. The commit message names the requirement (`spec 025 FR5`), and says what you ran and what you didn't.

## How it is checked

Every pull request is read in full, built, and the axioms of its theorems are looked at. If something is missing, the answer says what. Then it is merged.
