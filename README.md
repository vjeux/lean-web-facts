# lean-web-facts

What holds in **every run** of a JavaScript program, proved in Lean. The semantics is that of [lean-web](https://github.com/vjeux/lean-web), which runs the steps of ECMA-262 themselves.

Running a program says what it does for one input. Here a value in a run can be *unknown*: the count is some number. Then one run says what the program does for every number.

```js
clickCount = clickCount + 1;
button.textContent = "Clicked " + clickCount + " times";
```

With A for the count, one run of these two lines gives:

```
A + 1                        is B
the text of B                is C
"Clicked " + C + " times"    is D
the button shows D, and the count is B
```

Put 41 in the place of A. Then B is 42, C is "42" and D is "Clicked 42 times", and that is what lean-web's machine does with 41. `theorem Facts.step_goes` says so for every step of the machine and every value. Where a step has to look at the value, as in `count > 10`, the run is done once for each answer. Where nothing is proved, the run stops, and nothing is claimed.

**Two kinds of results are in here, and only the first one is proved.**

- **Theorems.** Lean's kernel has checked each of them, down to the three axioms. Some are about one program, and the kernel itself has run it: [a function that calls itself](lean/Example/Recursion.lean), for every tree, and [functions that make new objects](lean/Example/NewObjects.lean).
- **Answers of `facts-check`.** The theorem says that a yes of the check is right. That it says yes to your page is the answer of a compiled program, and no theorem, just as with `native_decide`. So whoever believes it trusts Lean's compiler, too. We work on having the kernel do this, cut into many small theorems.

**A base for proofs about any program is being built** in [lean/Base](lean/Base), and [spec 040](specs/040-base-for-proofs/spec.md) is its plan. What the library did before follows lean-web's machine step by step, and that is too fine for proofs about real programs. In the base, each of the 2,576 algorithms of ECMA-262 is a function: `theorem Base.sound` says that lean-web's machine does what these functions say, also for generators and async functions. On top of it there is a logic in which a theorem about one function holds on every page that has that function (`theorem Base.Runs.frame`). The rules for the syntax of JavaScript and for its built-in functions come next. React is going to be a test of the base, and not its purpose.

[lean-js-minifier](https://github.com/vjeux/lean-js-minifier) uses this to check that a shorter script does the same as the original. It is a library of its own so that other tools that need to know what a program can do can use it, too.

## Ask whether two scripts do the same

```
lake exe facts-check same before.js after.js
lake exe facts-check same --page button before.js after.js
lake exe facts-check same --page html before.html after.html
lake exe facts-check same --page answers before.js after.js
```

The first one runs both scripts to their end and compares what they print and throw, in the engine of each of three browsers (V8, SpiderMonkey, JavaScriptCore). The second one is about a page with a button that waits for its visitor: a yes means that both scripts show the same **however often the visitor clicks**. `--page dom` is the same page on lean-web's DOM. The two see different things: the first one sees each text that the button gets, and the second one sees the document between two events, as a visitor does, so there a text that the next one replaces in the same click is seen by nobody. Nobody has to say how the second script was made, and nothing is taken for granted of either of them.

**The third one is about two whole pages**, each an HTML text with its scripts in it. lean-web's own parser reads the text and runs the scripts where they stand, and lean-web's event loop goes on from there. A yes means that the document looks the same whatever the visitor clicks, `load` and timers in any order with the clicks (`theorem Facts.Html.check_sound`). What the scripts are is not a part of what one sees. Six pages are in [tests/html](tests/html), each with others beside it: one is a stopwatch, and one saves some time after the last click. Until January 1, 2027 this page gave two wrong answers: it took a text that a timer runs for an error when it had a newer syntax, and it said that the page is in no frame and that nobody opened it. Now both stop the run. We have then asked our page and three browsers the same 3,694 expressions, and it still says something else for up to 129 of them: most are names that browsers have and the data of MDN lacks, such as `webkitRequestFullScreen`. A page that asks for one of those can get a wrong yes until they stop, too. This is new: a page with two timers that both go on for ever gets no yes yet, a script with `src`, a style sheet, and a click on a link, a form or a field stop the run, and the text comes to the page in one piece.

The fourth one is about scripts that get data from a server, [whatever the data is](#ask-whether-two-scripts-show-the-same-for-every-answer).

A page that waits never ends, so this goes like a proof by induction. The program looks for a list of states that the page can be in, and runs one click from each of them, with both scripts. They have to show the same, and to come to a state of the list. A state can have unknowns in it: for a counter, "the count is some number" is one state. A state can also be a place inside a loop, where a round begins. So a loop that goes round as often as the visitor has clicked is looked at for one round that stands for all, and a loop that never ends is the same as another one that doesn't. `theorem Facts.Pages.compare_sound` says what a yes means, and who made the list doesn't matter.

So it can say whether a compiler has broken a page. Here are five small apps, each in one file with a small React, as they are written and with their components compiled by [React Compiler](https://react.dev/learn/react-compiler) 1.0.0 and by [lean-react-compiler](https://github.com/vjeux/lean-react-compiler):

| | React Compiler 1.0.0 | lean-react-compiler |
|---|---|---|
| `react-tea.js`, a list whose current step moves with each click | the same | the same |
| `react-pushes.js`, which changes an array after it was a prop, against the Rules of React | **not the same** | **not the same** |
| `react-first.js`, which shows the first value of a Map: `const [first] = users.values()` | **not the same** | the same |
| `react-zero.js`, which tells *0* and *-0* apart | **not the same** | the same |
| `react-caught.js`, with an assignment that throws and is caught | **not the same** | the same |

They are in [tests/click](tests/click), with what both compilers made of each. `lake exe facts-check named --page button tests/click/react-tea.js tests/click/react-tea/*.js` answers for the first one in 14 seconds.

**The pages aren't browsers.** Where a script asks for something that a browser may have and the page doesn't know, the run stops, and the answer is no: a global that isn't there (`document`, `setTimeout`, `console`), what an engine has beside the standard, a text with an error, since newer engines may have a syntax for it, the message and the stack of an error that the engine throws, the time zone, the clock, random numbers, and whether the page is in a frame or was opened by another one. Which names browsers have comes from MDN's data, `@mdn/browser-compat-data` 8.1.14, and from what three browsers list themselves ([lean/Facts/Pages/Names.lean](lean/Facts/Pages/Names.lean)), so the theorems speak of the browsers of December 2026. A name that none of them has is missing, as the standards say: `typeof setImmediate` is `"undefined"`, and so is `children.type` for an array.

**Real browsers are asked.** [tests/browsers](tests/browsers) has 12,494 questions, such as `document.createElement("p").title` or what the parser makes of badly nested markup, with what Chromium 159, Firefox 162 and WebKit 27.2 say to each. `lake exe facts-check browsers` asks the page from HTML the same ones: it says to 7,167 what all three say, and stops for the others, where they don't agree or the page doesn't know. It never says something else. Where browsers do something else than the standards, or than each other, is written down in [lean/Facts/Pages/Differences.lean](lean/Facts/Pages/Differences.lean).

An error that nothing catches is compared as a console shows it: its class, its name, its message and its properties. So is a promise that is rejected and that nobody handles. What the engine says in an error of its own isn't compared, and neither is the place where an error was made.

Where an engine doesn't do what ES2026 says, a yes can be wrong. [tests/engines.md](tests/engines.md) has a line for each case that is known: `lake exe facts-check engines` runs the 294 programs about such cases that lean-web has collected and that fit the page that prints, and compares with what the real engines print. Of 882 answers 239 are those of the engine, 554 runs stop, and 89 say something else, which are the ones in that table.

## Ask whether an answer can break a page

A server can send anything, and a page that takes a field for granted breaks at the first answer that doesn't have it. This looks safe:

```js
print(JSON.parse(answer())?.user?.name);
```

`lake exe facts-check answers page.js` says:

```
some answers lead to an error that nobody catches
  line 1, SyntaxError: JSON.parse(answer())
    {
  line 1, TypeError: print(JSON.parse(answer())?.user?.name)
    {"user":{"name":{"toString":{}}}}
    {"user":{"name":{"toString":null}}}
    {"user":{"name":{"toString":{},"valueOf":{}}}}
    and 67 more like these
```

`print` makes a text of its argument, as `textContent =` does, and no text can be made of that name. Each answer that it shows was run on lean-web's machine before. For this page it says something else:

```js
let shown;
try {
  shown = JSON.parse(answer())?.user?.name;
} catch {}
print(typeof shown === "string" ? shown : "nobody");
```

```
no answer leads to an error that nobody catches
  22 cases, for texts with a length of up to 16777216
  Taken for granted, and not proved yet: JSON.parse of any text either throws a SyntaxError, or returns null, a boolean, a number, a string, or a new array or object of such values, and the text alone says which.
```

That is meant for **every** text with a `length` of up to 16,777,216, in the engine of each of the three browsers (`theorem Facts.Answers.never_throws`). It comes to 22 cases in each engine, and takes 0.8 seconds for all three on a machine with 160 cores. The answer is unknown at first, and gets a form only where a step of the program asks: what kind of value it is, and then whether the object has a `user`. What nobody asks for costs nothing.

**One thing is taken for granted, and the program says so each time:** that `JSON.parse` of any text either throws a SyntaxError or returns a new value of one of JSON's kinds, and that the text alone says which. That is a hypothesis of the theorem (`Facts.Json.ParsesJson`), and isn't proved yet.

A page can have several answers, and wait for them with `await`, `then` and what is made of these. A promise that is rejected without a handler counts as an error that nobody catches, since a browser reports it in the same way. This one breaks when the second answer has no `theme`:

```js
const read = (text) => { try { return JSON.parse(text); } catch { return null; } };
async function load() {
  const [user, settings] = (await Promise.all([answer(), answer()])).map(read);
  print(typeof user?.name);
  print(typeof settings?.theme.color);
}
load();
```

```
some answers lead to an error that nobody catches
  line 5, TypeError: reads "color" of undefined
    {} and then {}
    null and then {}
    {"name":{}} and then {}
    and 87 more like these
  line 5, TypeError: reads "color" of null
    {} and then {"theme":null}
    null and then {"theme":null}
    {"name":{}} and then {"theme":null}
    and 12 more like these
```

With `settings?.theme?.color` no answer breaks it. That takes 330 cases in each engine, and 4 seconds: each form of the one answer is tried with each form of the other.

For now the page gets its answers from a function `answer()`, and not from `fetch`. It doesn't know what to say when a page reads the elements of an array that has more than two, or asks for all names of an object (`Object.keys`, `JSON.stringify`), nor when there are too many cases. Then it says that it doesn't know. The pages in [tests/answers](tests/answers) have one of each kind.

## Ask whether two scripts show the same for every answer

```
lake exe facts-check same --page answers before.js after.js
```

A server writes a page as HTML with some components, and a tool makes one text of everything that never changes. Is the HTML the same, whoever the user is? [tests/server/greeting.js](tests/server/greeting.js) is such a page, with a small React that puts a comment between two texts:

```js
function Greeting({ user }) {
  return h("p", null, "Hello ", nameOf(user), user?.isNew === true && h("b", null, "Welcome!"));
}
```

What a compiler can make of it looks right, and isn't:

```js
print("<p>Hello <!-- -->" + name + (user?.isNew === true ? "<b>Welcome!</b>" : "") + "</p>");
```

```
something else with some answers
  the first script prints <p>Hello </p>
  this one prints <p>Hello <!-- --></p>
    {"name":""}
    {"name":"","isNew":{}}
    {"name":"","isNew":null}
    and 4 more like these
  the first script prints <p>Hello <b>Welcome!</b></p>
  this one prints <p>Hello <!-- --><b>Welcome!</b></p>
    {"name":"","isNew":true}
```

An empty name gets no comment. With `(name === "" ? "" : "<!-- -->" + name)` the answer is `the same for every answer`, in 79 cases in each engine. That is meant for every text with a `length` of up to 16,777,216, whether it is JSON or not (`theorem Facts.Answers.same_for_every_answer`). The two scripts have to ask for their answers in the same order, and to have shown the same each time where they wait for one.

## Ask what a page writes, whatever the text is

```
lake exe facts-check written page.js
```

[tests/server/theme.js](tests/server/theme.js) is a page that chooses its words by a language that it gets from outside. What it writes is a function of that text, and the check finds it:

```
if the text is "de": "<main class=\"card\"><h1>Hallo</h1><p>Einstellungen</p></main>\n<!-- de -->\n"
if the text is "": "<main class=\"card unset\"><h1>Hello</h1><p>Settings</p></main>\n<!--  -->\n"
"<main class=\"card\"><h1>Hello</h1><p>Settings</p></main>\n<!-- " ++ the text ++ " -->\n"
```

`theorem Facts.Writes.written_prints` says that the page writes this for every text with a `length` of up to 16,777,216, and that it comes to its end and shows nothing else. Nothing is taken for granted. The function speaks of texts alone, and not of JavaScript, so something else can be proved to compute the same one: a program in another language, or machine code.

For now a page can ask whether the text is this or that one, and put it between others. It can't read it as JSON there, look at its characters, or go through a loop that depends on it. Then the answer is that it isn't known.

The name is unknown in both runs, and what they print has the same unknown in the same place. So nobody has to try names. The two scripts don't read one object, since each of them calls `JSON.parse` itself: what is the same is the text, and the text alone says which value it is. That is taken for granted, too, as above. Each difference that it shows was run on lean-web's machine with both scripts before.

This takes 15 seconds for all three engines on a machine with 160 cores. Nothing is escaped in this page.

**A loop can go round as often as a name is long,** as in React DOM's function that puts `&lt;` in the place of `<` ([tests/server/escape.js](tests/server/escape.js)). One round is run with unknowns, and the next one has to begin in such a state again (`theorem Facts.Answers.Loop.leaves_sound`). Two scripts whose rounds do the same have the same value behind the loop. There is no answer yet for `for (let i = 0; …)`, which has a new variable in each round.

**A regular expression can look through a name,** when it is one set of characters without flags, as `/["'&<>]/`. `exec`, `test` and `search` then find nothing, or the first character that is in the set (`theorem Facts.Matching.looks_for`), and two scripts that look for the same set find the same place ([tests/server/markup.js](tests/server/markup.js)). Any other regular expression on a text that nobody knows stops the run.

## What is there

All of it is in [lean/Facts](lean/Facts).

- **Unknown values** (`Filling`, `Shape`, `Knows`): an unknown is some Number, some integer between two others, or some String with at most so many code units. A shape answers what the standard asks of a value (is it an object? a String?) when the answer is the same for all. An unknown can also be any value, and a field can hide anything at all. A run goes on with these as long as no step looks at them: a function is called although nothing is known of its [[Environment]] ([lean/Example/Hidden.lean](lean/Example/Hidden.lean)).
- **Names of which nothing is said** (`Filling.unsaid`): two programs have other global variables, so their global objects have other properties. They are one object, and a run goes on until a step asks for one of these names, or for all names ([lean/Example/Unsaid.lean](lean/Example/Unsaid.lean)). The same goes for the variables of an Environment Record.
- **Functions with other code** (`Filling.secret`): an object, a Record or an execution context can keep the fields to itself that only the function's own code uses, such as [[ECMAScriptCode]] and [[Environment]]. So a function and what a tool made of it are one object, until a step looks at one of these fields or writes it ([lean/Example/Secret.lean](lean/Example/Secret.lean)).
- **Two objects that are one in the other run** (`Filling.shared`, `Sharing`): one program makes an object each time, and another one keeps the first and takes it again. A run goes on with both as long as it only reads them, and stops at a step that changes one of them or asks whether they are the same ([lean/Example/Sharing.lean](lean/Example/Sharing.lean)).
- **The machine with unknowns** (`Carried`, `Actions`, `Questions`, `Step`): each of lean-web's 200 primitives, 46 actions and 75 predicates has a theorem. A new primitive in lean-web stops the build here until it has one.
- **Terms** (`Terms`, `Concat`): what is computed of unknowns. Two runs that compute the same term have the same value, whatever the unknowns are.
- **Integers** (`Integers`, `Quantities`, `Bounds`, `Lengths`): an unknown integer lies between two others, and each answer to a question brings these closer together. So `n >= 10` and `n > 9` are one question, a count stays between 0 and 2^53, and the length of an unknown String, the code unit at a place of it (`charCodeAt`) and what is cut out of it are known well enough to go on.
- **Facts between values** (`Linear`, `Reasons`): that one place in a text is not behind another one, or that a new text has 6 code units at most for each one that was read. Whether such a fact follows from others is checked, and who says why doesn't matter ([lean/Example/Linear.lean](lean/Example/Linear.lean)). So a case that never comes is seen, such as an empty text in which a character was found, or the text of a number in which `<` was found (`theorem Facts.firstOf_number`).
- **Regular expressions** (`Pattern*`, `Matching`): what `exec` comes to for every text and every pattern without groups and without the flags `g`, `y`, `m`, `s`, `u` and `v`. `Pattern.exec` is a plain function that says where the first match is, and the standard's own closures do just that (`theorem Facts.PatternSteps.looks_for`).
- **Calls of built-in functions** (`BuiltIn`): a theorem about the steps of such a function is one about its call, too (`theorem Facts.BuiltIn.built_in`).
- **Summaries** (`Summary`, `Text`): what an algorithm of the standard returns for every Number, so that a run doesn't have to go through its steps: the operators on Numbers but `**`, comparisons, ToBoolean, ToString, and `Math.floor`, `ceil`, `round`, `trunc`, `abs` and `sqrt`.
- **Cases** (`Cases`): one run for each answer to a question about an unknown, and the theorem that puts them together.
- **Following a run** (`Follow`, `Within`, `Table`, `Compose`): until the program waits for something from outside. Where the cells are in memory, and what garbage lies between them, makes no difference.
- **Two runs of the machine itself** (`Relate`): where nothing is unknown, the step with unknowns is lean-web's own. So two runs from the same state do the same with the same choices, wherever their cells are and whatever garbage is between them. Both stop where one does, for the same reason.
- **What called it** (`Asking`, `Below`): a piece of a run, such as the call of a function, goes on in the same way whatever called it. Few algorithms of the standard ask for that, and a check finds them: ResolveBinding wants to know which Parse Node is being evaluated, and a text can be that of a direct `eval` ([lean/Example/Below.lean](lean/Example/Below.lean)).
- **What it can get to** (`Memory/`): a step changes only what the activations, the contexts and the host have a way to, and gives away nothing else. So an object that only others have is as it was after the call, whatever the function does ([lean/Example/Memory.lean](lean/Example/Memory.lean)).
- **Calls that are run alone** (`Alone`, `Ending`, `Calls`): a sort calls its comparison many times. When one run of that call changes nothing that was there, it says what every later call gives, in any run of the page ([lean/Example/Calls.lean](lean/Example/Calls.lean)).
- **What a sort comes to** (`Sorting`, `Order`, `SortStep`): the standard leaves it to an engine which elements a sort compares. When the comparison, run once for each two elements, says one order and changes nothing, every engine that sorts as the standard asks ends with the same list ([lean/Example/Sorting.lean](lean/Example/Sorting.lean)). That an engine does so is a hypothesis of the theorem. It isn't proved for V8's steps, which lean-web has.
- **What has changed** (`Changed`, `Ground`): a page has 23,000 cells before its first script, and a click changes a few. A check looks only at these.
- **lean-web's page** (`Web/`): the operations that the web's standards ask of a host, with microtasks, tasks and timers.
- **Pages** (`Pages/`): one that only prints, one with a button, and one on lean-web's DOM, with the three engines and what browsers have that the page hasn't (`Names`, `BuiltIns`), what a console says of an error (`Errors`), the queue of promise jobs for any of them (`Jobs`), and the comparison of two scripts (`Behavior`, `Waiting`, `Certify`, `Compare`).
- **Answers that can be anything** (`Json*`, `Pages/Answer*`, `Pages/Talks`): the forms of a JSON value, the cells that stand for one in memory with its properties in any order, what stays the same when a text is read twice, and the check of a page, or of two scripts, against every answer.
- **Functions for every piece of data** (`Anywhere`, `Deeper`, `Data`, `Pieces*`, `Small`, `Loaded`): a function that calls itself can be run for no tree of any size. So each call of it is run once, with unknowns, and what it does is written down as a small program over data. A theorem says that every real call does what this program says, whatever the data are. What the program gives for every tree is then an ordinary induction. The examples are a function that prints a tree ([lean/Example/Recursion.lean](lean/Example/Recursion.lean)), and functions that make a new tree and hand it on ([lean/Example/NewObjects.lean](lean/Example/NewObjects.lean)), each with its theorem for every tree, checked by Lean's kernel alone. [docs/pieces.md](docs/pieces.md) says how to use it for a function of your own.
- **Syntax** (`Syntax/`): a typed syntax tree for all of ES2026 with Annex B, read from lean-web's parse, and printed as the shortest text that means the same. It has no theorems: what was printed can be parsed again and compared.

## What you have to trust

- **Lean's kernel.** [lean-toolchain](lean-toolchain) pins [slean](https://github.com/vjeux/slean), which is Lean 4.37.1 written in Rust, with a kernel of its own. Nobody has to take that one: Lean's own release of the same version builds everything here, too, with its own kernel (measured on Jan 1 2027, all 4,905 steps).
- **Three axioms,** `propext`, `Quot.sound` and `Classical.choice`. `lake exe facts-check axioms` goes through every theorem and definition and fails when one rests on anything else, such as `sorry` or `native_decide`.
- **lean-web's model of JavaScript and of pages:** that it runs the steps of the standard, and that the three engines do what it says they do.
- **The compiled program, for an answer of `facts-check`.** The theorems say what a yes of the check means. That it says yes is found by running it as a compiled program, and not in the kernel, which takes hundreds of times as long. So such an answer is as good as one of `native_decide`, which is refused everywhere else in this library. Where a theorem has a run in it, as in [lean/Example/Recursion.lean](lean/Example/Recursion.lean), the kernel has done that run.
- **What a tool says it takes for granted:** for a page that calls `JSON.parse` on an unknown text, `Facts.Json.ParsesJson`. It's a hypothesis of the theorem, and the tool prints it each time.

## What is missing

Nothing can be said yet of an unknown that is a BigInt, or an object that isn't JSON, so a run stops where a step looks at one. Many built-in functions stop a run when they get an unknown. Larger things are begun or planned, and the first one comes before all others:

- **React, for every page** ([spec 031](specs/031-one-version-of-a-library/spec.md)): that React DOM 19.3.1 returns the HTML that [`ReactDom.html`](lean/ReactDom/Html.lean) says, for every tree of elements, that a component returns the tree that its JSX says, for all its properties, and the same for a page in a browser. The theorem for a server has two halves. Done is the one without JavaScript: [`ReactDom/Server.lean`](lean/ReactDom/Server.lean) has a plain function for each function of React DOM that has a part in the text, and together they give `html` of every described tree ([`renderToString_html`](lean/ReactDom/Right.lean)). Open is the other one: that each of React's functions does what its plain function says. That's only tested so far. For a browser there is [the description of the nodes](lean/ReactDom/Nodes.lean) that a page has after the first render, and [what React asks of the DOM](lean/ReactDom/Update.lean) in every later one. About these two it's proved that a page has the nodes of its last tree after any number of renders, whatever was there before, and that the DOM throws no error ([`renders_right`](lean/ReactDom/Renders.lean)). The same is proved for a page that a server has sent and [`hydrateRoot`](lean/ReactDom/Hydrate.lean) takes over, with [when React reports a difference](lean/ReactDom/Differences.lean). That React's own code does what the descriptions say is only tested there, too.
- **What comes from outside** ([spec 027](specs/027-from-outside/spec.md)): answers of a server, typed text and the time beside clicks and timers, on a page that lean-web loads itself. For answers that are JSON it is begun (see above).
- **States without an end** ([spec 028](specs/028-without-an-end/spec.md)): lists of any length, and loops over them that are run once for all elements.
- **Types that hold in every run** ([spec 029](specs/029-types/spec.md)): found by a search, checked by a theorem, for every variable and property of a program.

 The [issues](https://github.com/vjeux/lean-web-facts/issues) say what would help next, and [CONTRIBUTING.md](CONTRIBUTING.md) how to go about it.

## Use it from Lean

In your `lakefile.toml`, with the [lean-toolchain](lean-toolchain) of this repository or Lean's own release of the same version:

```toml
[[require]]
name = "lean-web-facts"
git = "https://github.com/vjeux/lean-web-facts"
rev = "main"
```

```lean
import Facts.Shape

open Ecma Ecma.Machine Ecma.Notation Facts

/-- Some number is no object, whichever it is. -/
example : Shape.number.isA .object = some false := rfl

/-- Whether it is 3 depends on the number, so there is no answer. -/
example : Shape.number.isA (.lit (.number (.rational 3 1))) = none := rfl

/-- What a shape answers is so for every value that has it, in every store. -/
example {M : Model} {v : Value M} (h : Shape.number.Has v) (E : Env M) (σ : M.Store) : isAIn false E σ .object v = false :=
  Shape.isA_sound h E σ rfl
```

The build checks this example ([lean/Example/Readme.lean](lean/Example/Readme.lean)).

To read a program, change it and print it:

```lean
import Facts.Syntax.Print
import Facts.Syntax.Read
import Facts.Syntax.Walk

open Facts Facts.Syntax

/-- The tree of a script. -/
def read (text : String) : Except String Script := do
  let src := Source.ofString text
  match parseScript src with
  | .error e => .error (reprStr e)
  | .ok tree => viewOf src tree

/-- Each product of two numbers as one number. -/
def multiplied : Script → Script := mapped fun
  | .binary .mul (.num x) (.num y) => .num (x * y)
  | e => e
```

`print (multiplied p)` makes `var answer=42;print(answer)` of `var answer = ( 6 * 7 ) ; print( answer ) ;`. The build runs that, too ([lean/Example/Syntax.lean](lean/Example/Syntax.lean)).

## Build it

You need [elan](https://github.com/leanprover/elan), which brings Lean.

```
git clone https://github.com/vjeux/lean-web-facts && cd lean-web-facts
lake build
```

Two examples, [lean/Example/Recursion.lean](lean/Example/Recursion.lean) and [lean/Example/NewObjects.lean](lean/Example/NewObjects.lean), have the kernel itself run a whole script. Each of them takes a minute and a half and 18 GB of memory, and with Lean's own release five minutes and 54 GB. `lake build Facts ReactDom facts-check` builds the library and the program without the examples. What is proved of React's own files is in the library `ReactFiles`, which `lake build` leaves out: `lake build ReactFiles` takes four and a half minutes and 74 GB of memory.

The specs say what has to hold: [what it means that two scripts do the same](specs/010-observational-equivalence/spec.md), [how they are compared](specs/030-comparing-scripts/spec.md), [relations between runs](specs/020-machine-relations/spec.md), [what the library is](specs/025-facts-library/spec.md), [what a piece of a run can get to](specs/026-what-is-reached/spec.md), and [syntax and printing](specs/050-syntax-and-printing/spec.md).

MIT licensed.
