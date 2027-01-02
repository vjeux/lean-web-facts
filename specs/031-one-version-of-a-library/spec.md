**ID**: `031-one-version-of-a-library` · **Created**: 2027-01-01 · **Status**: Draft · **Decider**: vjeux · **Owner**: facts · **Builds on**: spec 025, spec 026, spec 028, spec 030

# Facts about one version of a library

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

vjeux, Jan 1 2027, on the speed of the checks: "can we build theorems in lean that are cached and don't need to be proven again and again?" And then: "Yeah, this is what I mean, can we extend the web facts to a specific version of react so we can model what react does so nobody has to do it again and again".

A check of a page runs all the code that the page has. Most of that is a library, the same in every page that uses it. What is found out about it once can be used for each of these pages, when it is a theorem about the library's exact text.

React DOM 19.3.1 is the first one. Nothing here knows React: the same has to work for any script that many pages have.

Since Jan 1 2027, 15:45, this is what the whole work is about. vjeux: "Can we refocus this whole workstream on proving everything in lean-facts that we need for javascript and react." So what is proved next about JavaScript is what React's functions use (the part "How much of React there is").

## Terms

- **Library**: a script, or a part of one, whose text is known, such as `react-dom-client.production.js` of version 19.3.1.
- **Fact**: a theorem about what a library's code does, for every page that has it.
- **Description**: a small definition that does what the library does, as far as a page can see.

## Requirements

- **FR1 — Measured first.** Before something is kept, it MUST be known how much of a check's time it takes, and the numbers MUST be here, with the page, the version and the machine's steps.
- **FR2 — A page where the library is loaded.** The configuration in which a page is behind a library MUST be a fact that can be kept: `loaded` from this text, in this engine, on this page. A check of a page that begins with the library MUST go on from there, and its theorem MUST be the same as without it. Whoever made the kept configuration is not trusted: it is either computed again, or the kernel has checked it.
- **FR3 — One script or two.** It MUST work where the library is a script of its own, and SHOULD work where a bundler has put it into one script with the page. Then the functions around it are others, and the same function has another scope.
- **FR4 — What a function does.** A fact about a function of a library MUST say what a call returns, what it changes, and for which arguments, with unknowns for what the caller brings. Where the page calls it, the check MUST be able to put the fact in the place of the steps (`def Facts.Exact.Skips`). A function is named by its text and by what it can reach, so that a fact holds wherever the function is the same.
- **FR5 — Found by a program.** Facts SHOULD be proposed by a program that watches runs, and MUST be checked by one with a theorem. The best ones are those that save most steps of the pages in `tests/`.
- **FR6 — One text, one file.** The facts of a version MUST be kept together with the hash of each text that they are about, and a check MUST refuse a fact about another text. What a new version leaves as it was MAY be taken over when the functions that it is about have the same text and reach the same.
- **FR7 — The description of React.** For React there MUST be a description that a person can read in an hour, with the sentence of React's documentation beside each rule. It MUST be held against the real React with many small apps and events before anything is proved of it.
- **FR8 — Two theorems for a page that a server renders.** vjeux, Jan 1 2027: "Can we prove that react renders html from jsx elements? And just the render finction returns jsx?" So there MUST be two theorems, and the second one MUST NOT need React DOM:
  1. **React, once for each version:** for every tree of elements, `renderToString` returns exactly `html` of that tree. Where the tree has a component, React calls it with its properties and goes on with what it returns. What a component has to do for that is a hypothesis with a name.
  2. **Each page:** its render function returns this tree, for all values of its properties. That runs the page's own code and `jsx` or `createElement`, and nothing of React DOM. For a component it proves the hypothesis of the first theorem.
- **FR9 — A page that runs in a browser.** For a page with `react-dom-client`, the same page with the description in the library's place MUST show the same, whatever happens and however often: first for apps with states and events only, then for more. With it, a check of an app runs the app's code and the description, and none of the library's.
- **FR10 — What a function returns for every piece of data.** For a function of a script that calls itself, or that goes through a list, it MUST be possible to prove what it returns for all data of some form, whatever their size. This MUST NOT know React, and MUST work for a script of twenty lines.
- **FR11 — How deep and how long.** An engine has room for so many calls inside each other, and for so many code units in a String. A theorem for every tree MUST say how many levels the tree may have and how long its text may be, as a function of the tree that can be computed, so that a check of a page can show it. Its text MUST say that a real engine has less room than the model.
- **FR12 — State that stays.** For a function that can be called again and again, the fact MUST say what has to be so of the library's own variables before a call, and that it is so again after it: of a cache that grows, for example.

## What was measured

On Jan 1 2027, in the engine of V8, with the smallest app of lean-react-compiler (`tests/page/zero.jsx`: one component with a number, and the real React DOM 19.3.1 beside 77 lines that play the browser; 710,032 bytes) against the same app compiled:

- Until the page waits for the first time the machine takes 75,492,469 steps. 92 of 100 are about the text of the script: they look for early errors and read the names of identifiers.
- With the walks over the syntax tree in one go, which lean-web has with a proof (`Machine.run_eq`), this takes 32 seconds in place of 76.
- The whole check takes 170 seconds in place of 440, in all three engines at once.

On the same day, with a page that gets a name from a server (`answer()`), in all three engines at once. The page is rendered by React DOM 19.3.1 on a server, 302 KB, and stands beside one line that puts the name between two texts. **This isn't the stock React:** its function `escapeTextForBrowser` was replaced by one that returns its text as it is, in order to see what else stops the check. With the function as React has it, the check stops at its regular expression and says that it isn't known.

- The check said "the same for every answer" after 144 seconds. Since 671f6fe it takes 41, and the message of that commit should have said that the function was replaced.
- Loading React takes about 25 of them, in each engine.

On the same day, with React 19.3.1 and React DOM 19.3.1 as npm has them, in Node 26.15.1: 347 `div` elements in each other, each with a text before the next one, in a new process. `renderToString` returns 346 of them, and throws no error. With 346 it returns all. React catches the error that the stack is full, and goes on with an empty stack, but sometimes at the wrong place. So the first sentence of FR8 is false for a tree that is too deep, and FR11 is a part of it.

## How much of React there is

Measured on Jan 1 2027 with React 19.3.1 in Node 26.15.1, by V8's own count of what runs. For a server, `node tests/react-dom/runs.js <node_modules>` renders 20,000 random trees of the kind that `ReactDom.html` describes, and with `components` behind it some with hooks, too. In a browser it was jsdom with 400 trees of that kind, each rendered, changed four times and taken away.

| What is rendered | Functions with a name that run | Lines that run |
|---|---|---|
| on a server, trees without components | 53 of 192 | 1,163 |
| on a server, with function components, hooks, `memo`, `forwardRef` and a context | 15 more | 204 more |
| `react` and `react/jsx-runtime`, without components and with them | 4 and 15 | 38 and 81 |
| in a browser, the first render of a tree without components | 139 | 2,067 |
| in a browser, when that tree changes | 7 more | 415 more |
| in a browser, with states, effects, refs, a context and clicks | 61 more | 938 more |

**On a server five functions call each other:** `renderElement`, `renderNodeDestructive`, `retryNode`, `renderChildrenArray` and `renderNode`. The others are called by these and come back, or run once for a whole page. Seven have a loop with `for`, and three one with `for…in` over the properties of an element.

**What they use of JavaScript:** `push` in 11 functions; `hasOwnProperty` by `call` in 5; `test` and `exec` of regular expressions; `charCodeAt`, `slice` and `toLowerCase` of a String; `splice`, `slice`, `indexOf` and `forEach` of an Array; `Map` and `Set` with `get`, `set`, `add`, `delete`, `clear` and `forEach`; `isNaN`; with components `bind` and `toString(32)`. In a browser `has` of a `Map`, `Object.keys`, `pop`, `delete` and `instanceof` come in addition.

**What they ask of a page in a browser:** `createElement`, `createTextNode`, `appendChild`, `insertBefore`, `removeChild`, `setAttribute`, `removeAttribute`, `textContent`, `addEventListener`, `getRootNode`, `ownerDocument`, `nodeType` and `nodeName`.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | the part "What was measured" | review |
| FR2, FR3 | TODO a page with React DOM as a script of its own, checked from a kept configuration, and the same answer without it | proof, conformance |
| FR4 | `theorem Facts.Exact.later_call` says it for a call that changes nothing; `def Facts.Exact.Skips` is the place where it is used; TODO a fact about `jsx` of React 19.3.1, and a page whose check uses it | proof, conformance |
| FR5 | TODO | conformance |
| FR6 | TODO a check that refuses a fact about another version | conformance |
| FR7 | `def ReactDom.html` is the description of what a server writes, with `def Facts.escapeUnits` for a text (`theorem Facts.escapeText_units`: the same on the text of Lean), `lake exe react-dom-check html` holds it against React with random trees; `def ReactDom.Page.nodes` says which nodes a page has after the first render, `lake exe react-dom-check page` holds it against React in jsdom, and `lean/Example/ReactNodes.lean` has examples; `def ReactDom.Page.Root.render` says what React asks of the DOM in each render, `def ReactDom.Page.Op.on` what the DOM does then, `lake exe react-dom-check updates` holds both against React in jsdom, and `lean/Example/ReactUpdates.lean` has examples; `def ReactDom.Page.parse` says which nodes the parser of a browser makes of what a server has written, `def ReactDom.Page.hydrateRoot` what React does with these, `lake exe react-dom-check hydrate` holds both against jsdom and React, and `lean/Example/ReactHydration.lean` has examples (DEC-12); `def ReactDom.Elements.jsx` and `def ReactDom.Elements.createElement` say which element React makes of some arguments, and `def ReactDom.Elements.nodeOf` what React DOM sees in it, and `def ReactDom.expand` which tree without components that is, when it's known what each component returns; `def ReactDom.Elements.cloneElement`, `def ReactDom.Elements.isValidElement`, `def ReactDom.Children.mapChildren` and the other functions of `lean/ReactDom/Children.lean` say what these return; `lake exe react-dom-check elements` holds all of these against React with a call for each line of the functions and with random ones; `theorem ReactDom.Elements.jsx_right`, `theorem ReactDom.Elements.createElement_right` and `theorem ReactDom.Elements.cloneElement_right` say of the description which element it gives, for all properties, `theorem ReactDom.Elements.cloneElement_keeps` that it keeps the type and the key when `config` has no key, `theorem ReactDom.Elements.missing_undefined` that an argument that isn't there is *undefined*, and `theorem ReactDom.Elements.isValidElement_iff` and `theorem ReactDom.Elements.isValidElement_else` what an element is, and `lean/Example/ReactElements.lean` has examples; `theorem ReactDom.Children.map_right`, `theorem ReactDom.Children.map_nothing`, `theorem ReactDom.Children.map_flat` and `theorem ReactDom.Children.map_ends` say of it what a page's function gets from `Children.map` and what comes back, `theorem ReactDom.Children.toArray_right`, `theorem ReactDom.Children.toArray_ends`, `theorem ReactDom.Children.count_right` and `theorem ReactDom.Children.count_ends` what `toArray` and `count` give, and `theorem ReactDom.Children.map_keys`, `theorem ReactDom.Children.map_keys_one` and `theorem ReactDom.Children.toArray_keys` when the keys in it are different from each other (DEC-10), and `lean/Example/ReactChildren.lean` has examples; `def ReactDom.Hooks.useState` and its like say what each hook gives on a server and what it keeps, `def ReactDom.Hooks.renderWithHooks` how a component runs, again when it has set one of its states, and `lake exe react-dom-check hooks` holds them against React's own `renderWithHooks`; `theorem ReactDom.Page.renders_right`: after any number of renders the page has the nodes of the last tree, and the DOM throws no error (DEC-9); `def ReactDom.Client.render`, `def ReactDom.Client.flushSync`, `def ReactDom.Client.performWorkUntilDeadline` and `def ReactDom.Client.click` say what React does in a browser with components that have states, and when, and `lake exe react-dom-check apps` holds what happens in small apps against React in jsdom, in one by hand for each rule and in random ones (DEC-11 says what is compared and what isn't), and `lean/Example/ReactApps.lean` has examples (DEC-11); TODO updates within a render, `memo`, effects, contexts, refs, fields, portals, errors, `Suspense`, transitions, other events than a click, and a page from a server with components, each of which has its place in `lean/ReactDom/Client` | conformance |
| FR8 | `theorem ReactDom.Server.renderToString_html`, the half without JavaScript: the functions of `ReactDom/Server.lean`, one for each of React DOM's that writes something for a tree without components, give `html` of every tree that is described; `lake exe react-dom-check functions <node_modules>` holds each of them against React's own; `theorem ReactFiles.Jsx.jsx_right`: React's own `react-jsx-runtime.production.js` is loaded, and for every type and all values its `jsx` returns in every run the element that `def ReactDom.Elements.jsx` describes, when the properties have some of four names and there is no key; `theorem ReactFiles.Jsx.jsx_key_right` with any String as the key; `theorem ReactFiles.Jsx.jsx_returns`: there is such a call; `theorem ReactFiles.Jsx.jsxs_right` and `theorem ReactFiles.Jsx.jsxs_key_right`: the same for `jsxs`, which is the same function; TODO `jsx` for properties with any names, and `createElement`; TODO that React DOM's code does what the functions of `ReactDom/Server.lean` say; TODO the theorem for a page's render function | proof, conformance |
| FR9 | the half without JavaScript, for trees without components: `theorem ReactDom.Page.renders_right` (DEC-9); `theorem ReactDom.Client.setInitialProperties_is` and `theorem ReactDom.Client.updateProperties_is`: React's functions for the properties of an element, as plain functions, ask for what the description says; `def ReactDom.Client.workLoop` and `def ReactDom.Client.commitRoot` are its functions that make and commit fibers, also for components with states (DEC-11), and `lake exe react-dom-check fibers` compares what `def ReactDom.Client.render` asks for with `def ReactDom.Page.Root.render`; `theorem ReactDom.Client.skips`: when the properties of a component are the very object of before, and it has no update, has read no context and has caught nothing, the description does in this step what it does for all that is skipped, whatever the functions of the page do (one direction: that it skips nothing else isn't said); `theorem ReactDom.Client.Tree.Works.workLoop`: the loop of a render gives what a recursion gives that begins a fiber, does those in it and completes it, and `theorem ReactDom.Client.Tree.Works.built`: what comes out of that is a tree, with each part of the page in it once; `theorem ReactDom.Client.Tree.reconcile_gives`: which fibers stay when the children of a fiber change, which are moved and which go, is what `def ReactDom.Client.Tree.fatesOf` says of lists, for every kind of component; `theorem ReactDom.Client.Tree.begun` and `theorem ReactDom.Client.Tree.completed`: what `beginWork` and `completeWork` do with a fiber is what that recursion needs, for every page whose components leave the tree alone while they render; `theorem ReactDom.Client.Tree.mutation_begun`, `theorem ReactDom.Client.Tree.layout_behind`, `theorem ReactDom.Client.Tree.passiveUnmount_begun` and `theorem ReactDom.Client.Tree.passiveMount_behind`: each of the four phases of a commit does the same as the turns of all fibers that the render has begun, in the order that the theorem says; `theorem ReactDom.Client.Tree.Built.shown` and `theorem ReactDom.Client.Tree.commitRoot_shown`: what a render makes is such a tree as the next render begins with, and behind the commit it's the one of `root.current` (DEC-17 says how all of this is used, and what it leaves open; `lean/Example/ReactCounter.lean` is an app that goes through it); for a page that a server has sent (DEC-12) `theorem ReactDom.Page.parse_html`, `theorem ReactDom.Page.renders_alike`, `theorem ReactDom.Page.render_known`, `theorem ReactDom.Page.hydrated_taken`, `theorem ReactDom.Page.hydrated_asks`, `theorem ReactDom.Page.hydrated_renders`, `theorem ReactDom.Page.difference_right`, `theorem ReactDom.Page.server_right`, `theorem ReactDom.Page.hydrate_none` and `theorem ReactDom.Page.server_none`; TODO the same with components, `useId` and `<Suspense>`, a click before React is there, and that lean-web's parser does what `parse` says; TODO the proof that both ask for the same, and that React's code does what these plain functions say | proof |
| FR10 | `theorem Example.Recursion.render_prints`: for every tree, a call of a function that calls itself twice returns the tree's text. The kernel alone checks it, from the script's text on. `theorem Facts.Pieces.pieces_right`: when the check says yes to some plans, a real run gives for all data what the small program of these plans gives (DEC-3, DEC-4), with new objects, with cells that the piece changes, with Arrays and objects of any size that it changes, and for a piece that is a round of a loop; `theorem Facts.Pieces.Gives.of_steps`: what somebody has proved about the steps of an algorithm of the standard says what a call of it gives there; `theorem Example.NewObjects.page_prints`: functions that return objects that they have made, and hand one to another function, for every tree; `theorem Facts.Pieces.run_small` for the program as a person reads it; `theorem Facts.Pieces.Loaded.call_loaded` for every real call of a function of a loaded script, and `theorem Facts.Pieces.Loaded.call_put`: there is such a call for all data. Of an Array of any length, in the standard's own steps: `theorem Facts.Elements.element_value`, `length_value` and `above_value` for `xs[i]`, `xs.length` and what it inherits, such as `xs.push` (`lean/Example/Reading.lean`), and `theorem Facts.Elements.defines_other`, `defines_element` and `defines_next` for what it gets, with `theorem Facts.IndexText.reads_index`: the parser reads the text of every index as that number, and `theorem Facts.Elements.push_gives`: `xs.push(…)` with any number of values puts them behind the elements and returns the new length (`lean/Example/Pushing.lean`); TODO a function that pushes to an Array, and one with a loop, each with its theorem for every tree | proof |
| FR11 | `def Example.Recursion.Tree.depth` and the length of `def Example.Recursion.Tree.html` are the conditions of `theorem Example.Recursion.render_right`, and its text says that a real engine has less room; TODO the same for React | proof |
| FR12 | TODO | proof |

## Decision log

### DEC-17 — What React changes in place is a tree, and that's proved once

React has no tree. It has fibers that point at each other, at most two for each part of a page, and its loops go along these pointers and change them meanwhile. But what one wants to know of a page is about its tree: which component goes on with its state, in which order effects run, what comes to the page. So `lean/ReactDom/Client/Tree` says once what the pointers stand for, and from there on a proof about a page is an induction over a tree.

- **The tree** is an `inductive ReactDom.Client.Tree.Row`: some fibers beside each other, each with a row in it. It has only their numbers, and what is in a fiber is looked up in the store. `structure ReactDom.Client.Tree.Shown` says what is so between two events: all pointers are right, each part of the page is there once, and where a part has two fibers they have the same key, type and node.
- **A render is a recursion** (`inductive ReactDom.Client.Tree.Works`): begin a fiber, do those in it, complete it, do those behind it. `theorem ReactDom.Client.Tree.Works.built` wants to know of one fiber at a time what its beginning and its end do (`structure ReactDom.Client.Tree.Begun`, `structure ReactDom.Client.Tree.Completed`), and says what the whole render has made. What else somebody wants to know of each fiber goes through the same induction (its argument `Q`).
- **A commit is four lists of turns.** A fiber has its turn behind those in it, but for what has gone: there parents come first. In the phase of `useLayoutEffect` a fragment comes before what is in it. In the phase that changes the DOM, and in the one that cleans up `useEffect`, a fiber has one turn before and one behind.
- **From one event to the next:** `structure ReactDom.Client.Tree.Rest` is the page at rest. `theorem ReactDom.Client.Tree.Rest.next` goes from there through a render and its commit to the next one, and `theorem ReactDom.Client.Tree.Rest.asWas` through all that changes no fiber but in its lanes, such as a handler.
- **What is asked of a page:** that a component leaves the tree alone while it renders (`def ReactDom.Client.Tree.CalmIn`). `theorem ReactDom.Client.Tree.calm_page` shows that for every page whose functions are made of calls of `useState`, `useReducer`, `flushSync`, setters and each other. In a commit no function of a page runs as yet (`theorem ReactDom.Client.Tree.commit_calm`).
- **Who describes more** adds one proof for its piece: another kind of fiber one of `Begun` and one of `Completed`, another hook a case in `lean/ReactDom/Client/Tree/Calls.lean`, and effects and refs have to show that they leave the fibers as they are in a commit (`structure ReactDom.Client.Tree.CommitCalm`).

What it leaves open:

- It's about a component, the root, an element, a text and a fragment. Nothing is said of a fiber of another kind, of a render in which something is thrown or a context has changed, and of what is hidden.
- It goes from the recursion to the loop: when the recursion comes to its end, the loop gives the same. That each run of the loop is such a recursion isn't said, nor that a render comes to its end.
- A phase does the same as the turns of all fibers that the render has begun. It needn't come to each of them: where no flag says that there is something to do, the turns would do nothing.
- While a render is at work nothing changes of what is shown, but `return` of such a fiber can point at the new tree already. So the old one isn't `Shown` in the meantime.
- When two children of before have the same key, React finds only the last of them, and the other one can stay on the page though no fiber of the new tree stands for it. Of such a one the theorems only say that another child had its key.

*What else was looked at:* an invariant for each of React's loops, which would have said the same of the pointers each time. And a second description with trees in the place of the pointers: `lean/ReactDom/Update.lean` is one for pages without components (DEC-9), and with hooks, lanes and effects it would have been a second React. Proposed in #51, Jan 2 2027.

### DEC-12 — A page from a server is taken over as it is, or thrown away

For a tree without components, three plain functions say what happens from the server to the last render: `def ReactDom.html` writes the text, `def ReactDom.Page.parse` is what the parser of a browser makes of it, and `def ReactDom.Page.hydrateRoot` what React does with these nodes. A later render is `def ReactDom.Page.Root.render`, as on every page. Proved of these, and not of React's code, is:

- **The parser loses nothing and adds nothing** (`theorem ReactDom.Page.parse_html`): it makes the nodes that `nodes` says, with a comment between two texts beside each other.
- **The same tree** (`theorem ReactDom.Page.server_right`): React reports no difference, asks for nothing, and has the nodes that were there. After any later renders the page has the nodes of the last tree. React asks for the same as after `createRoot`, with other numbers for the nodes (`theorem ReactDom.Page.hydrated_asks`), since a render never looks at these (`theorem ReactDom.Page.renders_alike`).
- **Another tree** (`theorem ReactDom.Page.server_none`): React reports no difference exactly where the tree takes the nodes of the server's one, or only those at its beginning. `def ReactDom.Tree.Accepts` says which nodes a tree takes. It passes over attributes, elements in the place of a text that is the same, elements that stand in addition at the top of the page, and a text right in an element with `suppressHydrationWarning`. What is left over at the top behind the last node that it takes doesn't count, whatever it is, so *null* is no difference on any page. React leaves all of this on the page as the server has sent it. *NaN* alone is a difference on every page, since React asks with `!==` whether it got another tree.
- **After a difference** (`theorem ReactDom.Page.difference_right`): React does what a new root does. Nothing of the server is left, and the page is the one of a first render.

What isn't said, or is said with a condition. `lean/Example/ReactHydration.lean` has a tree for nearly each of these, with what happens to it:

- **Trees that the parser changes** (`def ReactDom.Tree.fits`): an element or a text that can't stand where it is, such as a `<p>` in a `<p>`, a `<tr>` right in a `<table>` or a word in one. In a few places it could, and `parse` doesn't know: an `<a>` in a cell of a table in another `<a>`. Then a tag with capital letters, since React doesn't know that a `BR` is a `br`; U+000D or U+0000 in a text or in the value of an attribute; and a `<pre>` whose content isn't one text and begins with a line break.
- **Elements with rules of their own** (`def ReactDom.Page.Parser.unread`): fields, scripts, `<template>`, `<iframe>`, `<svg>` and others, then `<rt>` and its like, and so every ordinary `<ruby>`, and `<details>`, of which a browser closes one when two that are open have the same name.
- **Trees that were never held against React:** the check takes those that are described and also hold to `def ReactDom.Tree.isOnPage`, which leaves out a `ref`, functions that a form runs, `is`, and a property with the name `hasOwnProperty`. The theorems don't ask for it, and for such a tree they say what the descriptions do, and React does something else: it throws an error for `<p ref="b">a</p>` (#284), and one in the render behind `<div hasOwnProperty="abc">`.
- **Where "exactly" ends:** it's about the trees that are described and the pages that `parse` gives. React also passes over a hidden `<input>` wherever it stands, and doesn't look at what is left over in a `<button>` or a `<form>`. `parse` reads none of these, and `html` doesn't describe them.
- **Attributes that a server and a browser don't have alike** (`def ReactDom.Tree.hasSameAttributes`): those that only a server writes, such as `muted`, and those with a namespace, such as `xmlLang`, which the parser doesn't give one. A page with these is taken over, and React asks for the same later as after `createRoot`, but it isn't said what the page has then: a changed `xmlLang` stands beside the one of the server.
- **Later renders** are those of trees whose keys are different and whose properties are for different attributes (`Tree.Proper`, as in DEC-9), and the attributes of an element can be in another order. The page is compared without its comments, wherever they are: when the texts of `a<!-- -->b` go, React leaves the comment, and it stays alone. When one text takes their place, it goes, too.
- **Which node a text is:** where one text is all that an element has, React has no fiber for it. When another one comes, React writes it into the text node that is there, also into the server's (`setTextContent`, line 1420). The description only says that the element has another content (`Op.content`), and puts a text without a number there, as after `createRoot`. What one sees is the same. Nothing is said of who holds on to the text node itself, such as a selection or a `MutationObserver`.
- **What else a server or a browser can change:** half of a surrogate pair isn't there any more in the bytes of a server. Browsers have a limit for how many elements are inside each other, WebKit also has one for the length of a text, and under a Content-Security-Policy a browser empties `nonce`.

**Why there is a second parser:** lean-web has all of the standard's, as algorithms that its machine runs, and a theorem about these for every tree needs the base of spec 040. `parse` has the states that the text of a server comes through, and gives nothing where the standard does more than put an element into the current one. So it can be held against a real parser, and says nothing of a page that it doesn't know.

Left for later: components, `useId`, `<Suspense>`, where React gives up only a part of the page, and a click before React is there. Proposed by the owner of this part, Jan 2 2027.

### DEC-11 — Components in a browser are described by what React keeps

React changes its fibers in place, and much of what one sees of a component comes from that. After an update that has changed something, for example, setting the same state once more renders the component one more time, and only then no more: React keeps two fibers for a component, and only one of them has learned that the update is done. So the functions of `lean/ReactDom/Client` keep what React keeps, and each stands beside its line.

- **Objects have a number.** React skips a component when its properties are the very object of before, and when it has no update, has read no context and has caught nothing. It compares states by `Object.is`. So a value (`def ReactDom.Client.objectIs`) is what React sees in it, and for an object also which one it is. What a page's functions do is an argument (`ReactDom.Client.Page`). So a theorem can speak of every page.
- **Three ends.** A function of the description comes to its end with a value, or something is thrown, and then what has happened until then stays, or nothing is said (`def ReactDom.Client.stops`). Where a rule is missing, nothing is said.
- **No function is in itself.** The page calls React and React calls the page. So React's functions get the page as an argument, and a page is made for so many calls in each other (`def ReactDom.Client.pageOf`). A loop for which nobody knows a bound goes round 1,048,576 times at most. While React renders what can't wait, it has set a variable with which another call for that does nothing (`theorem ReactDom.Client.flushSyncWork_again`), and so it's written as nothing there. That the variable stays set while the page's functions run is read off React's code and not proved.
- **The order is a part of it:** which function of the page is called when, and which operation of the DOM comes when.
- **A place for everything.** Each kind of thing has a file: effects, contexts, refs, `memo`, errors, `Suspense`, transitions, events and hydration. Their functions are called at the places where React calls them, also as long as they say nothing. Two aren't yet, since nothing comes to these places: `hydrateRoot` for components (DEC-12 is about trees without them), and `captureCommitPhaseError` for what an effect or a ref throws.
- **How it's compared:** apps in a small language (`lean/ReactDom/Client/Try/Language.lean`), which React runs and the description, too. A list says which features have rules already, and the random apps have these. The language itself is held against JavaScript by random scripts in which nothing is rendered, and where the description doesn't know a rule of JavaScript, it says nothing.
- **What is compared:** in order, each call of a function of the page, with what it got and what it gave or threw; what each hook gave; each operation of the DOM for which `tests/react-dom/apps.js` listens, among them the two ways in which a text comes into an element; and the nodes of the container after each event. A person reads that. The check compares more: everything that the app has made in between, with what is in it, and for a function where in the app it is; everything that it gave React; which object it is where a person reads a name; how many arguments there were; and what an event said then. What the app keeps for itself, in a variable or in an object, comes to light when it's used.
- **What isn't compared:** what `this` is in a call, what React reads of the page, and two things that it does beside a handler: `onclick = …`, which it sets for `onClick`, and the listeners that it adds to single nodes. An app with more than 5,000 calls of its functions is left out, and the check says of how many that is so.

*What else was looked at:* the trees without pointers of `lean/ReactDom/Update.lean`, where each component has the lanes of both its fibers. Hooks, updates that wait and what is thrown in a render all need to know which fiber they are in, so that would have been a second description of the same. Proposed in #51, Jan 2 2027.

### DEC-10 — `Children.map` can make the same key twice

React puts the keys of the elements that `Children.map` and `Children.toArray` return together from the keys of the children and their places, so that they stay different from each other. Are they, when no two children in an Array have the same one? Not always, and **no page has to write an unusual key for that.** `toArray([<i/>])` gives an element with the key `.0`, and `map("x", () => [<i/>])` one with the key `.0/.0`. Put these two into one Array, and map the first one to `[<i/>]` and the second one to itself: then `.$.0/.0` is there twice. React has made all of these keys.

`theorem ReactDom.Children.map_keys` says it for the description of React (`lean/ReactDom/Children.lean`), and needs two conditions more:

- **No key of a child has `/.` in it.** React makes such keys itself: for what a function returns in an Array, and for an element to which the function gives a key. So the children that one `Children.map` has made can break this in the next one. A page can write such a key, too: `[<i/>]` for a child with the key `a` and a child with the key `a/.0` that is returned as it is both get `.$a/.0`.
- **An element that the function returns alone has no key that begins with a point,** unless the child has the same one. For two texts, `<b key=".1"/>` for the first one and `[<i/>]` for the second one both get the key `.1/.0`. React makes a key like `.1` itself: `toArray([<i/>, <i/>])` gives it to the second element.

These and all other conditions are about the calls that are made, each with a child and its own number, and about no other ones. So they can be shown of `(_, i) => cloneElement(xs[i], …)` over `xs`, too, which returns its child only because of this number.

The theorem speaks of elements. **A portal keeps its key,** so two portals with the same one, each in an Array of its own, still have the same one behind `toArray`. That needs no unusual key.

`lean/Example/ReactChildren.lean` has each of these, and React 19.3.1 does the same. In the next render React takes two children with the same key for one, and then what belongs to the other one can stay on the page for ever.

- **What needs no condition on the texts of the keys:** `Children.toArray`, and `Children.map` with a function that returns one thing for each child and gives it no key but that of the child, such as `child => <li>{child}</li>` (`theorem toArray_keys`, `map_keys_one`).
- **How it's proved:** a key is put together from two halves with a slash between them, and the second half begins with a point (`lean/ReactDom/Keys.lean`). Without a `/.` in the name of a child, the first or the last `/.` in the key is where the halves meet, so the name can be read back.

Proposed by the owner of this part, Jan 2 2027.

### DEC-9 — A later render gives the same page as a first one

`theorem ReactDom.Page.renders_right`: render any trees into a container, one after the other. Then it has the nodes that `ReactDom.Page.nodes` says for the last tree, whatever was in it before and however the trees have changed, and no operation of the DOM throws an error. This is about the description of React and that of the DOM, and has no JavaScript in it.

- **Which trees:** no two children of a list have the same key, and no two properties of an element are for the same attribute, such as `className` and `class` (`Tree.Proper`, which can be computed). Without either, React itself leaves another page than after a first render: `lean/Example/ReactUpdates.lean` has both.
- **What can differ:** the order of the attributes of an element, and nothing else. `outerHTML` shows that order.
- **How it's proved,** in the order in which React works: which fibers stay (`Plans.lean`), what the first pass makes (`Renders.lean`), that the moves end in the right order and `insertBefore` always finds its node (`Moves.lean`), that an element gets the attributes of its last properties (`Attributes.lean`), and what the second pass leaves (`Commit.lean`).

Proposed by the owner of this part, Jan 1 2027.

### DEC-8 — What React does in a browser, in four parts

1. **The first render:** which nodes the page has afterwards, as a plain function of the tree (`def ReactDom.Page.nodes`). Two texts beside each other are two nodes, and what was in the container before is gone.
2. **A later render:** which of these nodes stay, and in which order React makes, moves and removes the others. What a visitor sees depends on it, since a field keeps its text and the focus only as long as its node stays. That every later render leaves the nodes of the last tree on the page, whatever was there before, is a theorem about this description alone.
3. **Components:** their states, effects and refs, in React's order.
4. **The proof** that React's code does what the description says, over the facts about the DOM's operations. It comes last, and needs pieces that change cells (DEC-4, DEC-5), since React changes its Fibers in place.

The trees are those of the server's description. It leaves out what the DOM does in a way of its own for some elements: fields, scripts, styles, images and what belongs into the head. Proposed by the owner of this part, Jan 1 2027.

### DEC-1 — Loading first, then functions, then the description

Loading is the same for every app and needs no new kind of theorem, so it comes first. Facts about functions need the use of a call's fact in the check of a page. The description is the largest part, and the only one that makes a check as short as the app itself. Coordinator's decision, Jan 1 2027.

### DEC-2 — The two theorems meet where React calls a component

The first theorem is about React alone, and each page's theorem about the page alone. They meet in one statement about a function `f` of the page:

> From every real state in which `f` is, a call of `f` with values that stand for these properties comes back with a value that stands for this tree, and every cell that was there is as it was.

In the description a component is an element of its own (`Node.component`), and `def ReactDom.expand` puts what it returns in its place. What a function returns can depend on its properties, and on where it is: on the value of each context there, and on the place from which `useId` makes its names (`structure ReactDom.Place`). It may not depend on anything else, and may not change anything that another component reads. A page with a component that does gets no theorem from this.

That is the hypothesis about a component, and it has a name, so that it can be proved in any way: by a check of the component's code, by a proof in Lean, or as a result of a compiler. It is the same statement as for every other function that only returns something (DEC-4). First come components that read only their properties. Hooks come after them, each as a fact of its own: on a server `useState` returns the state at the beginning, `useContext` the value of the closest provider, `useMemo` what its function gives, `useEffect` nothing, and `useId` the next name.

### DEC-3 — What a piece of code does is read off it as a small program over data

There is a run with unknowns for each case that the code tells apart. From these runs a small program is written down, which has no machine in it, and no store: *ask this question about these values*, *this value is that operation of those*, *take this value apart*, *call that function with these values*, *give this*. It has a plain meaning in Lean, as a function with a number of steps, and it gives nothing where nothing is known: a tree that is too deep, a text that is too long, a tag that isn't described. Then a theorem about a function has two parts:

1. **The machine does what the program says.** Whenever the program gives a result for some data, a real call with values that stand for these data comes back with values that stand for the result. This is checked by a program with a proof, which goes through the runs. Who wrote the small program down isn't trusted. For a small script Lean's kernel can do this check itself.
2. **The program gives what the description says.** That `html` of every tree is what it gives is an ordinary proof by induction over the tree. The kernel checks it, and nothing in it knows JavaScript.

*Why.* The runs are long and dull, and a computer can do them. What is interesting about a function is the induction, and that is best done where nothing else is in the way. The small program is also of use for itself: two versions of a library can be compared by it, and whoever wants another description proves it about the same program. And only the first part knows how the machine works. Turning code into functions of a logic in this way is known for machine code (Myreen and others, *decompilation into logic*).

*What else was looked at.* To put the description into the check of the runs would need one check for each description, and a page or a library could only be proved to do what somebody had written down before. To prove React's functions by hand over the steps of the standard, as lean-web does for operations such as `Get`, is a long proof for each of them, and one that has to be done again for the next version. A second interpreter of JavaScript that is proved to agree with the steps would make all runs shorter. Nothing here stands in its way, and it can come later.

### DEC-4 — The form of a fact about a piece

A **piece** is a part of a run that begins with some activations on the top of the stack and ends when these have returned: a call of a function, or the rest of a call from the beginning of a round of a loop on. What is said of it:

- **Where it begins:** a small state, with unknowns. Some cells in it may change, and the others stay.
- **Where it ends:** the value that it returns, the same small state with other unknowns in it, and the small program that says what these are.
- **The theorem:** take any real state that is the small one with values in the place of its unknowns, with any activations and any contexts below. If the small program gives a result for these values, the real run comes to the end of the piece, with this result in it. Every real cell that isn't one of those that may change is as it was, whoever has it.

So a caller needs to know nothing of what a function does inside. Where the run of the caller comes to the call, its state has to be the one where the piece begins, with the caller's own values in the place of the unknowns: a check finds that, cell by cell, for the few that changed. Then it goes on behind the call, with new unknowns.

The same form serves a function that calls itself, a function of a page that React calls, and a page that calls React. What may be below is what `Facts.Exact.ends_right` allows already, for the activations. For the contexts it's new, since a real stack has many where the small one has one. Nearly no step looks further down than the running context. Who makes a function asks for the topmost one that has a script, and that is refused only when none of the piece's own contexts has one (`def Facts.ownScript`, `lean/Example/Deeper.lean`).

### DEC-5 — Data stand in cells that nobody changes

The data of a theorem are a plain inductive type: a value without parts, an object with names, a list. A real value **stands for** such a thing when its object has exactly these properties, each with a value that stands for the part. For a list it's an Array with exactly these elements, without a hole and without another property (`inductive Facts.Pieces.Stands`; `lean/Example/Data.lean` compares it with the Array that the standard's own operations make). What is the same object may be there twice.

The cells of the data are no part of the small state, and none of them may be one that the piece changes. So they are as they were all the time, and nobody has to look at them again. An unknown of the small state is one of these values, and no step has looked at it. Where a piece needs to know more, it's taken apart where the piece begins: one run for each form that it can have, with an object in the small state whose parts are unknowns again. A piece can begin in the middle of a function, too. So nothing has to be replaced in the middle of a run.

*Why at the beginning only.* To put an object in the place of an unknown in a running state means to look through all of it. The state where a piece begins differs from the loaded library in a few cells only.

What a library keeps and changes, and whose size nobody knows, such as an Array that it pushes to or a cache, is a **thing** (`structure Facts.Pieces.Thing`). Its cells aren't in the small state. There it's a value that is only passed on, and beside it stands what is in it, as data: for an Array the list of its elements. A step that looks into it or changes it is a call of an algorithm of the standard, such as `push`. What that does is a theorem for every list, and with `theorem Facts.Pieces.Gives.of_steps` the algorithm is a piece like every other one, whose plan nobody needs. So no step of the run with unknowns has to know of such a thing, and whoever proves something about one more algorithm can add it.

*What else was looked at:* a cell in the small state of which some properties are unsaid (spec 028 DEC-1). Then more steps run by themselves. But a `Map` keeps its entries in a List, and in a List nothing can be unsaid. And a `push` would still need its own theorem.

### DEC-6 — Recursion is an induction over the steps of the small program

The theorem is proved for all pieces of a library at once, by induction over the number of steps that the small program takes: where it calls a piece, that one takes less, so what is said of it is already so. Nothing has to be said about the size of the data there, and functions that call each other are no other case. That the small program comes to an end for every tree is a part of the second half (DEC-3), where the tree is there to do the induction over.

A loop is a piece that begins with a round and ends with a call of itself. It's the form of spec 028 DEC-5 with a call in the place of *again*.

### DEC-7 — In which order

1. A function that calls itself and returns a String, over objects with a fixed set of names: 15 lines of JavaScript, no list, no Array that changes. It needs the form of DEC-4 without cells that change.
2. Functions that return new objects, and then pieces that are pushed to an Array.
3. Children in an Array, with a loop.
4. React's functions, from the leaves up.

Proposed by the owner of this spec, Jan 1 2027.
