**ID**: `031-one-version-of-a-library` · **Created**: 2027-01-01 · **Status**: Draft · **Decider**: vjeux · **Owner**: facts · **Builds on**: spec 025, spec 026, spec 028, spec 030

# Facts about one version of a library

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

vjeux, Jan 1 2027, on the speed of the checks: "can we build theorems in lean that are cached and don't need to be proven again and again?" And then: "Yeah, this is what I mean, can we extend the web facts to a specific version of react so we can model what react does so nobody has to do it again and again".

A check of a page runs all the code that the page has. Most of that is a library, the same in every page that uses it. What is found out about it once can be used for each of these pages, when it is a theorem about the library's exact text.

React DOM 19.3.1 is the first one. Nothing here knows React: the same has to work for any script that many pages have.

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
- **FR8 — One theorem.** For a page with the library, the same page with the description in its place MUST show the same, whatever happens and however often: first for apps with states and events only, then for more. With it, a check of an app runs the app's code and the description, and none of the library's.

## What was measured

On Jan 1 2027, in the engine of V8, with the smallest app of lean-react-compiler (`tests/page/zero.jsx`: one component with a number, and the real React DOM 19.3.1 beside 77 lines that play the browser; 710,032 bytes) against the same app compiled:

- Until the page waits for the first time the machine takes 75,492,469 steps. 92 of 100 are about the text of the script: they look for early errors and read the names of identifiers.
- With the walks over the syntax tree in one go, which lean-web has with a proof (`Machine.run_eq`), this takes 32 seconds in place of 76.
- The whole check takes 170 seconds in place of 440, in all three engines at once.

On the same day, with a page that gets a name from a server (`answer()`), in all three engines at once. The page is rendered by React DOM 19.3.1 on a server, 302 KB, and stands beside one line that puts the name between two texts. **This isn't the stock React:** its function `escapeTextForBrowser` was replaced by one that returns its text as it is, in order to see what else stops the check. With the function as React has it, the check stops at its regular expression and says that it isn't known.

- The check said "the same for every answer" after 144 seconds. Since 671f6fe it takes 41, and the message of that commit should have said that the function was replaced.
- Loading React takes about 25 of them, in each engine.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | the part "What was measured" | review |
| FR2, FR3 | TODO a page with React DOM as a script of its own, checked from a kept configuration, and the same answer without it | proof, conformance |
| FR4 | `theorem Facts.Exact.later_call` says it for a call that changes nothing; `def Facts.Exact.Skips` is the place where it is used; TODO a fact about `jsx` of React 19.3.1, and a page whose check uses it | proof, conformance |
| FR5 | TODO | conformance |
| FR6 | TODO a check that refuses a fact about another version | conformance |
| FR7 | `def ReactDom.html` is the description of what a server writes, `lake exe react-dom-check html` holds it against React with random trees; TODO the same for events and states | conformance |
| FR8 | TODO | proof |

## Decision log

### DEC-1 — Loading first, then functions, then the description

Loading is the same for every app and needs no new kind of theorem, so it comes first. Facts about functions need the use of a call's fact in the check of a page. The description is the largest part, and the only one that makes a check as short as the app itself. Coordinator's decision, Jan 1 2027.
