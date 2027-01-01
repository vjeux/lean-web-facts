**ID**: `027-from-outside` · **Created**: 2027-01-01 · **Status**: Draft · **Decider**: vjeux · **Owner**: pages · **Builds on**: spec 020, spec 025; lean-web specs 014, 020

# What comes from outside

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

vjeux, Jan 1 2027: "Did you only do clicks or also all the wiring for any event like http requests, timers, mutation observer". Until then it was clicks. A page waits for many things: a visitor, a timer, an answer, the next frame. They come in an order that nobody knows, and bring values that nobody knows.

And of the answers of a server: "This is the exciting part, parsing bugs is the #1 source of errors in practice, we could make it safe with this". An answer can be anything. A page that takes a field for granted breaks at the first answer that doesn't have it. So there are two questions about a page, and one run with unknowns is behind both: do two pages show the same whatever comes, and can anything that comes break this one?

## Terms

- **Choice**: what happens next, and with which values. lean-web's host asks for it, and a run has a list of them.
- **Event**: a choice that is possible where the page waits.
- **Answer**: what a server sends: a status, headers, and a body that can be any sequence of bytes.
- **JSON value**: what `JSON.parse` can return: *null*, a Boolean, a Number, a String, an Array of these, or an ordinary object whose own properties have these, all of it new, without an accessor and without a function.

## Requirements

- **FR1 — The page is lean-web's.** vjeux, Jan 1 2027: "Can we use lean-web instead of your standalone page with the browser." A page MUST be what lean-web makes of an HTML text: its parser, its DOM, its scripts in their order, its event loop. Nothing of a browser MAY be written by hand here but what lean-web doesn't have yet. Each such piece MUST be in a list with the text that it stands for, and MUST go when lean-web has that.
- **FR2 — Every event that is possible.** Where a page waits, the check MUST know all events: what the visitor can do to each element, the timers that are set, the tasks that are queued, the answers that are awaited, the next frame, and that time passes. It MUST try each of them, and MUST say no when one is possible that it doesn't know. An event that can't happen SHOULD NOT be tried, and that it can't MUST be proved: a button that isn't shown can't be clicked with a mouse.
- **FR3 — Every order.** The theorem MUST speak of every list of choices. Where a standard says which of two things comes first, such as two timers with the same delay, the check MAY use that.
- **FR4 — Values that nobody knows.** The time, a random number, a typed text, and an answer are unknowns. The time never goes back. What a page computes of them is the same term on both sides.
- **FR5 — JSON as it is asked.** What `JSON.parse` returns for an unknown text MUST be an unknown that gets a form only where a step asks: first the kind of value, then for an object whether it has the property of this name, and what is there is such an unknown again. So a page that reads `user.address.city` is run with an object that has no `address`, with one where it is *null*, and with one where it is a text. What nobody asks for MUST NOT cost a case. Lists are spec 028's. That the text is no JSON at all is one more case.
- **FR6 — A page that no answer breaks.** `facts-check answers <page>` MUST say one of two things: that no list of choices leads to an exception that nobody catches, with a theorem, or a list of choices that does, with each answer written out as JSON and as small as the cases that led there. Such an example MUST be run on lean-web's machine without unknowns before it is shown. Which exceptions count SHOULD be an option: also those that are caught and logged, or a text on the page such as `undefined` or `NaN`.
- **FR7 — What is taken for granted of an answer is said.** Whoever knows more of a server than "anything" MAY give a type for an answer. It is then a hypothesis of the theorem, and MUST be in what the tool says.
- **FR8 — Two scripts that show the same for every answer.** vjeux, Jan 1 2027: "what you are doing is not just the compiler but also proving that the output behaves the same way as the original right?" `facts-check same --page answers <before> <after>` MUST say one of two things: that both show the same for every list of answers, with a theorem, or a list of answers for which they don't, with what each of them shows then. Both scripts get the same texts, and each reads them for itself. They MUST have shown the same each time where they wait for an answer, and not only at the end. A value that both get out of a text MUST be one unknown in both runs, so that what is computed and printed of it can be compared. A difference MUST be run on lean-web's machine with both scripts before it is shown.

What is there of FR1 and FR2 is `Facts.Html`. Its visitor only clicks. Typed text, answers, frames and the time are still to come. The text comes to the page in one piece: a browser may get it in several, and then a timer of the first script can fire before the second one runs.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `def Facts.Html.scriptRun`, `theorem Facts.Html.is_there`; the list of what is written by hand at the head of `lean/Facts/Pages/Html.lean`; `lake exe facts-check named --page html tests/html/button.html tests/html/button/*.html`, the same for `two-buttons` (yes to the same page written in another way, and no to one that shows something else at the third click, to another title, and to one that listens only after `load`) | proof, conformance |
| FR2, FR3 | `theorem Facts.needs_calls` (what can happen where a run waits); `theorem Facts.Html.no_other` (nothing else can happen than what the check tries), `theorem Facts.Html.check_sound`; `lake exe facts-check named --page html tests/html/timer.html tests/html/timer/*.html` (no to a timer that isn't cleared, and to one that waits longer); `lake exe facts-check stops --page html tests/html/stops/*.html` (the run stops where a browser can do something that isn't here: another event, a style sheet, a script with `src`, another page, the time); TODO a yes for the same timer written in another way | proof, conformance |
| FR4 | TODO a page that shows how long something took | conformance |
| FR5 | `theorem Facts.Json.covers` (no JSON value is left out, whatever is asked and in which order), `theorem Facts.Json.small_stands` (what stands for a form is each value that has it), `theorem Facts.Answers.At.parse` (a run past `JSON.parse`); TODO a proof of `Facts.Json.ParsesJson`, which is a hypothesis until then; `tests/answers`, `lean/Example/Forms.lean` | proof, conformance |
| FR6 | `theorem Facts.Answers.never_throws`, with `ParsesJson` as a hypothesis that the program names each time; `facts-check answers --test tests/answers/*.js`, where each answer that is shown is run without unknowns (`breaks-await.js`, `breaks-one-handler.js`: a promise that is rejected without a handler counts; `breaks-two-answers.js`: two answers at once); TODO which exceptions count is an option; TODO a page with `fetch` | proof, conformance |
| FR7 | TODO | proof |
| FR8 | `theorem Facts.Answers.same_for_every_answer`, with `ParsesJson` as a hypothesis, which says that the text alone decides what `JSON.parse` gives; `theorem Facts.ScriptRun.interchangeable_of_talks` (two runs that show the same each time where they wait can stand for each other, spec 010 FR4); `theorem Facts.Json.unknowns_at` (what the unknowns of a form are is at their places in the value), `theorem Facts.Answers.At.parse` (a text that is read again has the same unknowns); `lake exe facts-check named --page answers tests/server/greeting.js tests/server/greeting/*.js` and the same for `settings` (no to a comment before an empty text, to a test for `true` that is another one, to an answer that is taken for an object, to two answers that are swapped, and to a line that comes too early); TODO a page that escapes its texts; TODO lists of any length | proof, conformance |
