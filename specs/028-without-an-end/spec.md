**ID**: `028-without-an-end` · **Created**: 2027-01-01 · **Status**: Draft · **Decider**: vjeux · **Owner**: facts · **Builds on**: spec 025, spec 026

# States without an end

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

A check of two pages lists the states in which they can wait. A count that goes up with each click is one state with an unknown Number. A list that gets one element more with each click is another state each time, so the list of states never closes. Every real page has such lists: messages, rows, the items of a basket. And an answer of a server has a list of any length to begin with.

vjeux, Jan 1 2027, asked for "facts and proofs for all these", growing lists among them.

## Requirements

- **FR1 — A list of unknown length.** In a state of a page an Array MUST be able to have a length that is an unknown, and elements of which one shape is known: each is a value of this shape, or an object of this form with its own unknowns. The same MUST hold of lean-web's Lists, and of Maps and Sets. What is known of single elements, such as the first ones, or one whose index is an unknown, MAY be said beside that.
- **FR2 — What is done with one element.** Reading the element at an unknown index, writing it, `push`, `pop`, `length`, and a question for the next element MUST each lead to a list of this kind again, or to a case for each answer.
- **FR3 — Once for all elements.** A loop over such a list MUST be run once, for an element that stands for any: with what holds before each round, which whoever makes the certificate proposes and the check verifies. `theorem Facts.Exact.later_call` says it for a call that changes nothing of what was there. For `map`, `filter`, `forEach`, `reduce`, `join`, `for…of` and a `for` with an index it is an induction over the elements.
- **FR4 — Sorting.** ECMA-262 says what `sort` comes to and leaves open which pairs it compares. What is proved MUST hold for every way to sort that asks one question after the other, each about two elements. So the comparison has to end with a Number, change nothing, and be consistent for every two elements. Where one of this isn't so, the run stops. What the standard asks of an engine MUST be a hypothesis about the program of the engine, in the words of lean-web's `Ecma.Terms.IsSortOf`, and not V8's steps. The comparison MUST be run once for each two elements in both orders, and for each element with itself, and the caller MUST be able to say how many elements are too many.
- **FR5 — Objects that stand for many.** A cell of a state MAY stand for any number of cells of the real store. A step that only reads one of them goes on, and a write to one of many keeps what the others have.
- **FR6 — The same on both sides.** Two lists of unknown length are the same when both have the same unknown as their length and the same terms for the element at any index. A page that keeps a list as an Array, and one that keeps it in the document, MUST be comparable.
- **FR7 — A text of unknown length.** An unknown String MUST be able to have as many code units as the engine allows, and no more: that is its bound. Where Strings are put together and it isn't known that they fit, a run MUST ask whether they do. With a yes, the new String MUST have the same bound, so that it can grow again. With a no, the run MUST come to the engine's limit, and go on with the engine's error where it has one (DEC-3).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1, FR2, FR5, FR6 | TODO a page that adds a row with each click, written in two ways, and one that forgets a row at the hundredth click | proof, conformance |
| FR3 | `theorem Facts.Exact.later_call`, `lean/Example/Calls.lean` (an operation that is run once for all later calls, and one that is refused since it changes what was there); `theorem Facts.proves_sound` with `theorem Facts.spread_sound` (facts between the values of a round, such as that one place is not behind another one, follow from those at its beginning), `lean/Example/Linear.lean`; `theorem Facts.Matching.looks_for` (what `exec` comes to for every text, when the pattern is one set of characters), `theorem Facts.Answers.At.look` (a run with an unknown text goes on behind it), `tests/server/markup.js`, `tests/answers/never-digit.js`, `tests/answers/breaks-no-match.js`, `tests/server/escape.js` (the loop with which React DOM escapes a text, and the same one in other words); `theorem Facts.Answers.Loop.leaves_sound` with `theorem Facts.Answers.Loop.behind_sound` (a loop that goes round as often as a text is long: the run comes to its last round for every answer, and what it leaves is `Op.rounds`), `theorem Facts.EscapeRound.escapes_from_first` with `lean/Example/EscapeRound.lean` (what that loop leaves, for every text: the text as HTML has it); `theorem Facts.ScriptRun.Rounds.interchangeable`, `theorem Facts.Click.logs_only` and `theorem Facts.Dom.logs_only` (two runs that stay side by side, also where neither ends); `lake exe facts-check named --page button tests/click/loop.js tests/click/loop/*.js` (a loop that goes round as often as the visitor has clicked: yes to the same loop written shorter and as another kind of loop, no to one that leaves out the eighth round and to one that goes round once more), and the same for `tests/click/steps.js` (each round shows something), `tests/click/pairs.js` (a loop in a loop) and `tests/click/endless.js` (a loop that never ends after the second click: yes to one that doesn't end either, no to one that ends) | proof, conformance |
| FR7 | `theorem Facts.isShort_sound` (whether they fit), `theorem Facts.mostOf_sound` with `theorem Facts.shapeOfTerm_sound` (the bound that an answer gives), `theorem Facts.joinShort_sound` and `theorem Facts.isTooLong_sound` (what the machine gives in either case); `lean/Example/Long.lean` (a text as long as it can be, and one code unit more); TODO a page whose text grows with each click, in `tests/click`, when it's the same in all three engines (DEC-3) | proof, conformance |
| FR4 | `theorem Facts.Exact.sortsTo_right`, `theorem Facts.Exact.sortsTo_plain` (a run without unknowns), with `def Facts.Exact.SortsAsAsked` (what the standard asks of an engine) and `theorem Facts.Order.sort_unique` (only one List is a sort); `lean/Example/Sorting.lean`: the texts of some values are sorted, a consistent comparator of the standard is one here (`ranks_of_consistent`), and there is no answer for a comparison that throws, one that says *0* for half of the pairs, one that goes round, and too many elements; `theorem Facts.Exact.sort_skips` with `lean/Example/SortStep.lean` (a run with unknowns goes on behind a sort, in every engine that sorts as the standard asks); TODO unknown elements in an example, TODO a page that sorts | proof, conformance |

## Decision log

### DEC-1 — The elements are one unknown, and the small store says which

The elements of a list of unknown length are one unknown: a list of values. In the small store the cell of such an Array has its *"length"* and its other properties as always. Of its indices it says nothing (`Filling.unsaid`, which exists), and in a field of its own it says which unknown the elements are. So `push` leads to the same cell with another unknown, *these elements and one more*, which is a term as the sum of two Numbers is one. Two pages that do the same have the same terms, and that is FR6.

Every step that asks for an index of such an Array is refused already, since nothing is said of it. What can be said comes through `Facts.Exact.Skips`, a theorem for each: `push`, `length`, the element at an index, `join`, and a loop with a function that is run once. No primitive has to change for it.

What the elements are is no part of `Filling` or of the relation of two stores. Such a cell is one that stays as it is (`Filling.stays`), and `theorem Facts.Exact.fills_kept` says that a run keeps whatever is known of the cells that stay, and of the real ones.

It begins with elements that are primitive values. Elements that are objects need FR5.

Proposed by the agent that builds it, Jan 1 2027.

### DEC-2 — The loop comes with the list

A list of known length is run element by element, as before. So the induction over the elements (FR3) is made for these lists and not before them.

### DEC-3 — A text that grows without an end comes to the engine's limit

A String can't be longer than an engine allows. So a page that makes a text longer with each click comes to that limit, and a theorem about *however often* has to say what it does there. Where two texts are put together and it isn't known that they fit, the run MUST ask whether they do. Then it goes on once with a text that is not longer than the limit, and once with what the engine does when a text is too long.

What the engines do in lean-web's model, run with their own limits on a page that doubles a text with each click:

| Engine | Longest String, in code units | The last click that fits | The click after it |
|---|---|---|---|
| V8 | 536,870,888 | 28 | a *RangeError*, and the page goes on |
| SpiderMonkey | 1,073,741,822 | 29 | the run stops: the model has no error there |
| JavaScriptCore | 2,147,483,647 | 30 | a *RangeError*, and the page goes on |

SpiderMonkey throws an *InternalError* there, which the standard doesn't have, and lean-web's model of it has none yet. A run that stops so says nothing about the script (spec 010 FR4), so no page with such a text can be *the same* in all three engines until the model has that error. Until then the check says *no certificate* for SpiderMonkey. Two runs that stop at the same limit don't count as the same: the statement would be weaker, and it's what everybody reads.

Decided by the coordinator, Jan 1 2027: the model gets the error, the statement isn't weakened.

### DEC-4 — A state can be a place inside a loop

A state of a certificate is a place where the page waits. It can also be a place inside a loop. Both scripts run from there to the next round, and come to a state of the list again. So one round stands for all of them, as one click stands for all clicks, and nobody has to know how often a loop goes round. It holds for a loop that somebody writes, and for those of the standard's own algorithms, such as `map`, `filter`, `forEach` and `join`, without a theorem for each.

What it can't do: both scripts have to go through their loops side by side. One loop against two comes to *no certificate*.

**A loop that never ends.** The theorem is about every run, so it's also about a click whose loop never ends. Then neither script comes back to wait for its visitor, and both log the same for ever: whatever the one has logged at some time, the other logs, too (spec 010 FR4, `SameBehavior`). `theorem Facts.ScriptRun.Rounds.interchangeable` says so. It needs that a run only adds to what it has logged, and `Facts.Click.logs_only` and `Facts.Dom.logs_only` say that of the two pages.

**Where the search looks for such a place.** It takes the first step of a round, of a loop of the script or of an algorithm. It does so only when a loop goes on and on, since each such place is one more state, and a loop of a known length needs none: when there are more than eight questions after one event, and the loop had one in two of its rounds at least, or when a run has had a million steps, and the loop has gone round more than a thousand times. Of several loops it takes the one with the most such rounds, and the outermost of these. Then it begins again with a state at each round of that loop. Where the search looks makes no difference to what is proved.

The coordinator asked for the last two points, Jan 1 2027.

### DEC-5 — One loop against two

Proposed by helper 3, and decided by the coordinator, Jan 1 2027.

`products.map(f).join("")` has two loops, and a compiler makes one of them that adds to a text. States in both scripts side by side (DEC-4) can't compare these: where the first script is in its second loop, the other one has no loop left. So a loop over a list of unknown length gets a result of its own, in one script alone.

1. **Reading.** The elements are one unknown, a list of values (DEC-1). Where a step asks for the property whose name is the text of the integer *k*, and it's known that 0 ≤ *k* and that *k* is less than the length, the answer is the term *element k of this list*. Something takes the place of that step (`Facts.Exact.Skips`), since the small store says nothing of the indices.
2. **One round.** The loop is run from the beginning of a round, with unknowns for what the rounds change: the number of the round, and the text until now. It has to come back to the same place, with the number one greater, and with the text *what was there, and then g of this element*, where g is made of terms about the element alone.
3. **All rounds.** By induction over the list, the text behind the loop is *what was there before, and then g of each element*. That is a term with the list and g in it. An Array that gets one element in each round is the same thing with a list in the place of the text, and `join` makes the text out of that.
4. **Equal.** Two scripts have the same text when both come to the same list and the same g. What `map` and `join` come to has to be written as one such term, so that it's the same as that of the single loop: *join of g of each element* is *g of each element, one after the other*.

A loop like this ends, since a list has an end. So it needs nothing of the part of DEC-4 about loops that never end.

**One form for every loop.** helper 2 and helper 3 agreed on it, Jan 1 2027, since a loop over the code units of a text asks the same as one over a list. What a round does is an `inductive Facts.Round`: questions about the values that the round begins with, until it leaves the loop or begins the next round with other values, which are computed of these. The round computes its element itself, such as the code unit at an index that is one of these values. Values stand at places there, and not under names, and what is computed stands where it is used (`inductive Facts.Atom`). So two loops that do the same are equal, also when one of them computes in another order, or computes more on the way. What the loop leaves is one operation with the round in it (`Facts.Op.rounds`), so a loop can stand inside a round of another one. It has the value that the loop leaves after some number of rounds, whatever that number is (`theorem Facts.Op.rounds_value`, `lean/Example/Round.lean`). Nothing is said of a loop that never ends. So whoever uses the operation has to show that something gets less in each round. What is known between two of the values, such as that one place in a text isn't behind another one, is a sum that isn't negative (`theorem Facts.proves_sound`). A template is the special case without a question.

**In the check of a page with unknown answers** (`Plan.loop`, spec 027 FR8) the plan says in which states a round can begin. Such a state is the one where the loop begins, with unknowns in the places whose values change (`structure Facts.Answers.Loop`). There can be several, since an old value that nobody reads any more can be of another kind after the first round. The check runs one round from each state, and reads off what the round does. That has to be the same for all of them. At the end of each case the run is in one of these states again, or it leaves the loop. So the real run comes to the beginning of a last round, whatever the answers are, and its values are those of `Facts.Op.rounds` (`theorem Facts.Answers.Loop.leaves_sound`). The check goes on from there, once more through the beginning of that round (`theorem Facts.Answers.Loop.behind_sound`). There an answer can't be with which the round would go on to another one (`theorem Facts.Answers.staysIn_sound`). When another script has the same loop, the values behind it have the names that they got in the first one.

The cells that were there before the loop have to stay where they are. `for (let …)` makes a new Environment Record for each round, so such a loop can't be checked yet.

**Each term has a plain meaning.** `def Facts.Template.text` is a function from the list to code units that knows of no machine and no store. The theorem about one script says: for every list, it prints what the template says. Two scripts are the same when their templates are, and something else, such as machine code, can be proved to write the same template (the coordinator, Jan 1 2027).

Proved until now: the induction over all rounds (`theorem Facts.all_rounds`), that two loops, one that makes a list and one that puts its texts together, write what one loop writes (`theorem Facts.two_loops`), that the same pieces write the same for every list, however they are cut (`theorem Facts.Template.same`), and that `Get` with the text of *k* returns the element with this number, in the standard's own steps, for every *k* below the length (`theorem Facts.Elements.gets` with `theorem Facts.Elements.Has.at`, `lean/Example/Reading.lean`). No run uses these yet.

The examples come in this order: two `for…of` loops, `map(f).join("")` against a `for…of`, and elements that are objects with Strings and Numbers. The index of an element in the text comes after that. The page is the one that prints, with one list that is chosen before the run begins.
