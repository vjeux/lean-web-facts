**ID**: `040-base-for-proofs` · **Created**: 2027-01-01 · **Status**: Draft · **Decider**: vjeux · **Owner**: base · **Builds on**: spec 020, spec 025, lean-web spec 011, lean-web spec 051

# A base for proofs about any JavaScript program

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

lean-web says what JavaScript does: it runs the algorithms of ECMA-262, one instruction after the other. That is right for a definition and too fine for proofs. `renderToString(<p class="a">x</p>)` of React takes 564,409 of these steps, for 3,218 evaluations of a piece of syntax and 63 calls. A proof that follows the steps is about the steps.

This spec is the layer between: theorems about lean-web's machine that let a proof speak of variables, objects and calls, and never of a step. It is for every program, so it covers the whole language, and a list says what is proved of it and what isn't. Nothing here defines JavaScript a second time. Each rule is a theorem about lean-web, and lean-web stays the only thing that has to be believed.

## How it fits together

| Layer | What it gives | Where | State |
|---|---|---|---|
| 1. Algorithms as functions | `run`: what an activation of any algorithm ends with, without counted steps | `lean/Base/Run.lean` | proved for all |
| 2. The logic | `{A} code {B}` over a part of the world: frame, call, pause | `lean/Base/World.lean`, `Logic.lean` | proved |
| 3. Instructions | one rule for each of the 19 kinds of instruction, and a tactic that goes through an algorithm with them | `lean/Base/Steps/` | to do |
| 4. Operations | what each abstract operation and internal method does: `Get`, `Call`, `ToPrimitive`, … | `lean/Base/Ops/` | to do |
| 5. Syntax | one rule for each kind of syntax, with its parts left open | `lean/Base/Syntax/` | to do |
| 6. Built-ins | what each built-in function does | `lean/Base/BuiltIns/` | to do |
| 7. Programs | jobs, events, and what holds after any number of them | `lean/Base/Programs/` | to do |

Each layer uses only what the one below it promises. A program's proof uses layers 5 to 7.

## The statements

Layer 1. For every program of lean-web's machine, every host and all choices from outside:

```lean
theorem Base.sound (P : Program) (H : HostOps M) (ag : Ref) :
    (∀ below a pc L dst (w : World M H) r, run P H ag below a pc L dst w = some r →
      Ended P ag (.alg a pc L dst :: below) w below dst r.2 r.1) ∧ …
```

`run` is *none* where an activation has no end, reaches a limit that no program sees, or can't go on. Then nothing is claimed.

Layer 2. A *part* of the world says what is in some places: a field or a property of an object, a binding, the elements of a List, the execution contexts, the host. `Runs P H ag Y a pc L dst A B` says: in every world that has the part `A`, whoever called, the code ends, and it has `B` in the place of `A`. The rest of the world is as it was, unless the code paused; then `Y` says what it gave away and got back, and others may have changed the rest.

```lean
theorem Base.Runs.frame (t : Runs P H ag Y a pc L dst A B) :
    Runs P H ag Y a pc L dst (A ∗ F) fun v => B v ∗ F
```

So a theorem about a function that uses one array holds on every page that has this array.

Layer 5, for the conditional operator. `c`, `a` and `b` are any code:

```
{A} c {C}    for a truthy v: {C v} a {D}    for another v: {C v} b {D}    what c throws is in D
------------------------------------------------------------------------------------------------
{A} c ? a : b {D}
```

## Requirements

- **FR1 — Theorems about lean-web.** Every rule MUST be a theorem about lean-web's machine, on the axioms `propext`, `Quot.sound` and `Classical.choice` at most. A condition that a rule has MUST be in its statement.
- **FR2 — All algorithms.** `run` MUST cover every kind of instruction, calls to the host, and code that pauses.
- **FR3 — Parts of the world.** A statement about code MUST name all that the code reads or changes, and MUST hold with anything else around it.
- **FR4 — Pauses from the start.** Every rule MUST hold for code that can pause. Generators and async functions MUST NOT need rules of their own for the code in them.
- **FR5 — Ends and errors.** A rule MUST say what happens for every completion: a value, `return`, `throw`, `break`, `continue`. A loop MUST have a rule with an invariant and something that gets smaller.
- **FR6 — The whole standard.** The list of FR10 MUST have every algorithm of ES2026: 159 evaluations of syntax, 1,161 other operations on syntax, 539 built-in functions, 59 internal methods, 658 abstract operations and methods of environments and modules. Syntax comes in this order, each group whole: expressions and statements of ES5; `let`, `const`, destructuring, spread, templates, arrow functions; classes; iterators and generators; promises and async functions; modules.
- **FR7 — No fixed places.** A theorem about a program MUST NOT name an address, and MUST hold however much was run before.
- **FR8 — Changed built-ins.** That a built-in function is the original one MUST be a condition (`Original`), since a program can replace it.
- **FR9 — Parsing once.** A proof about a program MUST take its tree from lean-web's parser, by a theorem. The text that runs is the text that is proved.
- **FR10 — The list.** `lake exe facts-check standard` MUST write every algorithm of the standard with the theorem that says what a call of it does, or *open*. A theorem counts when the kernel has checked it and its conditions are named in the list. The build MUST fail when the list in the repository says something else.
- **FR11 — Small proofs.** No theorem SHOULD need more than 4 GB or a minute. A bigger one is cut.
- **FR12 — One of each.** When the base proves what an older module proved in another way, the older one MUST go in the same commit as its last use.

## What is not claimed

- Code that never ends, and runs that reach a limit of an engine, such as a full stack. How deep calls go is a condition where it matters.
- That a browser does what the standard says. lean-web holds itself against three engines with test262.
- The DOM, until lean-web's web standards are in the program that `run` is used with. `sound` holds for any program, so it covers them without a change.

## How it was tried before it was chosen

- **Following the machine with unknowns** (spec 020) is what the library did so far. It proves small functions, and the kernel does about 1,300 steps a second: React's 18 lines that make an element (`jsx`) took 7 minutes and 47 GB, for one way of loading React.
- **Three functions of React** (`escapeTextForBrowser`, `pushTextInstance`, `pushStringAttribute`) were proved from their source with an evaluator like that of layer 5, for every String: 211 lines, 2 seconds. That trial assumed what `exec`, `slice` and `push` do, and wasn't tied to lean-web.
- **The rule of the conditional operator** was proved against lean-web's machine, with what its parts throw: 22 lines, 3 seconds.
- **Layers 1 and 2** were first written as a trial and are in the repository now.

What could still fail: layer 3 has to go through 2,576 algorithms mostly by itself. Half of them have at most 5 instructions, and 276 have a loop. If the tactic needs help in most of them, FR6 takes much longer, and the order of its groups matters more.

## Order of the work

1. Layers 1 and 2, this spec, and the list of FR10.
2. The rules of layer 3, and the tactic, tried on ten algorithms of different kinds.
3. Variables, properties and calls: the operations that nearly all code uses.
4. The syntax of ES5, and `Array`, `String`, `Object`, `Map` as far as a first library needs them.
5. Two small libraries from npm as they are published, [clsx](https://www.npmjs.com/package/clsx) 2.1.1 and [mitt](https://www.npmjs.com/package/mitt) 3.0.1, for all inputs. They are the test of the whole.
6. The rest of FR6, group by group, and then React.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `lake exe facts-check axioms` | proof |
| FR2 | `theorem Base.sound` | proof |
| FR3 | `theorem Base.Runs.frame` | proof |
| FR4 | `theorem Base.Runs.call`, `theorem Base.Runs.pause`, `theorem Base.resumed_more` | proof |
| FR5 | TODO the rules for loops and `try` | proof |
| FR6 | TODO the list, without *open* in it | proof |
| FR7 | TODO a library proved in any realm | proof |
| FR8 | TODO `def Base.Original` | proof |
| FR9 | TODO a library's text, with its tree | proof |
| FR10 | TODO `lake exe facts-check standard` | integration |
| FR11 | review | review |
| FR12 | review | review |

## Decision log

### DEC-1 — In this repository

vjeux, Jan 1 2027: "I want it in the facts repo, the web one should just be the base spec." lean-web defines the language; what can be proved with it is here.

### DEC-2 — For any program, and React as a test

vjeux, Jan 1 2027: "Please build something exhaustive that we can build upon going forward. I want this to be the base of all proof solving for the js language". So the order follows the language and not what React happens to use.

### DEC-3 — Theorems over the machine, and no second semantics

An evaluator of our own for JavaScript would make short proofs, and somebody would have to believe it or prove it against lean-web construct by construct. `run` is lean-web's own algorithms, proved once for all of them, and the rules are derived from it. Coordinator's decision, Jan 1 2027.

### DEC-4 — The code ends

`{A} code {B}` says that the code ends. A weaker form, "if it ends", would be easier to prove and would be true of a function that hangs. Coordinator's decision, Jan 1 2027; vjeux can change it.
