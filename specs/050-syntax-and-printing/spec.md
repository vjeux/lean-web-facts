**ID**: `050-syntax-and-printing` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: syntax · **Builds on**: lean-web spec 015

# Syntax and printing

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

A tool that changes JavaScript needs a tree of statements and expressions, a way from a text to that tree, and a way back. lean-web has the parser, with its theorems: a tree it gives is the parse of the text by the standard's grammar, and the only one (lean-web spec 015 FR2, FR3). But that tree is made of the grammar's productions, more than a dozen of them around a single name. This spec is about the tree that one works on, and about the shortest text that comes out of it.

Nothing here has a theorem, and nobody has to trust it: what was printed can be parsed again, and compared (DEC-1).

## Terms

- **Tree**: lean-web's `Ecma.ParseNode`: alternatives of the grammar, positions in UTF-16 code units, strictness, children and covered nodes.
- **View**: the typed syntax tree, `Facts.Syntax.Script`: statements, expressions and patterns.
- **Token text**: the code units of a terminal's range.

## Requirements

- **FR1 — Parsed by lean-web.** A source MUST be parsed as a `Script` or as a `Module` with lean-web's Annex B parser (`EcmaParse.Es2026.AnnexB.edition`), the grammar of browsers.
- **FR2 — The view.** `Facts.Syntax.viewOf` MUST read every construct of ES2026 with Annex B, in scripts and in modules. What means nothing MUST NOT be in the view: parentheses, the quotes and escapes of a String, the digits of a number, commas at the end of a list. What means something MUST be there, also where it is easily forgotten: that `(f) = function () {}` gives the function no name, that `{__proto__: x}` isn't `{["__proto__"]: x}`, and how the texts of a tagged template are written. An alternative of the grammar that isn't known MUST be an error that names it. TODO positions in the text, when a tool needs them.
- **FR3 — The shortest separators.** Between two tokens the printer MUST put nothing when the lexer reads them back as the same two tokens, a space when it needs one, and a line break only where the tree has a semicolon that §12.10 inserted and keeping the line break is no longer (it is the same length as `;`). It MUST know the cases where two tokens run together: `a+ +b`, `a- -b`, `a+ ++b`, `1 .x` against `1.x`, a name and a keyword, `/` and a regular expression, and `<!--` and `-->` of §B.1.1. `Facts.Syntax.printTokens` does the same for the tokens of a text as they are.
- **FR4 — No more parentheses than the tree needs.** Printed from a view, an expression MUST have only the parentheses that its precedence and associativity need, and those that the grammar asks for: an object literal or `function` at the start of a statement, `let [` there, an arrow function's body that is an object literal, `in` inside the head of `for`, optional chains with `new`, `async` arrow heads, `yield` and `await` as names.
- **FR5 — Literals in their shortest forms.** For a String, the printer MUST choose the quote that needs the fewest escapes and the shortest escape of each code unit; for a Number, the shortest of its decimal, exponent and hexadecimal forms that has the same value.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `def Facts.Syntax.parseScript`, `def Facts.Syntax.parseModule` | unit |
| FR2 | `def Facts.Syntax.viewOf`; `lean/Example/Syntax.lean`, which the build runs; in lean-js-minifier `lake exe minify-check view` (each file reads into a view, what is printed from it has the same tree but for what says nothing, and the same view): its tests, the JavaScript of lean-web, and ten libraries with 6 MB, React DOM, Three.js and Vue among them; TODO the files of test262 | conformance |
| FR3 | `def Facts.Syntax.Print.needsSpace`; in lean-js-minifier `lake exe minify-check trees` (random views come back as they were: every operator in every place of the others, in heads of `for`, behind arrows and at the start of statements), and `minify-check text` for the tokens as they are | conformance |
| FR4 | `def Facts.Syntax.print`; `minify-check trees` | conformance |
| FR5 | `def Facts.Syntax.numberText`, `def Facts.Syntax.stringText`, `theorem Facts.Syntax.unescaped_quotedBy` and `theorem Facts.Syntax.unescaped_template` (what stands between the quotes of a String literal, and of a template without expressions, is the String that was printed), `lean/Example/Literals.lean` (those texts are read back, and the quotes themselves are not the String); tested by the two checks above; TODO `theorem Facts.Syntax.shortestNumber_value`, `theorem Facts.Syntax.shortestString_value` | proof, conformance |

## Decision log

### DEC-2 — In the library

The coordinator, Dec 31 2026: other tools need the typed tree, its reader and the printer, too. It was a part of lean-js-minifier before, whose spec 050 keeps what is about a minifier: the check of what a transformation claims, and the command line. The numbers of the requirements are those that they had there.

### DEC-1 — The parser decides, so the printer needs no proof

A proof that the printer's text parses to its tree would be a proof about the whole grammar of ECMA-262 and its lexer, for every tree. lean-web's parser is proved to give the only parse of a text; parsing the printed text and comparing is linear, and turns every mistake of the printer into an output that is not used, never into a wrong one. Coordinator's decision, Dec 31 2026.
