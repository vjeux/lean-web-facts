# What browsers say

The page from HTML (`Facts.Html`) takes the steps of the web's standards. Browsers do something else in some corners, and no standard says so. Here three of them are asked, and the page has to say what all three say, or to stop (spec 010 FR9).

- `answers.txt` has the questions, each an expression of JavaScript, with what Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 said on Linux on January 1, 2027. Where they don't agree there are three answers with ` | ` between them, in this order.
- `names.txt` has every name that an object of the web has in each of them: the global object, and each interface with its prototype.
- `ask.html` is the page that asks a browser. It loads a page for each question, so nothing is left of the one before. `prelude.js` has the functions that the questions use.

## Ask our page

```sh
lake exe facts-check browsers tests/browsers
```

asks our page the same questions, and compares. It fails

- when the page says something else than all three browsers,
- when a browser has a name that the page doesn't know, since the page would say that it is missing,
- and when the number of questions that the page answers isn't the one at the head of `answers.txt`. So a change that makes the page stop for more is seen as well.

With `--long` it also says where each run stops. It takes a minute on four cores.

## Ask the browsers again

Serve this folder, open `ask.html` in each browser, and put what it posts, or shows, into one folder as `chromium.txt`, `firefox.txt` and `webkit.txt`. Then

```sh
lake exe facts-check browsers --join <that folder> tests/browsers
lake exe facts-check names <data.json> tests/browsers/names.txt > lean/Facts/Pages/Names.lean
```

write the answers, the names, and what the page knows of them. The versions stand in the heads of the two files. A new question is a line of `answers.txt`: an expression on a line of its own, and two spaces on the next one. Lines that begin with two spaces go on with the last line that doesn't, so one object can be asked for many members.

The questions under "At random" were written by a program: markup that is badly nested, trees that are changed, ranges, events, addresses and clones. 30,000 others like these were asked on January 1, 2027, and the page said something else to none.
