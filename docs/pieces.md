# What a function returns for every piece of data

How to use `Facts.Pieces` (spec 031 FR10, DEC-3 to DEC-6). It proves things like: "for every tree, `render(tree)` returns this text."

## The idea

A check can run a script with unknowns, but it can't run a function that calls itself for a tree of any size. So it runs each **piece** once. A piece is a part of a run, such as one call of `render`. What the piece gets are unknowns. Where it calls `render` again, the run doesn't go into that call: what comes back is one more unknown.

What such a run does is written down as a **plan**: compute this, ask that, call this piece, give this back. The plans of all pieces are a small program over data, and `run` is what this program gives. Then there are two things to prove, and they have nothing to do with each other:

1. **The machine does what the plans say.** `checkPiece` checks this, and `pieces_right` says what a *yes* means. You don't write a proof here.
2. **The small program gives what you want.** This is an ordinary induction over your data, without any JavaScript in it.

[lean/Example/Recursion.lean](../lean/Example/Recursion.lean) does all of it for a script of 5 lines: a function that prints a tree and calls itself twice. `render_prints` says that it returns the right text for every tree. Lean's kernel checks everything there, from the text of the script on. It's the best place to begin. [lean/Example/NewObjects.lean](../lean/Example/NewObjects.lean) is about functions that return new objects, and hand new objects to others.

## A theorem about your own function

`Facts.Loaded` has what all such theorems have in common. You write three things:

1. The script, and what the search is told of each function that is a piece (`Told`): its name, the forms of what it gets, and the forms of what it returns.
2. The small program that you expect, as a `List Part`. `#eval IO.println (report script "name" told 1)` shows the one that the search finds, or says why there is none.
3. `theorem checked : found standard script "name" told 1 = some code`, with the two lines of the examples as its proof.

Then `call_loaded checked` says it of every call in every real run: when the small program gives `r` for some data, a call with values that stand for these returns a value that stands for `r`. `call_put checked` says that there is such a call, for all data. What's left for you is the induction about `runs`.

## The parts

- **`World`**: the program, the store after the script was loaded (the *ground*), and how many steps a run may take.
- **`Data`**: what the theorem is about. It's a value without parts, an object with names, or a list. `Stands` says when a real value stands for such a thing. Whether two parts are the same object in memory makes no difference.
- **`Form`**: how far something is taken apart when a piece begins. Say `any` for a part that no step looks at. There is one run for each form.
- **`Piece`**: where it begins, its forms with a plan for each, and how many execution contexts it has at most. It can have cells of its own, such as an object that it changes. Then it says how these are at the end (`changes`). It can also begin in the middle of a function.
- **`Thing`**: something that a piece may change and whose size nobody knows, such as an Array to which it pushes. None of its cells is in the run with unknowns. What is in it is one of the data, and the small program calls `push` like every other piece, with what was in the Array before. `Kind` says when a real value is such a thing.
- **`Gives.of_steps`**: the way in for a theorem about an algorithm of the standard. When somebody has proved what the steps of `push` do with every Array, this makes a piece of it that has no plan.
- **`search`** makes the pieces and their plans. You tell it which functions are pieces, and which forms they get. Nobody has to trust it.
- **`checkPiece`** compares each plan with the machine.
- **`run`**: what the plans give for some data: a list, first with the value that is returned, and then with what is in the cells that the piece changes. They give nothing where nothing is known: when no form fits, when the calls are too deep, and when a String would be too long.
- **`small`** writes the plans as a program that a person can read (`Prog`). Values are said by their places, and everything that is only computed on the way is gone. For an element of the example, the last line of it is `give ("<" #0 ">" #3 "</" #0 ">" #4)`: 0 is the place of the tag, and 3 and 4 are what the two calls gave. `runs` is what such a program gives, and `run_small` says that the plans give the same. Do your induction about `runs`.
- **`call_right`**: the theorem about a real call, for everybody who isn't inside of a piece himself. Any store will do that still has all of the loaded script as it was. `Returns` is what it says.
- **`Gives`**: what `pieces_right` says of a piece. Take any real run that is at the beginning of it, in any host, with anything below it. The run comes to the end of the piece, and returns a value that stands for the result. Every cell that was there is as it was, but for those that the piece says it changes.

## Objects

- **A function returns an object that it has made.** In the small program that's `.object` with its names, or `.list`. What is in it can be another new object, and so on. It has to be a plain object or Array: the prototype of all objects or Arrays, each property one that can be read, changed, listed and deleted.
- **A function is given an object that its caller has made.** From then on nobody can change it, neither the caller nor the function. When somebody does, the search says so.
- **An object that was given to a function is handed on.** That's possible when its form takes it apart, too. Then the small program says it by its parts.

## Functions whose code isn't there

`run` takes an argument `known`. It says what a piece gives when its plan is missing, for example a component of a page that React calls. `pieces_right` then wants a proof of `Gives` for it. That can be a hypothesis, or a theorem that somebody else has proved about the component. So the theorem about a library and the one about a page meet there (DEC-2).

## What isn't there yet

- The search finds no pieces that change what they were given, and none that are a loop. What is proved has all of this already: see `changes` and `things` of `Piece`, and a call with nothing behind it.
- A form of a list has a length. An Array of any length, and an object with any names, need a form of their own.
- A function that nobody knows can't be called: it has to be one of the loaded script.
- A call of a piece from inside of a `catch` block is refused. The same call behind the block, or in `try` or `finally`, is fine.
- When the search says "more than 4 execution contexts", give the function a larger `height` in what the search is told. A `for…of` loop or a function with parameters needs a few more than its calls.
