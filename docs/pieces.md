# What a function returns for every piece of data

How to use `Facts.Pieces` (spec 031 FR10, DEC-3 to DEC-6). It proves things like: "for every tree, `render(tree)` returns this text."

## The idea

A check can run a script with unknowns, but it can't run a function that calls itself for a tree of any size. So it runs each **piece** once. A piece is a part of a run, such as one call of `render`. What the piece gets are unknowns. Where it calls `render` again, the run doesn't go into that call: what comes back is one more unknown.

What such a run does is written down as a **plan**: compute this, ask that, call this piece, give this back. The plans of all pieces are a small program over data, and `run` is what this program gives. Then there are two things to prove, and they have nothing to do with each other:

1. **The machine does what the plans say.** `checkPiece` checks this, and `pieces_right` says what a *yes* means. You don't write a proof here.
2. **The small program gives what you want.** This is an ordinary induction over your data, without any JavaScript in it.

## The parts

- **`World`**: the program, the store after the script was loaded (the *ground*), and how many steps a run may take.
- **`Data`**: what the theorem is about. It's a value without parts, an object with names, or a list. `Stands` says when a real value stands for such a thing. Whether two parts are the same object in memory makes no difference.
- **`Form`**: how far something is taken apart when a piece begins. Say `any` for a part that no step looks at. There is one run for each form.
- **`Piece`**: where it begins, its forms with a plan for each, how many execution contexts it has at most, and what is known of its result.
- **`search`** makes the pieces and their plans. You tell it which functions are pieces, and which forms they get. Nobody has to trust it.
- **`checkPiece`** compares each plan with the machine.
- **`run`**: what the small program gives for some data. It gives nothing where nothing is known: when no form fits, when the calls are too deep, and when a String would be too long.
- **`Gives`**: what `pieces_right` says of a piece. Take any real run that is at the beginning of it, in any host, with anything below it. The run comes to the end of the piece, and returns a value that stands for the result. Every cell that was there is as it was.

## Functions whose code isn't there

`run` takes an argument `known`. It says what a piece gives when its plan is missing, for example a component of a page that React calls. `pieces_right` then wants a proof of `Gives` for it. That can be a hypothesis, or a theorem that somebody else has proved about the component. So the theorem about a library and the one about a page meet there (DEC-2).

## What isn't there yet

- Every cell that a piece finds stays as it is. So a piece can't push to an Array that it was given.
- A result is a String, a Number or a part of the data. A new object can't be returned yet.
- A loop whose length nobody knows can't be inside a piece. It can't be a piece of its own yet, either.
- A form of a list has a length. A list of any length needs a loop.
- A function that nobody knows can't be called: it has to be one of the loaded script.
