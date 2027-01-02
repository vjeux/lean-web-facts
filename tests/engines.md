# Where an engine does something else than the page

The theorems say what a script shows by ECMA-262, in lean-web's model of each engine. An engine has corners in which it does something else. Here are those that are known, so a script that depends on one of
them can come out with another result there. Each is a program of lean-web's collection (`tests/profiles` there), which has what the real engines print.

`lake exe facts-check engines` runs all programs of that collection that fit the page that prints, and compares. It fails when an answer is wrong that isn't in this table, and also when one of these is right
or stops, so that it gets a line here or loses it. What many scripts could run into should stop the run instead (spec 010 FR9).

| program | engine | what it does | what ES2026 says |
|---|---|---|---|
| `accessors-of-a-tag` | JavaScriptCore | the getter and the setter of `Iterator.prototype[Symbol.toStringTag]` are called `get ` and `set ` | `get [Symbol.toStringTag]` and `set [Symbol.toStringTag]` |
| `arguments-read-before-the-function-is-looked-at` | JavaScriptCore | `apply` reads the list of arguments, and then looks whether there is a function to call | looks first |
| `array-in-itself` | V8, SpiderMonkey | the text of an array that is inside of itself has nothing in the place of the inner one | there is no end, so the calls come to their limit, and that is an error |
| `assign-to-an-index` | JavaScriptCore | `Object.assign` defines a property whose name is an index, past a setter and a read-only property | it is written as by an assignment |
| `await-as-a-name-in-a-field` | JavaScriptCore | `await` can't be a name in the initializer of a field, when the class is in a static block or in the parameters of an async function | it can, in a script |
| `base64-into-a-full-array` | V8, JavaScriptCore | `setFromBase64` with `"strict"` looks at the rest of the text when the array is full | what is left is no error |
| `bound-function-of-one-with-a-computed-name` | JavaScriptCore | a bound function is called `bound `, when its target has its name from a key in brackets | the target's name comes behind that |
| `call-with-what-is-spread` | JavaScriptCore | `f.call(this, ...a)` looks at the variable `f` again behind the arguments | it has the function before |
| `calls-of-a-sort` | SpiderMonkey, JavaScriptCore | a sort asks its comparison about other pairs than V8 does | leaves open which; the page does as V8 |
| `cause-of-an-aggregate-error` | JavaScriptCore | the error of `Promise.any` has a property `cause`, which is undefined | it has none |
| `concat-closes-what-failed` | V8 | `Iterator.concat` closes an iterator whose `next` has failed | it isn't closed |
| `constant-that-is-not-assigned` | SpiderMonkey | `constant ??= 2` throws in a `with` and beside an `eval`, also when there is nothing to assign | it leaves the constant alone then |
| `date-that-a-month-has-not` | JavaScriptCore | the text of 30 February is no date | it is the first or second of March |
| `delete-in-a-field` | JavaScriptCore | `delete object?.[key]` as the initializer of a field reads the property and leaves it there | it deletes it |
| `delete-of-a-parameter` | JavaScriptCore | `delete parameter` is *true* in a function that uses `arguments` | it is *false* |
| `drop-reads-what-it-drops` | SpiderMonkey | `drop` of an iterator reads the values of the elements that it drops | it steps over them |
| `empty-string-in-a-class-comes-first` | JavaScriptCore | `/[\q{|a}]/v` tries the empty string before `a` | the empty string comes last |
| `error-of-a-close-wins` | V8, SpiderMonkey | when closing an iterator fails as well, `Array.fromAsync` has the second error, and in SpiderMonkey so has a loop with `await` | the first error stands |
| `eval-in-a-parameter` | JavaScriptCore | an `eval` in a parameter can't declare a name that a block around the function has | it can |
| `finally-asks-for-the-species-once` | JavaScriptCore | `finally` without a function asks for the species of the promise once | it asks twice |
| `finally-takes-other-jobs` | JavaScriptCore | what waits for the promise of `finally` runs two promise jobs earlier | after as many jobs as its steps take |
| `flags-in-another-order` | V8 | the getter `flags` asks for `sticky` before `unicodeSets` | the other way round |
| `folding-in-a-class-of-strings` | V8 | with the flags `v` and `i`, `\p{ASCII}` and `\q{s}` don't match U+017F and U+212A | they do |
| `for-of-an-uninitialized-variable` | JavaScriptCore | `for (a of values)` goes on when `a` has no value yet | it is a ReferenceError |
| `from-async-asks-twice-for-next` | V8 | `Array.fromAsync` asks an iterator twice for its `next` | once |
| `from-async-closes-for-ever` | V8 | `Array.fromAsync` closes an iterator again and again when its `return` throws | once |
| `from-async-closes-twice` | V8 | `Array.fromAsync` closes an iterator twice when one of its values rejects | once |
| `from-async-makes-the-array-first` | V8, SpiderMonkey | `Array.fromAsync` in SpiderMonkey makes the array before it asks for the iterator; V8 asks twice for `next` | it gets the iterator first |
| `from-async-rejects-later` | V8 | `Array.fromAsync` rejects one or two promise jobs later | after as many jobs as its steps take |
| `from-entries-closes-what-failed` | V8 | `Object.fromEntries` closes an iterator whose `next` has failed | it isn't closed |
| `getter-written-twice` | JavaScriptCore | `{ get a() {}, b: 1, get a() {} }` has `b` before `a` | `a` comes first |
| `indent-below-one` | V8 | `JSON.stringify` breaks the lines for an indent between 0 and 1 | all is in one line |
| `index-found-below-another-one` | JavaScriptCore | an index is written by what a setter, a Proxy or a read-only property says, although a nearer object has a plain property of that name | the nearest one says it alone |
| `index-of-a-string-below` | JavaScriptCore | an object that inherits from a String object can write its characters | they are read-only |
| `inner-pattern-closes-what-failed` | JavaScriptCore | a pattern closes an iterator whose `value` throws, where the element goes into a property or another pattern | it isn't closed |
| `instanceof-with-no-function` | JavaScriptCore | `instanceof` throws for an object that inherits from a function and is none | nothing is an instance of it |
| `key-before-a-base-that-is-none` | SpiderMonkey | `undefined[key]++` converts the key, and then throws | it throws first |
| `key-converted-after-the-value` | JavaScriptCore | `{ [key]: value }` converts the key after the value | before it |
| `key-converted-twice` | V8 | `object[key]++` and `object[key] += 1` convert the key twice | once |
| `key-that-replaces-the-object` | JavaScriptCore | `delete object[key]` looks at the variable `object` again behind the key | it has the object before |
| `length-before-the-arguments-are-read` | V8, SpiderMonkey, JavaScriptCore | `apply` throws for a list that is too long before it reads any of it | it reads all of it, without a limit |
| `length-of-a-frozen-array` | V8 | the length of a frozen empty array can be written, if it couldn't be extended before | it can't |
| `length-that-from-async-cannot-set` | V8 | `Array.fromAsync` goes on when a Proxy says that the length can't be set | it is a TypeError |
| `literal-duplicate-after-spread` | V8 | `{ ...o, a: 1, b: 2, a: 3 }` has `b` before `a` | `a` comes first |
| `literal-order-after-spread` | V8 | `{ ...o, get a() {}, b: 1 }` has `b` before `a` | `a` comes first |
| `long-array-before-its-elements` | V8, SpiderMonkey | `join` throws for what is longer than an array can be, or has too many separators, before it asks for an element | it asks for the elements first |
| `map-into-another-content-type` | V8, SpiderMonkey | `map` of a TypedArray calls its function before it looks whether the species gave an array of Numbers | it looks first |
| `name-found-again-for-the-write` | V8, JavaScriptCore | an assignment in a `with` or behind an `eval` looks for its variable again when it has the value; JavaScriptCore does so for a pattern | it is found before |
| `name-of-a-loop-in-its-next-round` | JavaScriptCore | in the pattern of a `for` over values, a default can read a name behind it, which has the value of the round before | it is a ReferenceError |
| `normalize-replaces-lone-surrogates` | SpiderMonkey | `normalize` puts U+FFFD in the place of half a pair | it stays as it is |
| `parameter-of-a-pattern-without-a-value` | SpiderMonkey | a parameter in a pattern is undefined before its turn, when a function inside uses it | it is a ReferenceError |
| `private-elements-of-a-fixed-object` | JavaScriptCore | an object that can't be extended gets no private elements, as a proposal has it | it gets them |
| `properties-of-with-resolvers` | JavaScriptCore | `promise` is the last property of what `Promise.withResolvers` gives | it is the first |
| `rejected-return-in-an-inner-iterator` | V8 | an async generator in a `yield*` calls `next` of the inner iterator when its `return` gets a promise that rejects | it calls `throw` |
| `results-of-an-inner-iterator` | JavaScriptCore | a generator in a `yield*` gives an object of its own, and reads the value for that | it gives the object of the inner iterator |
| `right-side-before-a-symbol-is-refused` | JavaScriptCore | `"a" + Symbol() + f()` calls `f`, and then throws | it throws first |
| `second-look-at-then` | SpiderMonkey | a promise of `then` or `catch` that nobody holds doesn't ask its value for `then` | each one asks |
| `size-of-a-lock-with-a-fraction` | V8 | `Atomics.isLockFree(4.5)` is *false* | as for 4 |
| `subarray-of-another-content-type` | V8 | `subarray` of BigInts takes an array of Numbers from a species constructor | it is a TypeError |
| `super-before-super-of-a-proxy` | JavaScriptCore | `super.a` in a constructor is a TypeError, when the class extends a Proxy | a ReferenceError before `super()`, and a property after it |
| `switch-over-a-variable-that-a-case-changes` | JavaScriptCore | a `switch` over a variable looks at it again for each case | it has the value before |
| `sync-iterator-that-fails-is-closed` | V8 | a loop with `await` closes an iterator that isn't async when its `next` has failed | it isn't closed |
| `target-before-the-value-is-looked-at` | V8 | `({ a: f().x } = undefined)` calls `f`, and then throws | it throws first |
| `text-of-a-function-without-a-name` | SpiderMonkey | some functions that promises make have a text without a space before the parentheses | leaves the text open; the page has a space there |
| `to-source-for-a-message` | SpiderMonkey | asks a value for `toSource` when it writes the message of an error | nobody is asked |
| `typed-array-that-is-sealed` | V8 | `Object.isSealed` is *true* for a typed array with elements that can't be extended | it is *false* |
| `uninitialized-before-the-value` | JavaScriptCore | `a = value` throws before it evaluates the value, when `a` has none yet and a function uses it | after it |
| `value-before-a-false-if` | SpiderMonkey | `eval("1; if (0) 2;")` is 1 | it is undefined |
| `value-before-super-without-this` | JavaScriptCore | `super.a = value` before `super()` evaluates the value, and then throws | it throws first |
| `value-of-an-elision` | SpiderMonkey, JavaScriptCore | `[, b] = values` reads the value of the first element | it steps over it |
| `variable-of-an-eval-over-a-parameter` | JavaScriptCore | where a parameter has a default, `eval("var x = 1")` in the body writes to a parameter `x` | it makes a variable of the body |
| `with-asks-once` | V8, SpiderMonkey, JavaScriptCore | the object of a `with` isn't asked a second time whether it has a name, or only in some places | it is asked again before each read and write |
| `with-counts-from-the-end-too-late` | V8 | `with` of a typed array counts a negative index from the length that is left after the value was converted | from the length at the start |
| `with-initializer-first` | V8, JavaScriptCore | `x = y` in a `with` looks for `y` first; JavaScriptCore does so for a default in a pattern | `x` is found first |
| `with-reads-before-it-writes` | JavaScriptCore | an assignment in a `with` and an `eval` reads the property first, when a `let` around both has its name | it only writes |
