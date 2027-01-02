import Ecma.Machine.Config
import Facts.Pages.Names
import Host.Test.Program

/-!
# What engines have beside the standard

ES2026 says which objects a realm has, and which properties they have at least. Every engine has more: `Error.captureStackTrace`, `RegExp.$1`, the `stack` of an error, what a later
edition brings and what a proposal tries. What is there depends on the version of a browser, and so does whether a text is a program. So where a script asks for what the standard
doesn't say, the run stops, on every page (spec 010 FR9).

* The built-in objects of a realm get guards: internal methods that stop for a name that an engine has there (`objects`). Which names these are comes from data about the browsers of today
  (`Names`). A name that no browser has is a property that is missing, as the standard says.
* Some algorithms do something else in the place of one of their steps (`changes`): where they would list all properties of such an object, or say that an error has no `stack` of
  its own, or that a text has an error.
* What the standard has and an engine hasn't yet is not there (`lacking`).

`lake exe facts-check engines` holds the page against what real engines print.
-/

namespace Facts.Page

open Ecma Ecma.Machine Ecma.Notation
open Host.Test (operation undef)

/-! ## Stopping -/

/-- Stop the run: no program defines this operation, and the host has no answer to it. -/
def dontKnow : Alg := Host.Test.atomic n%"Page.DontKnow" []

def stop (p : StepPath) : Notation.Step := .perform p (.call n%"Page.DontKnow" [])

def isOneOf (x : Name) (names : List Utf16) : Cond := .or (names.map fun s => .is (.var x) (.lit (.string s)))

end Facts.Page

namespace Facts.BuiltIns

open Ecma Ecma.Machine Ecma.Notation
open Host.Test (operation undef)
open Page (stop isOneOf)

def v (x : Name) : Expr := .var x
def yes : Expr := .lit (.bool true)
def no : Expr := .lit (.bool false)
def null : Expr := .lit .null

/-- An operation that returns a completion. -/
def completing (id : Name) (params : List Name) (steps : List Notation.Step) : Alg := { operation id params steps with completion := true }

/-! ## Names -/

/-- The words of a text with spaces between them. `word` is what was read of the next one, backwards. It's a recursion over the characters, so the kernel can compute it. `String.splitOn` is
none, and then nothing that hangs on these names could be computed in a proof. -/
def wordsOf : (word : List Char) → List Char → List String
  | [], [] => []
  | word, [] => [String.ofList word.reverse]
  | word, c :: cs => match c == ' ', word with
    | true, [] => wordsOf [] cs
    | true, word => String.ofList word.reverse :: wordsOf [] cs
    | false, word => wordsOf (c :: word) cs

/-- The names in a text with spaces between them. -/
def namesIn (s : String) : List Utf16 := (wordsOf [] s.toList).map Utf16.ofString

/-- What ES2026 has and not every engine, by the object that has it: V8 has no `Math.sumPrecise`. It is as if it weren't there, so the guard of the object stops a script that asks. -/
def lacking : List (Name × List Utf16) := [(n%"Math", [u%"sumPrecise"])]

/-- What engines and the texts after ES2026 have on a built-in object, or on what its instances inherit from. -/
def ofEngines (object : Name) : List Utf16 :=
  let more := (Names.ofBuiltIns.filter (·.1 == object)).flatMap fun (_, s) => namesIn s
  let gone := (lacking.filter (·.1 == object)).flatMap (·.2)
  more ++ gone

/-- A table of names, for `Ecma.Notation.Pred.isInTable`. -/
def tableOf (names : List Utf16) : List (Lit × Lit) := names.map fun s => (.string s, .bool true)

/-- What an engine gives an error beside what the standard gives it: words of its own, and where it was made. -/
def ofErrors : List Utf16 := [u%"message", u%"stack", u%"fileName", u%"lineNumber", u%"columnNumber", u%"line", u%"column", u%"sourceURL", u%"toSource"]

/-- What an engine says of the last call of a function (Legacy reflection features for functions). -/
def ofFunctions : List Utf16 := [u%"caller", u%"arguments"]

/-! ## Guards -/

/-- “Is there a property with this key on the object or on what it inherits from?”, without running any internal method. -/
def isInTheChain : Alg := operation n%"BuiltIns.IsInTheChain" [n%"O", n%"P"] [
  .while_ 1 (.not (.is (v n%"O") null)) [
    .if_ 0x0101 (.pred .hasOwnProperty [v n%"O", v n%"P"]) [.return_ 0x010101 yes] [],
    .set 0x0102 (v n%"O") (.field (v n%"O") n%"Prototype")],
  .return_ 2 no]

/-- Whether a String looks like the text of a Number: it has the characters of one, and doesn't begin like a word. This is known of the text of any Number, so a list can be read at an
index that isn't known. -/
def looksLikeANumber (x : Name) : Cond :=
  .and [.not (.pred .hasCodePointsOtherThan [v x, .list [.lit (.string u%"0123456789.-+eInfinityNaN")]]),
    .not (.or ([u%"a", u%"e", u%"f", u%"i", u%"n", u%"t", u%"y"].map fun s => .pred .startsWith [v x, .lit (.string s)]))]

/-- The mark of an object that has more in an engine: an internal method that nobody calls. Each kind of object has one of its own, and with it goes the table of its names. -/
def markOf (object : Name) : Name := n%"HasMore." * 2 ^ (8 * object.bytes.length) + object

/-- The objects that an engine has more on. -/
def withMore : List Name := (Names.ofBuiltIns.map (·.1) ++ lacking.map (·.1)).eraseDups

/-- Whether a name that an object hasn't is one that an engine may have there. What an index or a Symbol would name, the standard says. -/
def isUnknown : Alg := operation n%"BuiltIns.IsUnknown" [n%"O", n%"P"] <|
  [.if_ 1 (.not (.isA (v n%"P") .string)) [.return_ 0x0101 no] [],
    .if_ 2 (looksLikeANumber n%"P") [.return_ 0x0201 no] []] ++
  (withMore.mapIdx fun i object => .if_ (0x0300 + i) (.hasInternalMethod (v n%"O") (markOf object)) [
    .if_ (0x030000 + i) (.pred .isInTable [.lit (.enum (markOf object)), v n%"P"]) [.return_ (0x03000000 + i) yes] []] []) ++
  [.return_ 4 no]

/-- The internal methods that a built-in object has without its guard. Arrays and Strings have some of their own (§10.4.2, §10.4.3). -/
structure Kind where
  /-- for the names of its guards -/
  getOwnPropertyId : Name := n%"BuiltIns.GetOwnProperty"
  setId : Name := n%"BuiltIns.Set"
  definePropertyId : Name := n%"BuiltIns.DefineOwnProperty"
  getOwnProperty : Expr := .call n%"OrdinaryGetOwnProperty" [v n%"O", v n%"P"]
  defineOwnProperty : Name := n%"OrdinaryDefineOwnProperty"

def ordinary : Kind := {}

def array : Kind := { definePropertyId := n%"BuiltIns.ArrayDefineOwnProperty", defineOwnProperty := n%"Array exotic object.[[DefineOwnProperty]]" }

def string : Kind := {
  getOwnPropertyId := n%"BuiltIns.StringGetOwnProperty", setId := n%"BuiltIns.StringSet", definePropertyId := n%"BuiltIns.StringDefineOwnProperty"
  getOwnProperty := .mustBeNormal (.call n%"String exotic object.[[GetOwnProperty]]" [v n%"O", v n%"P"])
  defineOwnProperty := n%"String exotic object.[[DefineOwnProperty]]" }

/-- “The object has no such property, but an engine may.” -/
def unknownHere : Cond := .and [.is (v n%"own") undef, .is (.call n%"BuiltIns.IsUnknown" [v n%"O", v n%"P"]) yes]

/-- [[GetOwnProperty]]. Every lookup comes by here: [[Get]], [[HasProperty]] and [[Delete]] begin with it. -/
def Kind.guardedGetOwnProperty (k : Kind) : Alg := completing k.getOwnPropertyId [n%"O", n%"P"] [
  .let_ 1 n%"own" k.getOwnProperty,
  .if_ 2 unknownHere [stop 0x0201] [],
  .return_ 3 (v n%"own")]

/-- [[Set]], also for an object that inherits from this one. What an engine has by that name can be an accessor, or a property that can't be written. -/
def Kind.guardedSet (k : Kind) : Alg := completing k.setId [n%"O", n%"P", n%"V", n%"Receiver"] [
  .let_ 1 n%"own" k.getOwnProperty,
  .if_ 2 unknownHere [stop 0x0201] [],
  .return_ 3 (.returnIfAbrupt (.call n%"OrdinarySetWithOwnDescriptor" [v n%"O", v n%"P", v n%"V", v n%"Receiver", v n%"own"]))]

/-- [[DefineOwnProperty]], the same for a property that is made on the built-in object itself. -/
def Kind.guardedDefineOwnProperty (k : Kind) : Alg := completing k.definePropertyId [n%"O", n%"P", n%"Desc"] [
  .let_ 1 n%"own" k.getOwnProperty,
  .if_ 2 unknownHere [stop 0x0201] [],
  .return_ 3 (.returnIfAbrupt (.call k.defineOwnProperty [v n%"O", v n%"P", v n%"Desc"]))]

/-- [[GetOwnProperty]] of an object from which all errors inherit, or all functions. They are a script's own as often as not, and a script asks them for anything: `error.code`. So only
the names stop the run that engines have there. -/
def guardedFor (id : Name) (names : List Utf16) : Alg := completing id [n%"O", n%"P"] [
  .if_ 1 (isOneOf n%"P" names) [stop 0x0101] [],
  .return_ 2 (.call n%"OrdinaryGetOwnProperty" [v n%"O", v n%"P"])]

def getOwnPropertyOfErrors : Alg := guardedFor n%"BuiltIns.GetOwnPropertyOfErrors" ofErrors
def getOwnPropertyOfFunctions : Alg := guardedFor n%"BuiltIns.GetOwnPropertyOfFunctions" ofFunctions

/-- [[Set]] for an error, `this.lineNumber = 5`. An engine may have made a property of that name before. Then the value goes there all the same, but the property isn't enumerable, and here
it is: who asks for that is stopped (`enumerableKeys`, `descriptorOf`). The stack is an accessor in two engines, so nobody knows where the value goes. -/
def setOfErrors : Alg := completing n%"BuiltIns.SetOfErrors" [n%"O", n%"P", n%"V", n%"Receiver"] [
  .if_ 1 (isOneOf n%"P" [u%"stack", u%"toSource"]) [stop 0x0101] [],
  .let_ 2 n%"own" (.call n%"OrdinaryGetOwnProperty" [v n%"O", v n%"P"]),
  .return_ 3 (.returnIfAbrupt (.call n%"OrdinarySetWithOwnDescriptor" [v n%"O", v n%"P", v n%"V", v n%"Receiver", v n%"own"]))]

/-- The marks of guarded objects are internal methods, too, which nobody calls. All have the first. The second is on those where an engine has more that `for-in` and `Object.keys` show,
as `Error.stackTraceLimit` in V8. -/
def isBuiltIn : Name := n%"IsBuiltIn"
def showsMore : Name := n%"ShowsMore"

/-- Whose guard an object gets. -/
inductive Role where
  /-- A constructor or a namespace, `Map` or `Math`. -/
  | shared
  /-- What objects of one sort inherit from, `Map.prototype`. -/
  | prototype (k : Kind)
  | ofErrors
  | ofFunctions
  /-- What objects of a script inherit from. lean-web has asked all three engines for everything that their built-in objects have (`docs/open-points.md` there, §10.3), and names nothing more
  on these but `toSource`, which SpiderMonkey's shell has on 11 objects. A script that asks an object of its own for `toSource` isn't stopped. -/
  | plain

def Kind.guards (k : Kind) : List (Name × Alg) :=
  [(n%"GetOwnProperty", k.guardedGetOwnProperty), (n%"Set", k.guardedSet), (n%"DefineOwnProperty", k.guardedDefineOwnProperty)]

def Role.guards : Role → List (Name × Alg)
  | .shared => ordinary.guards ++ [(showsMore, Page.dontKnow), (isBuiltIn, Page.dontKnow)]
  | .prototype k => k.guards ++ [(isBuiltIn, Page.dontKnow)]
  | .ofErrors => [(n%"GetOwnProperty", getOwnPropertyOfErrors), (n%"Set", setOfErrors), (isBuiltIn, Page.dontKnow)]
  | .ofFunctions => [(n%"GetOwnProperty", getOwnPropertyOfFunctions), (isBuiltIn, Page.dontKnow)]
  | .plain => [(isBuiltIn, Page.dontKnow)]

/-- The built-in objects with properties of their own, by their names among the intrinsics of a realm. The two kinds of iterators that no script ever gets are not there. -/
def objects : List (Name × Role) :=
  [n%"Map", n%"Set", n%"Date", n%"JSON", n%"Math", n%"Array", n%"Error", n%"Proxy", n%"BigInt", n%"Number", n%"Object", n%"RegExp", n%"String", n%"Symbol", n%"Atomics", n%"Boolean",
    n%"Promise", n%"Reflect", n%"WeakMap", n%"WeakRef", n%"WeakSet", n%"DataView", n%"Function", n%"Iterator", n%"URIError", n%"EvalError", n%"Int8Array", n%"TypeError",
    n%"Int16Array", n%"Int32Array", n%"RangeError", n%"TypedArray", n%"Uint8Array", n%"ArrayBuffer", n%"SyntaxError", n%"Uint16Array", n%"Uint32Array", n%"Float16Array",
    n%"Float32Array", n%"Float64Array", n%"AsyncFunction", n%"BigInt64Array", n%"AggregateError", n%"BigUint64Array", n%"ReferenceError", n%"GeneratorFunction",
    n%"SharedArrayBuffer", n%"Uint8ClampedArray", n%"FinalizationRegistry", n%"AsyncGeneratorFunction", n%"Array.prototype [ Symbol.unscopables ]"].map (·, .shared) ++
  [n%"Map.prototype", n%"Set.prototype", n%"Date.prototype", n%"BigInt.prototype", n%"Number.prototype", n%"RegExp.prototype", n%"Symbol.prototype", n%"Boolean.prototype",
    n%"Promise.prototype", n%"WeakMap.prototype", n%"WeakRef.prototype", n%"WeakSet.prototype", n%"DataView.prototype", n%"GeneratorPrototype", n%"Iterator.prototype",
    n%"Int8Array.prototype", n%"Int16Array.prototype", n%"Int32Array.prototype", n%"MapIteratorPrototype", n%"SetIteratorPrototype", n%"TypedArray.prototype", n%"Uint8Array.prototype",
    n%"ArrayBuffer.prototype", n%"Uint16Array.prototype", n%"Uint32Array.prototype", n%"ArrayIteratorPrototype", n%"AsyncIteratorPrototype", n%"Float16Array.prototype",
    n%"Float32Array.prototype", n%"Float64Array.prototype", n%"AsyncGeneratorPrototype", n%"BigInt64Array.prototype", n%"IteratorHelperPrototype", n%"StringIteratorPrototype",
    n%"BigUint64Array.prototype", n%"SharedArrayBuffer.prototype", n%"Uint8ClampedArray.prototype", n%"RegExpStringIteratorPrototype", n%"WrapForValidIteratorPrototype",
    n%"FinalizationRegistry.prototype"].map (·, .prototype ordinary) ++
  [(n%"Array.prototype", .prototype array), (n%"String.prototype", .prototype string)] ++
  [n%"Error.prototype", n%"EvalError.prototype", n%"RangeError.prototype", n%"ReferenceError.prototype", n%"SyntaxError.prototype", n%"TypeError.prototype", n%"URIError.prototype",
    n%"AggregateError.prototype"].map (·, .ofErrors) ++
  [(n%"Function.prototype", .ofFunctions)] ++
  [n%"Object.prototype", n%"AsyncFunction.prototype", n%"GeneratorFunction.prototype", n%"AsyncGeneratorFunction.prototype"].map (·, .plain)

def setMethods (p : StepPath) (o : Expr) (methods : List (Name × Alg)) : List Notation.Step :=
  methods.mapIdx fun i (m, a) => .act (p * 256 + i + 1) .setInternalMethod [o, .lit (.field m), .lit (.algorithm a.id)]

/-- `Map.prototype` for `Map`. -/
def prototypeOf (name : Name) : Name := name * 2 ^ 80 + n%".prototype"

/-- Globals of ES2026 that a page has only when its server asks for that: without the headers `Cross-Origin-Opener-Policy` and `Cross-Origin-Embedder-Policy` no browser has a global
`SharedArrayBuffer`. They go, and then each is a name that browsers have and the page hasn't. -/
def ofTheServer : List Utf16 := [u%"SharedArrayBuffer"]

/-- `BuiltIns.Guard ( _realm_ )`: the built-in objects of a realm get their guards, and the marks of their tables: `Iterator` and `Iterator.prototype` have the same one, as the data says of
a name only that it belongs to `Iterator`. -/
def guard : Alg := operation n%"BuiltIns.Guard" [n%"realm"] <|
  let object (name : Name) : Expr := .field (.field (v n%"realm") n%"Intrinsics") name
  let global : Expr := .field (v n%"realm") n%"GlobalObject"
  (objects.mapIdx fun i (name, role) => setMethods (i + 1) (object name) role.guards).flatten ++
  (withMore.mapIdx fun i name => setMethods (0x0100 + i) (object name) [(markOf name, Page.dontKnow)] ++
    match objects.any (·.1 == prototypeOf name) with
    | true => setMethods (0x0200 + i) (object (prototypeOf name)) [(markOf name, Page.dontKnow)]
    | false => []).flatten ++
  (ofTheServer.mapIdx fun i name => .if_ (0x0300 + i) (.pred .hasOwnProperty [global, .lit (.string name)]) [.act ((0x0300 + i) * 256) .removeOwnProperty [.lit (.string name), global]] []) ++
  [.return_ 0xFF (.lit (.enum n%"unused"))]

/-! ## Errors -/

/-- `BuiltIns.MarkError ( _O_, _message_ )`: a constructor makes an error, so it is one that the script asked for. Its [[ErrorData]], which the standard never reads, keeps the message that
it is made with, or ~script~ without one. The machine leaves *undefined* there when it makes an error itself. -/
def markError : Alg := operation n%"BuiltIns.MarkError" [n%"O", n%"message"] [.set 1 (.field (v n%"O") n%"ErrorData") (v n%"message"), .return_ 2 (.lit (.enum n%"unused"))]

/-! ## What the algorithms do in the place of some steps -/

/-- All keys of an object. Nobody knows them of a built-in object, nor in which order a function or an `arguments` object has its own, and an error can have more. -/
def allOwnKeys : Alg := completing n%"BuiltIns.AllOwnKeys" [n%"O"] [
  .if_ 1 (.or [.hasInternalMethod (v n%"O") isBuiltIn, .hasInternalMethod (v n%"O") n%"Call", .hasSlot (v n%"O") n%"ErrorData", .hasSlot (v n%"O") n%"ParameterMap"]) [stop 0x0101] [],
  .return_ 2 (.returnIfAbrupt (.internalMethod (v n%"O") n%"OwnPropertyKeys" []))]

/-- The same for somebody who looks at enumerable properties alone. One that a script gave an error may be the engine's, and that isn't enumerable. -/
def enumerableKeys : Alg := completing n%"BuiltIns.EnumerableKeys" [n%"O"] [
  .if_ 1 (.hasInternalMethod (v n%"O") showsMore) [stop 0x0101] [],
  .if_ 2 (.hasSlot (v n%"O") n%"ErrorData") [
    .forEach 0x0201 n%"name" (.list (ofErrors.map fun s => .lit (.string s))) [
      .perform 0x020101 (.returnIfAbrupt (.call n%"BuiltIns.DescriptorOf" [v n%"O", v n%"name", no]))]] [],
  .return_ 3 (.returnIfAbrupt (.internalMethod (v n%"O") n%"OwnPropertyKeys" []))]

/-! ### `for-in`

The standard leaves open what a loop gives when its body changes the objects (§14.7.5.9). Here the keys of a prototype are read when the loop gets there. The engines read all of them at
the start, and each has rules of its own for what has changed since. They agree when nothing has, and also when the body deletes keys of the object or adds new ones. So the iterator
remembers the chain as it was (`chainForIn`), and a run stops where the loop would see something else. One case is left: SpiderMonkey skips a key that was deleted and is there again
before its turn. Nothing stops for that. -/

def slot (f : Name) : Expr := .field (v n%"iterator") f
def ofEntry (f : Name) : Expr := .field (v n%"entry") f

/-- An object of the chain as a loop finds it: its String keys, and those of them that are enumerable. What a Proxy is asked, and when, is another thing in each engine. -/
def entryForIn : Alg := operation n%"BuiltIns.EntryForIn" [n%"O"] [
  .if_ 1 (.isA (v n%"O") (.kind .proxy)) [stop 0x0101] [],
  .let_ 2 n%"all" (.list []),
  .let_ 3 n%"enumerable" (.list []),
  .forEach 4 n%"key" (.mustBeNormal (.call n%"BuiltIns.EnumerableKeys" [v n%"O"])) [
    .if_ 0x0401 (.isA (v n%"key") .string) [
      .act 0x040101 .append [v n%"key", v n%"all"],
      .let_ 0x040102 n%"own" (.mustBeNormal (.internalMethod (v n%"O") n%"GetOwnProperty" [v n%"key"])),
      .if_ 0x040103 (.is (.field (v n%"own") n%"Enumerable") yes) [.act 0x04010301 .append [v n%"key", v n%"enumerable"]] []] []],
  .return_ 5 (.record n%"Record" [n%"Object", n%"All", n%"Enumerable"] [v n%"O", v n%"all", v n%"enumerable"])]

/-- The chain from an object on. Where a TypedArray is in it, V8 and JavaScriptCore leave out the keys of its prototypes that are texts of Numbers. -/
def chainForIn : Alg := operation n%"BuiltIns.ChainForIn" [n%"O"] [
  .let_ 1 n%"chain" (.list []),
  .let_ 2 n%"isTyped" no,
  .while_ 3 (.not (.is (v n%"O") null)) [
    .let_ 0x0301 n%"entry" (.call n%"BuiltIns.EntryForIn" [v n%"O"]),
    .if_ 0x0302 (.is (v n%"isTyped") yes) [
      .forEach 0x030201 n%"key" (ofEntry n%"Enumerable") [.if_ 0x03020101 (looksLikeANumber n%"key") [stop 0x0302010101] []]] [],
    .if_ 0x0303 (.hasSlot (v n%"O") n%"TypedArrayName") [.set 0x030301 (v n%"isTyped") yes] [],
    .act 0x0304 .append [v n%"entry", v n%"chain"],
    .set 0x0305 (v n%"O") (.mustBeNormal (.internalMethod (v n%"O") n%"GetPrototypeOf" []))],
  .return_ 4 (v n%"chain")]

/-- CreateForInIterator (§14.7.5.10.1), which remembers the chain as well. [[Ahead]] is what the loop has still to come to, and [[Behind]] the objects that it has begun with. -/
def createForInIterator : Alg := operation n%"CreateForInIterator" [n%"object"] [
  .let_ 1 n%"iterator" (.call n%"OrdinaryObjectCreate" [.lit (.intrinsic n%"ForInIteratorPrototype"),
    .list ([n%"Object", n%"ObjectWasVisited", n%"VisitedKeys", n%"RemainingKeys", n%"Ahead", n%"Behind"].map fun f => .lit (.field f))]),
  .set 2 (slot n%"Object") (v n%"object"),
  .set 3 (slot n%"ObjectWasVisited") no,
  .set 4 (slot n%"VisitedKeys") (.list []),
  .set 5 (slot n%"RemainingKeys") (.list []),
  .set 6 (slot n%"Ahead") (.call n%"BuiltIns.ChainForIn" [v n%"object"]),
  .set 7 (slot n%"Behind") (.list []),
  .return_ 8 (v n%"iterator")]

/-- The keys of an object that the loop comes to. They have to be what they were at the start, and no object before may have got one of them since: that would hide it in some engines. -/
def keysForIn : Alg := completing n%"BuiltIns.KeysForIn" [n%"O", n%"iterator"] [
  .let_ 1 n%"entry" (.prim .first [slot n%"Ahead"]),
  .act 2 .removeFirst [slot n%"Ahead"],
  .let_ 3 n%"now" (.call n%"BuiltIns.EntryForIn" [v n%"O"]),
  .forEach 4 n%"f" (.list [.lit (.field n%"All"), .lit (.field n%"Enumerable")]) [
    .if_ 0x0401 (.is (v n%"f") (.lit (.field n%"All")))
      [.let_ 0x040101 n%"old" (ofEntry n%"All"), .let_ 0x040102 n%"new" (.field (v n%"now") n%"All")]
      [.let_ 0x040103 n%"old" (ofEntry n%"Enumerable"), .let_ 0x040104 n%"new" (.field (v n%"now") n%"Enumerable")],
    .if_ 0x0402 (.not (.compare .eq (.prim .listLength [v n%"old"]) (.prim .listLength [v n%"new"]))) [stop 0x040201] [],
    .let_ 0x0403 n%"i" (.lit (.math 0 1)),
    .forEach 0x0404 n%"key" (v n%"old") [
      .if_ 0x040401 (.not (.is (v n%"key") (.index (v n%"new") (v n%"i")))) [stop 0x04040101] [],
      .set 0x040402 (v n%"i") (.prim .add [v n%"i", .lit (.math 1 1)])]],
  .forEach 5 n%"before" (slot n%"Behind") [
    .forEach 0x0501 n%"key" (ofEntry n%"Enumerable") [
      .if_ 0x050101 (.pred .hasOwnProperty [.field (v n%"before") n%"Object", v n%"key"]) [
        .if_ 0x05010101 (.not (.contains (.field (v n%"before") n%"All") (v n%"key"))) [stop 0x0501010101] []] []]],
  .act 6 .append [v n%"entry", slot n%"Behind"],
  .return_ 7 (ofEntry n%"All")]

/-- A key's turn. It is still there or not, but whether it is enumerable must not have changed. -/
def propertyForIn : Alg := completing n%"BuiltIns.PropertyForIn" [n%"O", n%"P", n%"iterator"] [
  .let_ 1 n%"own" (.returnIfAbrupt (.internalMethod (v n%"O") n%"GetOwnProperty" [v n%"P"])),
  .if_ 2 (.not (.is (v n%"own") undef)) [
    .let_ 0x0201 n%"entry" (.prim .last [slot n%"Behind"]),
    .if_ 0x0202 (.contains (ofEntry n%"Enumerable") (v n%"P"))
      [.let_ 0x020201 n%"was" yes]
      [.let_ 0x020202 n%"was" no],
    .if_ 0x0203 (.not (.is (.field (v n%"own") n%"Enumerable") (v n%"was"))) [stop 0x020301] []] [],
  .return_ 3 (v n%"own")]

/-- The next object of the chain, which has to be the one from the start. -/
def prototypeForIn : Alg := completing n%"BuiltIns.PrototypeForIn" [n%"O", n%"iterator"] [
  .let_ 1 n%"prototype" (.returnIfAbrupt (.internalMethod (v n%"O") n%"GetPrototypeOf" [])),
  .if_ 2 (.pred .isEmpty [slot n%"Ahead"])
    [.if_ 0x0201 (.not (.is (v n%"prototype") null)) [stop 0x020101] []]
    [.let_ 0x0202 n%"entry" (.prim .first [slot n%"Ahead"]),
      .if_ 0x0203 (.not (.is (v n%"prototype") (ofEntry n%"Object"))) [stop 0x020301] []],
  .return_ 3 (v n%"prototype")]

/-! ### Others -/

/-- A property of an object itself, for somebody who doesn't ask what it inherits. An error can have one of the engine's. -/
def ownPropertyOf : Alg := completing n%"BuiltIns.OwnPropertyOf" [n%"O", n%"P"] [
  .if_ 1 (.and [.hasInternalMethod (v n%"O") n%"Call", isOneOf n%"P" ofFunctions]) [stop 0x0101] [],
  .let_ 2 n%"own" (.returnIfAbrupt (.internalMethod (v n%"O") n%"GetOwnProperty" [v n%"P"])),
  .if_ 3 (.and [.is (v n%"own") undef, .hasSlot (v n%"O") n%"ErrorData", isOneOf n%"P" ofErrors]) [stop 0x0301] [],
  .return_ 4 (v n%"own")]

/-- The same for somebody who sees whether it is enumerable. `isAsked` is *false* for a key that may not be there. -/
def descriptorOf : Alg := completing n%"BuiltIns.DescriptorOf" [n%"O", n%"P", n%"isAsked"] [
  .if_ 1 (.is (v n%"isAsked") yes)
    [.let_ 0x0101 n%"own" (.returnIfAbrupt (.call n%"BuiltIns.OwnPropertyOf" [v n%"O", v n%"P"]))]
    [.let_ 0x0102 n%"own" (.call n%"OrdinaryGetOwnProperty" [v n%"O", v n%"P"])],
  .if_ 2 (.and [.not (.is (v n%"own") undef), .hasSlot (v n%"O") n%"ErrorData", isOneOf n%"P" ofErrors]) [
    .if_ 0x0201 (.is (.field (v n%"own") n%"Enumerable") yes) [stop 0x020101] []] [],
  .return_ 3 (v n%"own")]

def askedDescriptorOf : Alg := completing n%"BuiltIns.AskedDescriptorOf" [n%"O", n%"P"] [
  .return_ 1 (.returnIfAbrupt (.call n%"BuiltIns.DescriptorOf" [v n%"O", v n%"P", yes]))]

/-- A script defines a property of an error that the engine may have made before: then only what the script says of it changes. -/
def definePropertyOrThrow : Alg := completing n%"BuiltIns.DefinePropertyOrThrow" [n%"O", n%"P", n%"desc"] [
  .perform 1 (.returnIfAbrupt (.call n%"BuiltIns.OwnPropertyOf" [v n%"O", v n%"P"])),
  .return_ 2 (.returnIfAbrupt (.call n%"DefinePropertyOrThrow" [v n%"O", v n%"P", v n%"desc"]))]

def defineOwnPropertyOf : Alg := completing n%"BuiltIns.DefineOwnPropertyOf" [n%"O", n%"P", n%"desc"] [
  .perform 1 (.returnIfAbrupt (.call n%"BuiltIns.OwnPropertyOf" [v n%"O", v n%"P"])),
  .return_ 2 (.returnIfAbrupt (.internalMethod (v n%"O") n%"DefineOwnProperty" [v n%"P", v n%"desc"]))]

/-- The digits of a Number. The engines write others where the radix is no power of two, but for 10: V8 has an algorithm of its own, and SpiderMonkey writes a large integer to its last
digit (§6.1.6.1.20). They agree on an integer that is exact. -/
def numberToString : Alg := operation n%"BuiltIns.NumberToString" [n%"x", n%"radix"] [
  .if_ 1 (.or ([10, 16, 2, 8, 32, 4].map fun n => .is (v n%"radix") (.lit (.math n 1)))) [.return_ 0x0101 (.call n%"Number::toString" [v n%"x", v n%"radix"])] [],
  .if_ 2 (.isA (v n%"x") (.kind .integralNumber)) [
    .if_ 0x0201 (.compare .le (.prim .abs [.prim .toMath [v n%"x"]]) (.prim .pow [.lit (.math 2 1), .lit (.math 53 1)])) [
      .return_ 0x020101 (.call n%"Number::toString" [v n%"x", v n%"radix"])] []] [],
  .if_ 3 (.or [.is (v n%"x") (.lit (.number .nan)), .is (v n%"x") (.lit (.number (.infinity false))), .is (v n%"x") (.lit (.number (.infinity true)))]) [
    .return_ 0x0301 (.call n%"Number::toString" [v n%"x", v n%"radix"])] [],
  stop 4,
  .return_ 5 (.lit (.string u%""))]

/-- Annex B.3.2.1 to B.3.2.3: a function in a block becomes a variable of the function around it as well, unless a declaration in a block between them has its name. Where that one is a
function, too, V8 and SpiderMonkey make the variable all the same. So two functions in blocks, one inside of the other, must not have one name. -/
def namesakes : Alg := operation n%"BuiltIns.Namesakes" [n%"f", n%"F"] [
  .let_ 1 n%"n" (v n%"f"),
  .repeat_ 2 [
    .set 0x0201 (v n%"n") (.prim .closest [.list ([n%"Block", n%"CaseBlock", n%"FunctionBody", n%"ScriptBody"].map fun s => .lit (.nonterminal s)), v n%"n"]),
    .if_ 0x0202 (.or ([n%"FunctionBody", n%"ScriptBody"].map (isInstance n%"n"))) [.return_ 0x020201 undef] [],
    .let_ 0x0203 n%"declarations" (.sdo n%"LexicallyScopedDeclarations" (v n%"n") []),
    .if_ 0x0204 (.not (.contains (v n%"declarations") (v n%"f"))) [
      .forEach 0x020401 n%"d" (v n%"declarations") [
        .if_ 0x02040101 (.and [.not (.or ([n%"LexicalDeclaration", n%"ClassDeclaration"].map (isInstance n%"d"))), .contains (.sdo n%"BoundNames" (v n%"d") []) (v n%"F")])
          [stop 0x0204010101] []]] []]]
where
  isInstance (x s : Name) : Cond := .pred .isInstanceOf [v x, .lit (.nonterminal s)]

/-- Something else in the place of a step. -/
inductive Change where
  /-- A call of an internal method is one of an operation, which gets the object first, and some more at the end. -/
  | method (m to : Name) (more : List Expr := [])
  /-- A call of an operation is one of another operation, which gets some more at the end. -/
  | call (name to : Name) (more : List Expr := [])
  /-- Where an error is thrown, the run stops. -/
  | stopsFor (error : Name)
  /-- A call comes after the step that gives a variable its value. -/
  | after (x : Name) (e : Expr)
  /-- Before one step the run stops when a condition holds. -/
  | stopsBefore (p : StepPath) (c : Cond)

def Change.expr (c : Change) : Expr → Expr
  | .returnIfAbrupt e => .returnIfAbrupt (c.expr e)
  | .internalMethod o m args => match c with
    | .method m' to more => match Nat.beq m m' with
      | true => .call to (o :: args ++ more)
      | false => .internalMethod o m args
    | _ => .internalMethod o m args
  | .call a args => match c with
    | .call a' to more => match Nat.beq a a' with
      | true => .call to (args ++ more)
      | false => .call a args
    | _ => .call a args
  | e => e
termination_by structural e => e

/-- What comes before a step. -/
def Change.before (c : Change) (s : Notation.Step) : List Notation.Step := match c with
  | .stopsBefore q when_ =>
    let isIt := match s with
      | .return_ p _ | .throw_ p _ => Nat.beq p q
      | _ => false
    match isIt with
    | true => [.if_ q when_ [stop (q * 256)] []]
    | false => []
  | _ => []

/-- What comes behind a step. -/
def Change.behind (c : Change) (s : Notation.Step) : List Notation.Step := match c, s with
  | .after x e, .let_ p y _ => match Nat.beq x y with
    | true => [.perform p e]
    | false => []
  | _, _ => []

mutual
def Change.step (c : Change) : Notation.Step → Notation.Step
  | .let_ p x e => .let_ p x (c.expr e)
  | .set p t e => .set p t (c.expr e)
  | .perform p e => .perform p (c.expr e)
  | .return_ p e => .return_ p (c.expr e)
  | .if_ p t as bs => .if_ p t (c.steps as) (c.steps bs)
  | .while_ p t as => .while_ p t (c.steps as)
  | .until_ p t as => .until_ p t (c.steps as)
  | .repeat_ p as => .repeat_ p (c.steps as)
  | .forEach p x xs as => .forEach p x xs (c.steps as)
  | .throw_ p error => match c with
    | .stopsFor error' => match Nat.beq error error' with
      | true => stop p
      | false => .throw_ p error
    | _ => .throw_ p error
  | s => s
termination_by structural s => s
def Change.steps (c : Change) : List Notation.Step → List Notation.Step
  | [] => []
  | s :: ss => c.before s ++ c.step s :: (c.behind s ++ c.steps ss)
termination_by structural ss => ss
end

def Change.alg (c : Change) (a : Alg) : Alg := match a.body with
  | .steps ss => { a with body := .steps (c.steps ss) }
  | _ => a

/-- `BuiltIns.MustBeAProgram ( _result_ )`: what came of the text of a script. A list of errors stops the run, for a text with an error here can be a program with the syntax of a later edition.
Every script comes by here: those of a page, one that a script makes, and the text that a timer is given. -/
def mustBeAProgram : Alg := operation n%"BuiltIns.MustBeAProgram" [n%"result"] [.if_ 1 (.isA (v n%"result") (.kind .list)) [stop 0x0101] [], .return_ 2 (.lit (.enum n%"unused"))]

/-- `BuiltIns.LengthOfABuffer ( _value_ )`: `ToIndex` for a new ArrayBuffer. V8 looks at the options before it throws for a length above 2^53 - 1, so the run stops there. -/
def lengthOfABuffer : Alg := { completing n%"BuiltIns.LengthOfABuffer" [n%"value"] [
  .let_ 1 n%"length" (.returnIfAbrupt (.call n%"ToIntegerOrInfinity" [v n%"value"])),
  .if_ 2 (.compare .gt (v n%"length") (.lit (.math 9007199254740991 1))) [stop 0x0201] [],
  .if_ 3 (.compare .lt (v n%"length") (.lit (.math 0 1))) [.throw_ 0x0301 n%"RangeError"] [],
  .return_ 4 (v n%"length")] with quantities := true }

/-- What changes, by the algorithms that it is in. For the same reason `eval`, `Function` and `RegExp` stop where the standard throws a SyntaxError. -/
def changes : List (Name × List Change) :=
  let all : Change := .method n%"OwnPropertyKeys" allOwnKeys.id
  let enumerable : Change := .method n%"OwnPropertyKeys" enumerableKeys.id
  let own : Change := .method n%"GetOwnProperty" ownPropertyOf.id
  let described : Change := .method n%"GetOwnProperty" askedDescriptorOf.id
  let named : Change := .after n%"F" (.call namesakes.id [v n%"f", v n%"F"])
  let made : Change := .after n%"O" (.call markError.id [v n%"O", .lit (.enum n%"script")])
  let madeWith : Change := .after n%"msg" (.call markError.id [v n%"O", v n%"msg"])
  [n%"%Error%", n%"%EvalError%", n%"%RangeError%", n%"%ReferenceError%", n%"%SyntaxError%", n%"%TypeError%", n%"%URIError%", n%"%AggregateError%"].map (·, [made, madeWith]) ++
  [(n%"GetOwnPropertyKeys", [all]), (n%"%Object.getOwnPropertyDescriptors%", [all]), (n%"%Reflect.ownKeys%", [all]), (n%"Proxy exotic object.[[OwnPropertyKeys]]", [all]),
    (n%"EnumerableOwnProperties", [enumerable]), (n%"CopyDataProperties", [enumerable]), (n%"%Object.assign%", [enumerable]),
    (n%"%ForInIteratorPrototype.next%", [.method n%"OwnPropertyKeys" keysForIn.id [v n%"O"], .method n%"GetOwnProperty" propertyForIn.id [v n%"O"],
      .method n%"GetPrototypeOf" prototypeForIn.id [v n%"O"]]),
    (n%"HasOwnProperty", [own]), (n%"%Object.getOwnPropertyDescriptor%", [described]), (n%"%Reflect.getOwnPropertyDescriptor%", [described]),
    (n%"%Object.prototype.propertyIsEnumerable%", [described]), (n%"Proxy exotic object.[[GetOwnProperty]]", [described]),
    (n%"%Object.defineProperty%", [.call n%"DefinePropertyOrThrow" definePropertyOrThrow.id]),
    (n%"ObjectDefineProperties", [enumerable, .call n%"DefinePropertyOrThrow" definePropertyOrThrow.id]),
    (n%"%Reflect.defineProperty%", [.method n%"DefineOwnProperty" defineOwnPropertyOf.id]),
    (n%"%Number.prototype.toString%", [.call n%"Number::toString" numberToString.id]), (n%"%ArrayBuffer%", [.call n%"ToIndex" lengthOfABuffer.id]),
    (n%"FunctionDeclarationInstantiation", [named]), (n%"GlobalDeclarationInstantiation", [named]), (n%"EvalDeclarationInstantiation", [named]),
    (n%"ParseScript", [.after n%"script" (.call mustBeAProgram.id [v n%"script"])]), (n%"ParseModule", [.after n%"body" (.call mustBeAProgram.id [v n%"body"])]),
    (n%"PerformEval", [.stopsFor n%"SyntaxError"]), (n%"CreateDynamicFunction", [.stopsFor n%"SyntaxError"]), (n%"RegExpInitialize", [.stopsFor n%"SyntaxError"])]

def keyOf : PropertyDef → PropKey
  | .data k .. | .accessor k .. => k
  | .only _ _ p => keyOf p

def changed (changes : List (Name × List Change)) (P : Notation.Program) : Notation.Program :=
  { P with algs := changes.foldl (fun algs (id, cs) => algs.modify (fun a => cs.foldl (fun a c => c.alg a) a) id) P.algs }

/-- The program of the language, as far as all engines do what it says. -/
def asFarAsKnown (P : Notation.Program) : Notation.Program :=
  { P with
    algs := (changes.foldl (fun algs (id, cs) => algs.modify (fun a => cs.foldl (fun a c => c.alg a) a) id) P.algs).modify
      (fun a => { a with body := createForInIterator.body }) createForInIterator.id
    intrinsics := lacking.foldl (fun os (id, names) => os.modify (fun o =>
      { o with properties := o.properties.filter fun p => !names.any fun s => decide (keyOf p = .string s) }) id) P.intrinsics }

/-- The tables that come to those of a page. -/
def tables : List (Name × List (Lit × Lit)) := withMore.map fun object => (markOf object, tableOf (ofEngines object))

/-- The algorithms that come to those of a page. -/
def algs : List Alg := [guard, isInTheChain, isUnknown, ordinary.guardedGetOwnProperty, ordinary.guardedSet, ordinary.guardedDefineOwnProperty, array.guardedDefineOwnProperty,
  string.guardedGetOwnProperty, string.guardedSet, string.guardedDefineOwnProperty, getOwnPropertyOfErrors, setOfErrors, getOwnPropertyOfFunctions, allOwnKeys, enumerableKeys,
  markError, entryForIn, chainForIn, keysForIn, propertyForIn, prototypeForIn, ownPropertyOf, descriptorOf, askedDescriptorOf, definePropertyOrThrow, defineOwnPropertyOf, numberToString, namesakes,
  mustBeAProgram, lengthOfABuffer]

end Facts.BuiltIns
