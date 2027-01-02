import ReactDom.Elements
import ReactDom.Try

/-!
# The description of elements beside React itself

Calls of `jsx` and `createElement` are made here and written as JSON. `tests/react-dom/elements.js` has React run them, and this compares what comes back with the functions of `Elements.lean`:
each property in its order, whether `props` is the very object that the call got, and what React DOM writes for the element with `html` of its tree. First come calls for each line of both
functions, and behind them random ones (spec 031 FR7).
-/

namespace ReactDom.Elements.Try

open Ecma Ecma.Machine EcmaEngine Facts.Pieces Facts.Syntax.Random ReactDom.Try

/-- The three files of React that the description speaks of. -/
def filesOfElements : String :=
  " ".intercalate ["1e46f15002696985e80c61d47aaa30dabb03c954270a690f5f7dfbbacfa9002b", "0b5529981841afa1b58c76ba85c29bb681ff5f07cd8cde6a10b967d3915b8e1c", server]

/-- A value, as `elements.js` makes one. -/
inductive Made where
  | val (v : Val sorts)
  | object (ps : List (Text × Made))
  | list (es : List Made)
  /-- a call of `jsx` or of `createElement` -/
  | call (isJsx : Bool) (args : List Made)
deriving Inhabited

/-- The Symbols of `elements.js` have the numbers 0 to 2, and its functions 10 and 11. The second one has `defaultProps`. -/
def loaded : Loaded := { element := 0, fragment := 1, isFunction := fun r => r == 10 || r == 11, hasDefaults := fun r => r == 11 }

/-- What the description says of it. -/
partial def Made.data : Made → Option Data
  | .val v => some (.val v)
  | .object ps => (ps.mapM fun (p : Text × Made) => p.2.data.map fun d => (p.1, d)).map .object
  | .list es => (es.mapM Made.data).map .list
  | .call isJsx es => (es.mapM Made.data).bind (if isJsx then jsx loaded else createElement loaded)

/-- Whether the properties of the element are the very object that the call got. -/
def Made.keeps : Made → Bool
  | .call true (_ :: .object ps :: _) => keepsProps (ps.map fun p => (p.1, .val .undefined))
  | _ => false

/-! ## As JSON -/

def valText : Val sorts → String
  | .undefined => "[\"u\"]"
  | .null => "[\"n\"]"
  | .bool b => listed ["\"b\"", toString b]
  | .str s => listed ["\"t\"", quoted s.units]
  | .num x => listed ["\"x\"", if x == .zero true then "\"-0\"" else quoted (numberText x)]
  | .big n => listed ["\"i\"", quoted (toString (n : Int))]
  | .sym r => listed ["\"s\"", toString (r : Nat)]
  | .obj r => listed ["\"f\"", toString ((r : Nat) - 10)]
  | _ => "?"

partial def Made.json : Made → String
  | .val v => valText v
  | .object ps => listed ["\"o\"", listed (ps.map fun p => listed [quoted p.1.units, p.2.json])]
  | .list es => listed ["\"l\"", listed (es.map Made.json)]
  | .call isJsx es => listed ["\"c\"", toString isJsx, listed (es.map Made.json)]

partial def dataText : Data → String
  | .val v => valText v
  | .object ps => listed ["\"o\"", listed ((inOrder ps).map fun p => listed [quoted p.1.units, dataText p.2])]
  | .list ds => listed ["\"l\"", listed (ds.map dataText)]
  | .content _ => "?"

/-! ## A call for each line -/

def t (s : String) : Made := .val (.str (.ofUnits (s : Units)))
def n (k : Int) : Made := .val (.num (.ofRat k))
def u : Made := .val .undefined
def null : Made := .val .null
def symbol (k : Nat) : Made := .val (.sym k)
def o (ps : List (String × Made)) : Made := .object (ps.map fun p => (.ofUnits (p.1 : Units), p.2))
def div (ps : List (String × Made)) (more : List Made := []) : Made := .call true (t "div" :: o ps :: more)
def create (ps : List (String × Made)) (more : List Made := []) : Made := .call false (t "div" :: o ps :: more)

/-- Calls of `jsx`. -/
def callsOfJsx : List Made := [
  div [], div [("id", t "a")], .call true [t "div", null], .call true [t "div"], .call true [t "div", t "text"], .call true [symbol 1, o [("children", t "a")]], .call true [u, o []],
  -- line 15 and 16: where the key comes from
  div [("id", t "a")] [t "k"], div [] [u], div [] [null], div [] [n 7], div [] [.val (.bool false)], div [] [.val (.big 12)], div [] [symbol 2], div [] [o []], div [] [t "", t "more"],
  div [("key", t "own")] [t "other"], div [("key", u)] [t "other"], div [("key", u)], div [("key", null)], div [("key", n 0)], div [("key", symbol 2)], div [("key", n 1)] [symbol 2],
  div [("key", symbol 2)] [n 1], div [("key", .list [])], div [("key", .val (.num (.zero true)))], div [("key", .val (.num .nan))],
  -- line 17 to 21: a copy without the key, in the order of a loop over the names
  div [("b", n 1), ("key", n 2), ("a", n 3)], div [("b", n 1), ("10", n 2), ("key", n 3), ("2", n 4), ("01", n 5), ("-1", n 6), ("4294967294", n 7), ("4294967295", n 8), ("0", n 9)],
  div [("b", n 1), ("10", n 2), ("2", n 4)], div [("key", n 1), ("__proto__", null), ("id", t "a")], div [("key", n 1), ("__proto__", o [("ref", n 1)])], div [("__proto__", null), ("id", t "a")],
  div [("key", n 1), ("__self", n 2), ("__source", n 3)], div [("key", n 1), ("children", .list [t "a", t "b"])],
  -- line 22 and 27: the reference
  div [("ref", n 0)], div [("ref", u)], div [("ref", null)], div [("ref", o [("current", null)])], div [("ref", .val (.obj 10)), ("key", n 1)], div [("key", n 1), ("ref", .val (.bool false))]]

/-- Calls of `createElement`. -/
def callsOfCreateElement : List Made := [
  .call false [], .call false [t "div"], .call false [t "div", null], .call false [t "div", u], .call false [t "div", .val (.bool false)], .call false [t "div", n 5],
  .call false [t "div", t "ab"], .call false [t "div", .list [n 1]], .call false [t "div", symbol 2],
  -- line 458 to 463: the key, and a copy without three names
  create [], create [("key", t "k"), ("id", t "a")], create [("key", u)], create [("key", symbol 2)], create [("key", o [])], create [("b", n 1), ("__self", n 2), ("1", n 3), ("__source", n 4), ("key", n 5), ("0", n 6)],
  create [("__proto__", null)], create [("hasOwnProperty", n 1), ("id", t "a")],
  -- line 464 to 470: the children
  create [] [u], create [] [null], create [("children", n 1), ("id", t "a")], create [("children", n 1), ("id", t "a")] [n 2], create [("children", n 1)] [u], create [("children", n 1), ("id", t "a")] [n 2, n 3],
  create [] [t "a", u, null, .val (.bool true), .list [t "b", t "c"]], create [] [.list []], create [] [.list [t "a"]],
  -- line 471 to 474: what a type has of its own
  .call false [.val (.obj 10), null], .call false [.val (.obj 11), null], .call false [o [("defaultProps", o [("id", n 1)])], null], .call false [o [("defaultProps", u)], null], .call false [o [], null],
  .call false [.list [], null], .call false [null, null], .call false [t "", null], .call false [symbol 1, null, t "a", t "b"],
  -- line 80: the reference
  create [("ref", n 0)], create [("ref", u)], create [("ref", o [("current", null)])], create [("ref", .val (.obj 10)), ("id", t "a")]]

/-- What React DOM reads in an element. -/
def callsOfBoth : List Made := [
  div [("children", div [("children", t "a")])], div [("children", .list [t "a", n 1, .val (.big 2), t "", .val (.bool true), t "b", null, u, .list [t "c"]])], div [("children", .val (.bool false))],
  .call true [t "br", o []], .call true [t "br", o [("children", null)]], .call true [t "br", o [("children", .val (.bool false))]], create [("id", t "a"), ("0", t "b"), ("title", n 1)] [t "x"],
  .call true [symbol 1, o [("id", t "a"), ("children", .list [div [], .call false [symbol 1, null, t "a"]])], t "k"], .call true [.val (.obj 10), o [("children", t "a")]],
  div [("ref", o []), ("onClick", .val (.obj 10)), ("id", symbol 2), ("title", .val (.bool true)), ("hidden", .val (.bool true)), ("lang", u)], div [("children", o [("a", n 1)])],
  .call true [symbol 2, o [("children", t "a")]], div [("children", symbol 2)], div [("id", o [])], .list [t "a", t "b"], t "a", null]

/-! ## Random calls -/

def someVal : Gen (Val sorts) := do
  match ← below 12 with
  | 0 | 1 => return .undefined
  | 2 => return .null
  | 3 => return .bool (← flag)
  | 4 | 5 => return .num (← someNumber)
  | 6 => return .big (Int.ofNat (← below 1000000) - 500000)
  | 7 => return .sym (← below 3)
  | 8 => return .obj (10 + (← below 2))
  | _ => return .str (.ofUnits (← someText))

def namesOfProps : List Units := ["key", "key", "key", "ref", "ref", "children", "children", "__self", "__source", "__proto__", "0", "1", "10", "2", "01", "id", "title", "className", "onClick",
  "hidden", "type", "props", "$$typeof", "defaultProps", "toString", "constructor", "hasOwnProperty", "a b", "", ([0xD800] : Units)]

mutual
partial def someMade (depth : Nat) : Gen Made := do
  if depth == 0 then return .val (← someVal)
  match ← below 10 with
  | 0 | 1 => return .val (← someVal)
  | 2 => return ← someObject (depth - 1)
  | 3 => return .list (← listOf 0 3 (someMade (depth - 1)))
  | _ => someCall (depth - 1)
partial def someObject (depth : Nat) : Gen Made := do
  let mut ps : List (Text × Made) := []
  for _ in [0:← below 5] do
    let name := Text.ofUnits (← if (← below 20) == 0 then someText else oneOf namesOfProps)
    if !ps.any (·.1 = name) then ps := ps ++ [(name, ← someMade depth)]
  return .object ps
partial def someCall (depth : Nat) : Gen Made := do
  let type ← match ← below 8 with
    | 0 => someMade depth
    | 1 | 2 => pure (.val (.sym 1))
    | 3 => pure (.val (.obj 10))
    | _ => pure (.val (.str (.ofUnits (← oneOf tags))))
  let config ← if (← below 8) == 0 then someMade depth else someObject depth
  let args := type :: config :: (← listOf 0 (if ← flag then 1 else 3) (someMade depth))
  return .call (← flag) (if (← below 40) == 0 then args.take 1 else args)
end

partial def Made.size : Made → Nat
  | .val _ => 1
  | .object ps => 1 + (ps.map fun p => p.2.size).sum
  | .list es | .call _ es => 1 + (es.map Made.size).sum

/-! ## The comparison -/

/-- What the description says of one of them: what comes back, whether its properties are the object of the call, and what React DOM writes for it. -/
def Made.says (e : Made) : Option (String × Bool × Option String) := e.data.map fun d =>
  (dataText d, e.keeps, match (nodeOf loaded d).bind treeOf with
    | some tree => if tree.isDescribed then some (quoted (html tree)) else none
    | none => none)

/-- Runs the calls by hand and `count` random ones, and says how many of them React answers as the description says. -/
def check (folder script : String) (count seed : Nat) : IO UInt32 := do
  let byHand := callsOfJsx ++ callsOfCreateElement ++ callsOfBoth
  let all := byHand ++ (((List.range count).mapM fun i => someCall (i % 4) : Gen (List Made)).run (UInt64.ofNat (2 * seed + 1)) |>.1)
  let node ← IO.Process.spawn { cmd := "node", args := #[script, folder], stdin := .piped, stdout := .piped }
  let (input, node) ← node.takeStdin
  let output ← IO.asTask node.stdout.readToEnd
  input.putStr ("\n".intercalate (all.map Made.json) ++ "\n")
  input.flush
  drop input
  let text ← IO.ofExcept (← IO.wait output)
  let code ← node.wait
  let lines := text.splitOn "\n"
  if code != 0 || lines.head? != some filesOfElements then IO.eprintln s!"React's files in {folder} aren't those of 19.3.1"; return 2
  let mut (said, written, threw, silent) := (0, 0, 0, 0)
  let mut wrong := []
  for (e, got) in all.zip lines.tail do
    match e.says, got.splitOn "\t" with
    | some (value, same, page), [value', same', page'] =>
      said := said + 1
      if page.isSome then written := written + 1
      if value != value' || toString same != same' || (page.any (· != page')) then wrong := (e, got, s!"{value}\t{same}\t{page.getD "-"}") :: wrong
    | some (value, _), _ => wrong := (e, got, value) :: wrong
    | none, [_] => threw := threw + 1
    | none, _ => silent := silent + 1
  for (e, got, want) in (wrong.mergeSort fun a b => a.1.size ≤ b.1.size).take 5 do
    IO.println s!"{e.json}\n  React: {got}\n  here:  {want}"
  IO.println s!"{said - wrong.length} of {said} calls give the same, and React DOM writes the same for {written} of them. It throws an error for {threw}, and nothing is said of {silent}"
  return if wrong.isEmpty && lines.length == all.length + 2 then 0 else 1
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

end ReactDom.Elements.Try
