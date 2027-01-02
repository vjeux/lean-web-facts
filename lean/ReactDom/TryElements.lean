import ReactDom.Children
import ReactDom.Try

/-!
# The description of elements beside React itself

Calls of `jsx`, `createElement`, `cloneElement`, `isValidElement` and the functions of `Children` are made here and written as JSON. `tests/react-dom/elements.js` has React run them, and this compares
what comes back with the functions of `Elements.lean` and `Children.lean`: each property in its order, which elements and which `props` are new objects and which are the very ones that were given,
what React DOM writes for the element with `html` of its tree, and what `Children.map` and `Children.forEach` give to the function of the page in each call. First come calls for each line of these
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
  /-- a call of this function of React -/
  | call (name : String) (args : List Made)
  /-- a call of `Children.map` or `Children.forEach`, with a function of the page that returns the next one of these in each call, and begins again after the last one -/
  | each (name : String) (children : Made) (returns : List Made)
  /-- the child that this function has got -/
  | child
deriving Inhabited

/-- The Symbols of `elements.js` have the numbers 0 to 4, its functions 10 to 12, and its contexts 20 and 21. The second function has `defaultProps`. -/
def loaded : Loaded :=
  { element := 0, fragment := 1, isFunction := fun r => 10 ≤ (r : Nat) && (r : Nat) ≤ 12, hasDefaults := fun r => r == 11, isContext := fun r => r == 20 || r == 21 }
def portal : Ref := 3

/-- What the functions of `elements.js` return: the first two *null*, and the third one what it finds by hooks, and then its content. -/
def rendered (f : Ref) (props : Data) (place : Place) : Option (Data × Bool) := match f, props with
  | 12, .object ps =>
    let ids : Option Nat := (List.range 4).find? fun n => match get ps (named u%"ids") with
      | .val (.num x) => x == .ofRat (n : Nat)
      | _ => false
    let names := (List.range (ids.getD 0)).map fun i => Data.val (.str (.ofUnits (makeId place.idPrefix (getTreeId place.treeContext) i)))
    let values := [(named u%"read0", 20), (named u%"read1", 21)].filterMap fun (name, context) => if isUndefined (get ps name) then none else place.contexts.lookup context
    some (.list (names ++ values ++ [get ps (named u%"children")]), !names.isEmpty)
  | _, _ => some (.val .null, false)

/-- Where React begins. -/
def atRoot : Place := { contexts := [(20, .val .null), (21, .val (.num (.ofRat 7)))], idPrefix := "p" }

/-! ## As JSON -/

def valText : Val sorts → String
  | .undefined => "[\"u\"]"
  | .null => "[\"n\"]"
  | .bool b => listed ["\"b\"", toString b]
  | .str s => listed ["\"t\"", quoted s.units]
  | .num x => listed ["\"x\"", if x == .zero true then "\"-0\"" else quoted (numberText x)]
  | .big n => listed ["\"i\"", quoted (toString (n : Int))]
  | .sym r => listed ["\"s\"", toString (r : Nat)]
  | .obj r => if (r : Nat) < 20 then listed ["\"f\"", toString ((r : Nat) - 10)] else listed ["\"k\"", toString ((r : Nat) - 20)]
  | _ => "?"

partial def Made.json : Made → String
  | .val v => valText v
  | .object ps => listed ["\"o\"", listed (ps.map fun p => listed [quoted p.1.units, p.2.json])]
  | .list es => listed ["\"l\"", listed (es.map Made.json)]
  | .call name es => listed ["\"c\"", s!"\"{name}\"", listed (es.map Made.json)]
  | .each name children returns => listed ["\"e\"", s!"\"{name}\"", children.json, listed (returns.map Made.json)]
  | .child => "[\"g\"]"

partial def dataText : Data → String
  | .val v => valText v
  | .object ps => listed ["\"o\"", listed ((inOrder ps).map fun p => listed [quoted p.1.units, dataText p.2])]
  | .list ds => listed ["\"l\"", listed (ds.map dataText)]
  | .content _ => "?"

/-! ## What the description says -/

/-- The functions of React that get nothing but data. -/
def called : String → List Data → Option Data
  | "jsx", ds => jsx loaded ds
  | "createElement", ds => createElement loaded ds
  | "cloneElement", ds => cloneElement loaded ds
  | "isValidElement", d :: _ => (isValidElement loaded d).map fun b => .val (.bool b)
  | "count", d :: _ => (Children.count loaded portal d).map fun n => .val (.num (.ofRat n))
  | "toArray", d :: _ => Children.toArray loaded portal d
  | "only", d :: _ => Children.only loaded d
  | _, _ => none

/-- What comes back, when `got` is the child that the function of the page has got. Each call of such a function writes down what it gets, and that's what the page has. -/
partial def Made.data (got : Data) : Made → StateT (List String) Option Data
  | .val v => return .val v
  | .child => return got
  | .object ps => return .object (← ps.mapM fun p => return (p.1, ← p.2.data got))
  | .list es => return .list (← es.mapM (·.data got))
  | .call name es => do called name (← es.mapM (·.data got))
  | .each name children returns => do
    (if name = "map" then Children.mapChildren else Children.forEach) loaded portal (← children.data got) fun child index => do
      let log ← getThe (List String)
      set (log ++ [s!"{dataText child} {index}"])
      match returns[log.length % returns.length]? with
      | some e => e.data child
      | none => return .val .undefined

/-- Of each element that a call returns: whether it's a new object or the very one that was given, and whether its `props` is. For `jsx` that is `config`, and for `Children.map` and `toArray` the
`props` of the element that it comes from. Data don't say which object something is. -/
def Made.objects (e : Made) (answer : Data) : String :=
  let each : Option String := match e with
    | .call "jsx" args => match args.mapM (·.data (.val .undefined)) [] with
      | some (_ :: .object config :: _, _) => some (if keepsProps config then "new same" else "new new")
      | _ => none
    | .call "createElement" _ | .call "cloneElement" _ => some "new new"
    | .call "only" _ => some "same same"
    | .call .. | .each .. => some "new same"
    | _ => none
  let elements := (match answer with | .list ds => ds | d => [d]).filter fun d => isValidElement loaded d = some true
  ", ".intercalate (elements.filterMap fun _ => each)

/-! ## A call for each line -/

def t (s : String) : Made := .val (.str (.ofUnits (s : Units)))
def n (k : Int) : Made := .val (.num (.ofRat k))
def u : Made := .val .undefined
def null : Made := .val .null
def symbol (k : Nat) : Made := .val (.sym k)
def o (ps : List (String × Made)) : Made := .object (ps.map fun p => (.ofUnits (p.1 : Units), p.2))
def div (ps : List (String × Made)) (more : List Made := []) : Made := .call "jsx" (t "div" :: o ps :: more)
def create (ps : List (String × Made)) (more : List Made := []) : Made := .call "createElement" (t "div" :: o ps :: more)

/-- Calls of `jsx`. -/
def callsOfJsx : List Made := [
  div [], div [("id", t "a")], .call "jsx" [t "div", null], .call "jsx" [t "div"], .call "jsx" [t "div", t "text"], .call "jsx" [symbol 1, o [("children", t "a")]], .call "jsx" [u, o []],
  -- line 15 and 16: where the key comes from
  div [("id", t "a")] [t "k"], div [] [u], div [] [null], div [] [n 7], div [] [.val (.bool false)], div [] [.val (.big 12)], div [] [symbol 2], div [] [o []], div [] [t "", t "more"],
  div [("key", t "own")] [t "other"], div [("key", u)] [t "other"], div [("key", u)], div [("key", null)], div [("key", n 0)], div [("key", symbol 2)], div [("key", n 1)] [symbol 2],
  div [("key", symbol 2)] [n 1], div [("key", .list [])], div [("key", .val (.num (.zero true)))], div [("key", .val (.num .nan))],
  -- line 17 to 21: a copy without the key, in the order of a loop over the names
  div [("b", n 1), ("key", n 2), ("a", n 3)], div [("b", n 1), ("10", n 2), ("key", n 3), ("2", n 4), ("01", n 5), ("-1", n 6), ("4294967294", n 7), ("4294967295", n 8), ("0", n 9)],
  -- (this type has the same in it as `config`, and the other `config` is an element without a key)
  .call "jsx" [o [], o []], .call "jsx" [t "i", .call "only" [o [("$$typeof", symbol 0)]]],
  div [("b", n 1), ("10", n 2), ("2", n 4)], div [("key", n 1), ("__proto__", null), ("id", t "a")], div [("key", n 1), ("__proto__", o [("ref", n 1)])], div [("__proto__", null), ("id", t "a")],
  div [("key", n 1), ("__self", n 2), ("__source", n 3)], div [("key", n 1), ("children", .list [t "a", t "b"])],
  -- line 22 and 27: the reference
  div [("ref", n 0)], div [("ref", u)], div [("ref", null)], div [("ref", o [("current", null)])], div [("ref", .val (.obj 10)), ("key", n 1)], div [("key", n 1), ("ref", .val (.bool false))]]

/-- Calls of `createElement`. -/
def callsOfCreateElement : List Made := [
  .call "createElement" [], .call "createElement" [t "div"], .call "createElement" [t "div", null], .call "createElement" [t "div", u], .call "createElement" [t "div", .val (.bool false)],
  .call "createElement" [t "div", n 5], .call "createElement" [t "div", t "ab"], .call "createElement" [t "div", .list [n 1]], .call "createElement" [t "div", symbol 2],
  -- line 458 to 463: the key, and a copy without three names
  create [], create [("key", t "k"), ("id", t "a")], create [("key", u)], create [("key", symbol 2)], create [("key", o [])], create [("b", n 1), ("__self", n 2), ("1", n 3), ("__source", n 4), ("key", n 5), ("0", n 6)],
  create [("__proto__", null)], create [("hasOwnProperty", n 1), ("id", t "a")],
  -- line 464 to 470: the children
  create [] [u], create [] [null], create [("children", n 1), ("id", t "a")], create [("children", n 1), ("id", t "a")] [n 2], create [("children", n 1)] [u], create [("children", n 1), ("id", t "a")] [n 2, n 3],
  create [] [t "a", u, null, .val (.bool true), .list [t "b", t "c"]], create [] [.list []], create [] [.list [t "a"]],
  -- line 471 to 474: what a type has of its own
  .call "createElement" [.val (.obj 10), null], .call "createElement" [.val (.obj 11), null], .call "createElement" [o [("defaultProps", o [("id", n 1)])], null],
  .call "createElement" [o [("defaultProps", u)], null], .call "createElement" [o [], null], .call "createElement" [.list [], null], .call "createElement" [null, null],
  .call "createElement" [t "", null], .call "createElement" [symbol 1, null, t "a", t "b"],
  -- line 80: the reference
  create [("ref", n 0)], create [("ref", u)], create [("ref", o [("current", null)])], create [("ref", .val (.obj 10)), ("id", t "a")]]

/-- The third function, which uses so many ids, with this content. -/
def uses (ids : Int) (content : List Made := []) : Made := .call "createElement" (.val (.obj 12) :: o [("ids", n ids)] :: content)
/-- An element with an id, at these places of Arrays with so many elements, each in the one before. -/
def within : List (Nat × Nat) → Made
  | [] => uses 1
  | (total, index) :: places => .list (List.replicate index null ++ [within places] ++ List.replicate (total - index - 1) null)
/-- The same function, which reads both contexts. -/
def reads : Made := .call "jsx" [.val (.obj 12), o [("read0", n 1), ("read1", n 1)]]

/-- What React DOM reads in an element. -/
def callsOfBoth : List Made := [
  div [("children", div [("children", t "a")])], div [("children", .list [t "a", n 1, .val (.big 2), t "", .val (.bool true), t "b", null, u, .list [t "c"]])], div [("children", .val (.bool false))],
  .call "jsx" [t "br", o []], .call "jsx" [t "br", o [("children", null)]], .call "jsx" [t "br", o [("children", .val (.bool false))]], create [("id", t "a"), ("0", t "b"), ("title", n 1)] [t "x"],
  .call "jsx" [symbol 1, o [("id", t "a"), ("children", .list [div [], .call "createElement" [symbol 1, null, t "a"]])], t "k"], .call "jsx" [.val (.obj 10), o [("children", t "a")]],
  div [("ref", o []), ("onClick", .val (.obj 10)), ("id", symbol 2), ("title", .val (.bool true)), ("hidden", .val (.bool true)), ("lang", u)], div [("children", o [("a", n 1)])],
  .call "jsx" [symbol 2, o [("children", t "a")]], div [("children", symbol 2)], div [("id", o [])], .list [t "a", t "b"], t "a", null,
  -- components: where the ids begin, and which value a context has
  .list [t "a", .call "jsx" [.val (.obj 12), o [("children", t "b")]], t "c", .call "jsx" [.val (.obj 10), o []], t "d"], div [("children", .list [t "a", uses 0 [t "b", t "c"]])],
  uses 1, uses 3 [uses 2 [uses 0 [uses 1]]], .list [uses 1, .list [uses 1], t "a", div [("children", uses 1)]], .list [.list (List.replicate 39 null ++ [uses 1])],
  -- 30 bits, and one more, where the number in front of them ends with a zero
  within [(100, 0), (100, 0), (100, 0), (40, 31), (5, 0)], within [(100, 0), (100, 0), (100, 0), (40, 31), (12, 0)],
  (List.range 9).foldl (fun e _ => .list (List.replicate 30 null ++ [e])) (uses 2 [uses 1]), (List.range 40).foldl (fun e i => if i % 3 = 0 then uses 1 [e] else .list [e, null]) (uses 1),
  reads, .call "jsx" [.val (.obj 20), o [("value", t "x"), ("children", .list [reads, .call "jsx" [.val (.obj 20), o [("children", reads)]], reads])]],
  .call "jsx" [.val (.obj 21), o [("value", div [("id", t "a")]), ("children", uses 1 [reads])], t "k"], .call "createElement" [.val (.obj 20), o [("value", o [])], t "a"],
  .call "jsx" [.val (.obj 20), o []], .call "jsx" [.val (.obj 12), o [("ids", n 1), ("children", t "a"), ("ref", o [])]], div [("children", .val (.obj 12))]]

/-- An object with this Symbol as its `$$typeof`, as a page can make one: an element with the number 0, a portal with 3, and a lazy component with 4. -/
def marked (mark : Nat) (ps : List (String × Made)) : Made := o (("$$typeof", symbol mark) :: ps)
def portalWith (key : Made) : Made := marked 3 [("key", key), ("children", null), ("containerInfo", null), ("implementation", null)]
def clone (args : List Made) : Made := .call "cloneElement" args
/-- `<b key={key}/>` and `<i/>` -/
def b (key : String) : Made := .call "jsx" [t "b", o [], t key]
def i : Made := .call "jsx" [t "i", o []]

/-- Calls of `cloneElement`. -/
def callsOfCloneElement : List Made := [
  -- line 414 to 419: what it takes from the element
  clone [], clone [u], clone [null], clone [t "div"], clone [.list [n 1], o []], clone [div []], clone [div [("b", n 1), ("2", n 2), ("a", n 3), ("1", n 4)] [t "k"]],
  clone [div [("ref", n 1), ("__self", n 2)]], clone [div [("__proto__", null)]], clone [marked 0 [("type", t "div")]], clone [marked 0 [("type", t "div"), ("key", n 5), ("props", n 5)]],
  clone [o [("props", o [("id", n 1), ("key", n 2)]), ("ref", n 3)]], clone [marked 0 [("type", t "div"), ("props", t "ab")]], clone [marked 0 [("type", .val (.obj 11)), ("props", null)]],
  -- line 420 and 421: what `config` is, and its key
  clone [div [("id", t "a")] [t "k"], null], clone [div [("id", t "a")] [t "k"], u], clone [div [("id", t "a")] [t "k"], n 5], clone [div [], t "ab"], clone [div [], .list [n 1]],
  clone [div [] [t "k"], o [("key", u)]], clone [div [] [t "k"], o [("key", null)]], clone [div [] [t "k"], o [("key", n 7)]], clone [div [], o [("key", symbol 2)]], clone [div [], o [("key", o [])]],
  clone [div [], o [("key", u)]], clone [marked 0 [("key", n 5)], o [("key", u)]],
  -- line 422 to 427: a loop over the names
  clone [div [("b", n 1), ("a", n 2)], o [("c", n 3), ("a", n 4), ("1", n 5), ("0", n 6), ("b", u)]],
  clone [div [("__self", n 1), ("__source", n 2)], o [("__self", n 3), ("__source", n 4), ("id", n 5)]],
  clone [div [], o [("__proto__", null)]], clone [div [], o [("hasOwnProperty", n 1)]], clone [div [("ref", n 1)], o [("ref", u), ("id", u)]], clone [div [("ref", n 1)], o [("ref", null)]],
  clone [div [("ref", n 1)], o [("ref", n 2)]], clone [div [], o [("ref", u)]], clone [div [("id", n 1)], o [("ref", n 2)]],
  -- line 428 to 434: the children
  clone [div [("children", n 1), ("id", n 2)], null, u], clone [div [("children", n 1)], null, n 3], clone [div [("id", n 1)], o [("children", n 4)]], clone [div [], o [("children", n 4)], n 5, n 6],
  clone [div [], null, .list []], clone [div [], null, t "a", .list [t "b"], u], clone [clone [div [("id", n 1)] [t "a"], o [("id", n 2)], t "x"], o [("title", n 3)]]]

/-- A value of each kind, as a child or as what a function returns. -/
def kinds : List Made := [
  u, null, .val (.bool true), .val (.bool false), .val (.big 0), .val (.big 12), t "", t "a", n 0, n 7, .val (.num .nan), .val (.obj 10), symbol 0, symbol 2, .val (.obj 20), b "a", b "", b "x//y/z/",
  b "=:", i, marked 0 [("type", t "u"), ("key", t "a"), ("props", o [("ref", n 7)]), ("ref", n 9), ("more", n 1)], marked 0 [("type", t "u"), ("key", n 5), ("props", o [])],
  marked 0 [("key", symbol 2), ("props", o [])], marked 0 [("type", t "u"), ("key", t "a")], marked 0 [("props", null)], portalWith (t "a"), portalWith null, portalWith (n 5),
  marked 4 [("_init", .val (.obj 10)), ("_payload", null)], marked 2 [], o [], o [("a", n 1)], o [("key", n 5)], o [("$$typeof", t "a")], o [("then", .val (.obj 10))],
  o [("@@iterator", .val (.obj 10))], .list [], .list [.list []], .list [t "a"], .list [b "a"], .list [b "a/b//", i, b "a"],
  .list [u, .list [t "x", .val (.bool true), b "a"], .val (.obj 10), symbol 0, n 1, null, i], .list [t "a", o []], .list [portalWith (t "a"), i]]

def callsOfIsValidElement : List Made := kinds.map fun e => .call "isValidElement" [e]

def map (children : Made) (returns : List Made) : Made := .each "map" children returns

/-- Calls of the functions of `Children`. -/
def callsOfChildren : List Made :=
  -- line 147 to 177 and 208 to 254: what counts as a child, and what the function gets for it
  (kinds.flatMap fun e => [.call "toArray" [e], .call "toArray" [.list [t "x", e, i]], .call "count" [e], .call "only" [e],
    map e [i], map (.list [e, e]) [.child, .list [.child]], .each "forEach" e [.child]]) ++
  -- line 180 to 205: what goes into the Array for what the function returns
  (([.child, clone [.child, o [("id", n 1)]], clone [.child, o [("key", t "own")]], .list [.child], .list [.child, .list [b "c", .child]]] ++ kinds).flatMap fun e =>
    [t "", n 0, .list [null], b "a", i, .list [t "x", b "a"], .list [.list [b "a//b/", portalWith (t "a")]]].map (map · [e])) ++
  -- line 100 to 114 and 209: names
  ([.list (List.replicate 40 i), .list [b "=:=", b "0", i, b "$", b "."], .list [.list [b "a=b:c", i], .list [.list [i, b "a/b"]], .list []],
    .list [create [("key", null)], create [("key", null)]]].flatMap fun e => [.call "toArray" [e], map e [.list [i]], map e [b "x/"]]) ++ [
  -- line 257 to 262: the function gets one child after the other, with its number, and can change something
  map (.list [b "a", t "b", null, .list [n 1, b "a"]]) [i, .child, null, .list [.child, t "y"]], map (.list [i]) [], map (.list [i, t "a"]) [.call "only" [.child]],
  map (.list [i, t "a"]) [.call "count" [.child], .call "isValidElement" [.child], .call "toArray" [.child]],
  map (.list [b "a", b "b"]) [map (.list [.child, i]) [b "x", .child, t "y"], .each "forEach" .child [null], .child],
  .list [map (.list [i, i]) [.child, null, b "c"], .each "forEach" (.list [i, t "a"]) [n 1], map (.list [i, i]) [b "d", .child, null]],
  -- line 191 to 203: two children with the same key
  map (.list [b "a", b "a/.0"]) [.list [i], .child], map (.list [t "x", t "y"]) [b ".1", .list [i]], map (.list [b "x/", b "x//.$a"]) [.list [b "a/.$b"], .list [b "b"]],
  map (.list [b "b", b "a/.$b"]) [b "x//.$a", b "x/"], .call "toArray" [.list [.list [portalWith (t "x")], .list [portalWith (t "x")]]]]

/-! ## Random calls -/

def someVal : Gen (Val sorts) := do
  match ← below 12 with
  | 0 | 1 => return .undefined
  | 2 => return .null
  | 3 => return .bool (← flag)
  | 4 | 5 => return .num (← someNumber)
  | 6 => return .big (Int.ofNat (← below 1000000) - 500000)
  | 7 => return .sym (← below 5)
  | 8 => return .obj (← oneOf [10, 11, 12, 20, 21])
  | _ => return .str (.ofUnits (← someText))

def namesOfProps : List Units := ["key", "key", "key", "ref", "ref", "children", "children", "__self", "__source", "__proto__", "0", "1", "10", "2", "01", "id", "title", "className", "onClick",
  "hidden", "type", "props", "$$typeof", "defaultProps", "toString", "constructor", "hasOwnProperty", "a b", "", ([0xD800] : Units)]

/-- The properties that the third function and a context look at. -/
def someUsed (type : Made) : Gen (List (Text × Made)) := do
  match type with
  | .val (.obj 12) => return [("ids", n (← below 4)), ("read0", n 1), ("read1", n 1)].take (← below 4) |>.map fun p => (.ofUnits (p.1 : Units), p.2)
  | .val (.obj 20) | .val (.obj 21) => do
    let v ← below 9
    return if v == 0 then [] else [(named u%"value", if v < 4 then t "value" else n v)]
  | _ => return []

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
    | 1 => pure (.val (.sym 1))
    | 2 => pure (.val (.obj 12))
    | 3 => pure (.val (.obj (← oneOf [10, 12, 20, 21])))
    | _ => pure (.val (.str (.ofUnits (← oneOf tags))))
  let config ← if (← below 8) == 0 then someMade depth else someObject depth
  let config ← match config with
    | .object ps => do
      let used ← someUsed type
      pure (.object (used ++ ps.filter fun p => !used.any (·.1 = p.1)))
    | config => pure config
  let args := type :: config :: (← listOf 0 (if ← flag then 1 else 3) (someMade depth))
  return .call (← oneOf ["jsx", "createElement"]) (if (← below 40) == 0 then args.take 1 else args)
end

/-- Keys of children, among them such that look like the names that other children get. -/
def someKey : Gen Made :=
  t <$> oneOf ["a", "a", "b", "b", "c", "0", "1", "", "/", "a/", "a//", ".0", ".1", ".$a", ".$a/", "a/.0", "a/.$b", "a//.$b", "=", ":", "=0", "=2", "a:0"]

/-- An element or a portal as a page can make one, where some of it can be missing. -/
def someMarked (key : Made) : Gen Made := do
  let ps := [("$$typeof", symbol (if ← flag then 0 else 3)), ("type", t "u"), ("key", key), ("ref", null), ("props", o [("ref", n 1), ("id", n 2)]), ("more", n 3)]
  return o (ps.eraseIdx (← below 40))

/-- Something that can be a child or an Array of them, and now and then something else. -/
partial def someChild (depth : Nat) : Gen Made := do
  match ← below (if depth == 0 then 20 else 32) with
  | 0 => someObject 1
  | 1 | 2 => return .val (← someVal)
  | 3 | 4 => return i
  | 5 | 6 => return t (← oneOf ["", "a", "b"])
  | 7 | 8 => someMarked (← someKey)
  | 9 => someMarked (← oneOf [null, u, n 5])
  | n + 10 => if 10 ≤ n then return .list (← listOf 0 4 (someChild (depth - 1))) else return .call "jsx" [t "b", o [("id", .val (.num (.ofRat n)))], ← someKey]

/-- A call of `cloneElement`. -/
def someClone (depth : Nat) : Gen Made := do
  let element ← match ← below 12 with
    | 0 => someMade depth
    | 1 | 2 => someMarked (← someKey)
    | _ => someCall depth
  let config ← if (← below 5) == 0 then someMade depth else someObject depth
  return clone ((element :: config :: (← listOf 0 (if ← flag then 1 else 3) (someMade depth))).take (if (← below 20) == 0 then 1 else 9))

mutual
/-- What a function of the page returns for a child. -/
partial def someReturn (depth : Nat) : Gen Made := do
  match ← below 12 with
  | 0 | 1 | 2 => return .child
  | 3 => return clone [.child, ← someObject 0]
  | 4 => if depth == 0 then return .child else someUse (depth - 1) (← oneOf [.child, .list [.child, i]])
  | 5 => return .list (← listOf 0 3 (if depth == 0 then pure .child else someReturn (depth - 1)))
  | _ => someChild 1
/-- A call of one of the functions of `Children`. -/
partial def someUse (depth : Nat) (children : Made) : Gen Made := do
  match ← below 10 with
  | 0 => return .call (← oneOf ["count", "only", "isValidElement"]) [children]
  | 1 | 2 => return .call "toArray" [children]
  | n => return .each (if n == 3 then "forEach" else "map") children (← listOf 1 4 (someReturn depth))
end

partial def Made.size : Made → Nat
  | .val _ | .child => 1
  | .object ps => 1 + (ps.map fun p => p.2.size).sum
  | .list es | .call _ es => 1 + (es.map Made.size).sum
  | .each _ children returns => 1 + children.size + (returns.map Made.size).sum

/-! ## The comparison -/

/-- What the description says of one of them: what comes back, which objects in it are new, what React DOM writes for it, and what the functions of the page have got. -/
def Made.says (e : Made) : Option (String × String × Option String × String) := (e.data (.val .undefined) []).map fun (d, log) =>
  (dataText d, e.objects d, match ((nodeOf loaded d).bind (expand (shown loaded rendered) 1000 atRoot)).bind treeOf with
    | some tree => if tree.isDescribed then some (quoted (html tree)) else none
    | none => none, " ".intercalate log)

/-- Of so many calls by hand nothing is said, although React answers them. Another number means that the description says less than it did, or more. -/
def unsaidByHand : Nat := 58

/-- Runs the calls by hand and `count` random ones, and says how many of them React answers as the description says. -/
def check (folder script : String) (count seed : Nat) : IO UInt32 := do
  let byHand := callsOfJsx ++ callsOfCreateElement ++ callsOfBoth ++ callsOfCloneElement ++ callsOfIsValidElement ++ callsOfChildren
  let random (i : Nat) : Gen Made := match i % 3 with
    | 0 => someCall (i / 3 % 4)
    | 1 => someClone (i / 3 % 3)
    | _ => do someUse 1 (← someChild 2)
  let all := byHand ++ (((List.range count).mapM random).run (UInt64.ofNat (2 * seed + 1)) |>.1)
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
  let mut (said, written, threw, silent, silentByHand) := (0, 0, 0, 0, 0)
  let mut wrong := []
  for ((e, got), i) in (all.zip lines.tail).zipIdx do
    match e.says, got.splitOn "\t" with
    | some (value, objects, page, log), [value', objects', page', log'] =>
      said := said + 1
      if page.isSome then written := written + 1
      if value != value' || objects != objects' || (page.any (· != page')) || log != log' then wrong := (e, got, s!"{value}\t{objects}\t{page.getD "-"}\t{log}") :: wrong
    | some (value, _), _ => wrong := (e, got, value) :: wrong
    | none, [_] => threw := threw + 1
    | none, _ =>
      silent := silent + 1
      if i < byHand.length then silentByHand := silentByHand + 1
  for (e, got, want) in (wrong.mergeSort fun a b => a.1.size ≤ b.1.size).take 5 do
    IO.println s!"{e.json}\n  React: {got}\n  here:  {want}"
  IO.println s!"{said - wrong.length} of {said} calls give the same, and React DOM writes the same for {written} of them. It throws an error for {threw}, and nothing is said of {silent}"
  if silentByHand != unsaidByHand then IO.println s!"Of the calls by hand nothing is said of {silentByHand}, and it was {unsaidByHand}"
  return if wrong.isEmpty && silentByHand == unsaidByHand && lines.length == all.length + 2 then 0 else 1
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

end ReactDom.Elements.Try
