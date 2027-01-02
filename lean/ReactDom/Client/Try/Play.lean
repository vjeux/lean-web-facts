import ReactDom.Client.Events
import ReactDom.Client.Try.Language
import ReactDom.Dom
import ReactDom.Elements
import Std.Data.HashMap
import Std.Data.TreeMap

/-!
# What `ReactDom/Client` says of an app

An app of the small language as a page, whose functions call the hooks of `ReactDom/Client`. `App.says` is the log that `tests/react-dom/apps.js` writes for the same app, and nothing when a rule is
missing.

Each hook and each event is called here already. So whoever writes a rule for one of them has nothing to do in this file.
-/

namespace ReactDom.Client.Try

open EcmaEngine ReactDom.Try

/-- The variables that a function sees -/
abbrev Env := List (String × Val)

structure Closure where
  name : String
  parameters : List String
  body : List St
  env : Env
  /-- where in the app it is -/
  place : Nat

/-- What an app has in addition to what React keeps. -/
structure World where
  /-- all that has happened, the last one in front -/
  log : List String := []
  /-- the nodes of the page by their numbers, as long as the DOM has thrown no error -/
  nodes : Option (Std.TreeMap Nat Page.Cell) := (Page.container [.element "i" [] [.text "what was there before"]] 0).map fun container => .ofList [(0, container)]
  /-- the functions of the page, by the numbers of their objects, and its classes that catch errors, with their names -/
  closures : Std.HashMap Nat Closure := {}
  boundaries : Std.HashMap Nat String := {}
  /-- the things of the app, and their names -/
  things : Env := []
  names : Std.HashMap Nat String := {}
  globals : Env := []
  /-- what the log calls an object that React has made, and the objects in the order in which the log has come to them -/
  kinds : Std.HashMap Nat String := {}
  numbers : Std.HashMap Nat Nat := {}
  /-- the number of each object in the part of the log that is only compared (`ids` in `apps.js`), how many of them the app has made, and how many that React has made the log has come to -/
  ids : Std.HashMap Nat String := {}
  made : Nat := 0
  found : Nat := 0
  /-- that part of the next entry, the last one in front -/
  traced : List String := []
  calls : Nat := 0

abbrev Run := React World

def change (f : World → World) : Run Unit := modify fun s => { s with page := f s.page }

/-! ## The log -/

/-- An entry, and behind it what is only compared -/
def entry (text : String) (traced : List String) : String := if traced.isEmpty then text else text ++ "\x01" ++ " ".intercalate traced.reverse

/-- An entry as a person reads it -/
def readable (entry : String) : String := (entry.takeWhile (· != '\x01')).toString

/-- `setTextContent`, line 1420: a text goes into the one that is there already, when an element has nothing else in it. -/
def goesIntoText (d : Page.Dom) (n : Nat) (s : Units) : Bool := !s.isEmpty && match d n with
  | some ⟨_, .element _ _ [.text _] []⟩ => true
  | some ⟨_, .element _ _ [] [c]⟩ => match d c with | some ⟨_, .text _⟩ => true | _ => false
  | _ => false

def World.dom (w : World) : Option Page.Dom := w.nodes.map fun nodes => (nodes[·]?)

/-- The nodes that an operation can change: those that it names, the one that a child was in before, and those in the place of which a text comes -/
def touched (d : Page.Dom) : Page.Op → List Nat
  | .append p n | .insertBefore p n _ | .remove p n => p :: n :: ((d n).bind (·.parent)).toList
  | .content n _ => n :: match d n with | some ⟨_, .element _ _ _ children⟩ => children | _ => []
  | .createElement n _ | .createText n _ | .change n _ | .data n _ => [n]

/-- `op.on`, which puts a function around the old page, and then the new nodes in the place of the old ones. So a look at a node doesn't go through all operations that there were. -/
def doOp (op : Page.Op) (nodes : Std.TreeMap Nat Page.Cell) : Option (Std.TreeMap Nat Page.Cell) :=
  (op.on (nodes[·]?)).map fun d => (touched (nodes[·]?) op).foldl (fun nodes n => nodes.alter n fun _ => d n) nodes

/-- What was asked of the DOM since the last entry comes into the log, and is done. -/
def takeOps : Run Unit := do
  let ops := (← get).ops
  if ops.isEmpty then return
  modify ({ · with ops := [] })
  for op in ops do change fun w =>
    let way := match op, w.dom with | .content n s, some d => [if goesIntoText d n s then "nodeValue" else "textContent"] | _, _ => []
    { w with log := entry (opText op) way :: w.log, nodes := w.nodes.bind (doOp op) }

def trace (s : String) : Run Unit := change fun w => { w with traced := s :: w.traced }
def note (text : String) : Run Unit := do takeOps; change fun w => { w with log := entry text w.traced :: w.log, traced := [] }

/-- The number of an object where it's only compared. What the app has made has one already (`mine`), and what React has made gets one when the log comes to it. -/
def idOf (n : Nat) : Run String := do
  if let some id := (← get).page.ids[n]? then return id
  let id := s!"r{(← get).page.found + 1}"
  change fun w => { w with ids := w.ids.insert n id, found := w.found + 1 }
  return id

/-- The names of what React exports as a Symbol -/
def symbols : List (String × String) := [("react.fragment", "Fragment"), ("react.suspense", "Suspense"), ("react.activity", "Activity"), ("react.strict_mode", "StrictMode"), ("react.profiler", "Profiler"),
  ("react.view_transition", "ViewTransition"), ("react.memo_cache_sentinel", "sentinel")]

/-- What a value is that is no object, by a letter. Some things read the same: a function of the app can have the name `NaN`. -/
def kindOf : Val → String
  | .undefined => "u"
  | .null => "n"
  | .bool _ => "b"
  | .text _ => "s"
  | .number _ => "x"
  | .symbol _ => "y"
  | .node _ => "d"
  | .obj .. => "o"

mutual
/-- A value as the log writes it. An object is a number, and the first time it's said what is in it. Where it's only compared, each value has an entry in its place: the number of the object, or a letter. -/
partial def said (v : Val) : Run String := do
  trace (← match v with | .obj n _ => idOf n | _ => pure (kindOf v))
  match v with
  | .undefined => return "undefined"
  | .null => return "null"
  | .bool b => return toString b
  | .text s => return quoted s
  | .number x => return if x == .zero true then "-0" else Facts.Source.toText (numberText x)
  | .symbol name => return (symbols.lookup name).getD s!"Symbol({name})"
  | .node n => return s!"node {n}"
  | .obj n .event => do
    for name in ["type", "target", "currentTarget"] do trace (← atom (← field n name))
    return "event"
  | .obj n what => do
    let w := (← get).page
    if let some name := w.names[n]? then return name
    if let some k := w.numbers[n]? then return s!"#{k}"
    let k := w.numbers.size + 1
    change fun w => { w with numbers := w.numbers.insert n k }
    return s!"#{k}={← saidWhat n what}"
partial def saidWhat (n : Nat) (what : What) : Run String := do
  let w := (← get).page
  if let some c := w.closures[n]? then return s!"{c.name}()"
  if let some kind := w.kinds[n]? then return kind
  match what with
  | .list items => return listed (← items.mapM said)
  | .object ps => return "{" ++ ",".intercalate (← ps.mapM fun (name, v) => return s!"{plain name}:{← said v}") ++ "}"
  | .element type key props => return s!"<{← (match type with | .text tag => pure (plain tag) | _ => said type)} {(key.map quoted).getD "null"} {← said props}>"
  | .portal children into key => return s!"portal {(key.map quoted).getD "null"} {← said children} {← said (.node into)}"
  | .promise => return "promise"
  | .error code => return s!"error {code}"
  | .function => return "Function"
  | _ => return "Object"
/-- A value in what is only compared: an object by its number, and all else as it is -/
partial def atom (v : Val) : Run String := do
  if let .obj n _ := v then return ← idOf n
  let { traced, .. } := (← get).page
  let text ← said v
  change ({ · with traced })
  return text
end

/-- What is in an object that the app has just made. Of a function that's its place in the app. -/
def contentOf (n : Nat) (what : What) : Run String := do match what with
  | .function => return s!"@{((← get).page.closures[n]?.map (·.place)).getD 0}"
  | .list items => return listed (← items.mapM atom)
  | .object ps => return "{" ++ ",".intercalate (← ps.mapM fun (name, v) => return s!"{quoted name}:{← atom v}") ++ "}"
  | .element type key props => return s!"<{← atom type} {(key.map quoted).getD "null"} {← atom props}>"
  | .portal children into key => return s!"portal {← atom children} node {into} {(key.map quoted).getD "null"}"
  | .memo type compare => return s!"memo {← atom type} {← atom compare}"
  | .forwardRef render => return s!"forwardRef {← atom render}"
  | .lazy load => return s!"lazy {← atom load}"
  | .context => return "context"
  | .boundary .. => return "boundary"
  | .promise => return "promise"
  | _ => return "Object"

/-- What the app has made itself has a number in the order in which it's made. The next entry of the log says it, and what is in it, also when nobody speaks of it. -/
def mine (v : Val) : Run Val := do
  if let .obj n what := v then if !(← get).page.ids.contains n then
    let content ← contentOf n what
    change fun w => { w with ids := w.ids.insert n s!"a{w.made + 1}", made := w.made + 1 }
    trace s!"{← idOf n}={content}"
  return v

/-- The arguments of a call, without those at the end that are *undefined* -/
def saidAll (args : List Val) : Run String := do
  let args := (args.reverse.dropWhile fun v => v matches .undefined).reverse
  return ", ".intercalate (← args.mapM said)

/-- What is thrown, as the log writes it -/
def saidThrown : Thrown → Run String
  | .error v => said v

/-! ## Expressions -/

/-- `"" + v`, for what isn't an object -/
def textOf : Val → Option Units
  | .undefined => some "undefined"
  | .null => some "null"
  | .bool b => some (toString b : String)
  | .text s => some s
  | .number x => some (numberText x)
  | _ => none

/-- `v[name]`, and *undefined* where JavaScript would throw an error. Nothing is said of what an object has only from JavaScript, such as `toString` or `map`, nor of a property of an object of React that
isn't described. -/
def property (v : Val) (name : String) : Run Val := do
  match v with
  | .undefined | .null => return .undefined
  | .obj _ (.object ps) => match ps.lookup (name : Units) with
    | some v => return v
    | none => if isOneOf name Page.inherited then stops else return .undefined
  | .obj _ (.list items) => if name == "length" then return .number (.ofRat items.length) else return items[← (Elements.indexOf (.ofUnits name) : Option Nat)]?.getD .undefined
  | .obj _ (.element type key props) => match name, props.get "ref" with
    | "type", _ => return type
    | "key", _ => return (key.map Val.text).getD .null
    | "ref", .undefined => return .null
    | "ref", ref => return ref
    | "props", _ => return props
    | _, _ => stops
  | .obj n _ => (((← get).objects.lookup n).getD []).lookup (name : Units)
  | _ => stops

partial def value (env : Env) : Ex → Run Val
  | .undefined => return .undefined
  | .null => return .null
  | .bool b => return .bool b
  | .num x => return .number x
  | .text s => return .text s
  | .var x => return (env.lookup x).getD .undefined
  | .the x => return ((← get).page.things.lookup x).getD (((symbols.find? (·.2 == x)).map fun (symbol, _) => .symbol symbol).getD .undefined)
  | .global x => return ((← get).page.globals.lookup x).getD .undefined
  | .func (.mk name parameters body place) => do
    let n := (← get).nextObject
    change fun w => { w with closures := w.closures.insert n { name, parameters, body, env, place } }
    mine (← newObject .function)
  | .list es => do mine (← newObject (.list (← es.mapM (value env))))
  | .object ps => object ps
  | .element type key ps => do
    let type ← value env type
    jsx type (← object ps) key
  | .jsx type key props => do
    let type ← value env type
    jsx type (← value env props) key
  | .portal children into key => do
    let children ← value env children
    let .node into ← value env into | stops
    -- (here *null* is no key, line 55 in `react-dom.production.js`)
    let key ← match key with | none => pure .null | some e => value env e
    let key ← if key.isNothing then pure none else do pure (some (← textOf key))
    mine (← newObject (.portal children into key))
  | .get e name => do property (← value env e) name
  | .plus a b => do
    match ← value env a, ← value env b with
    | .number x, .number y => return .number ((model .v8).numAdd x y)
    | a, b => match textOf a, textOf b with
      | some s, some t => return if s.length + t.length < 100 then .text (s ++ t) else .undefined
      | _, _ => return .undefined
  | .less a b => do
    match ← value env a, ← value env b with
    | .number x, .number y => return .bool ((model .v8).numLt x y)
    | _, _ => return .bool false
  | .same a b => do return .bool (objectIs (← value env a) (← value env b))
  | .either c a b => do if (← value env c) matches .bool true then value env a else value env b
  | .each items x body => do
    match ← value env items with
    | .obj _ (.list items) => do mine (← newObject (.list (← items.mapM fun v => value ((x, v) :: env) body)))
    | .obj _ .other => stops -- it can be an Array of React
    | _ => return .undefined
where
  /-- A name that is there twice has its last value, at its first place. Of an index, which would come before all other names, and of `__proto__`, which is no property, nothing is said. -/
  object (ps : List (String × Ex)) : Run Val := do
    let mut own : List (Units × Val) := []
    for (name, e) in ps do
      if name.isNat || name == "__proto__" then stops
      let (name, v) : Units × Val := (name, ← value env e)
      own := if own.any (·.1 == name) then own.map fun p => if p.1 == name then (name, v) else p else own ++ [(name, v)]
    mine (← newObject (.object own))
  /-- A key is a text, and *undefined* is none. -/
  keyOf (key : Option Ex) : Run (Option Units) := do
    let some e := key | return none
    match ← value env e with
    | .undefined => return none
    | v => return some (← textOf v)
  /-- `jsx`, line 13 in `react-jsx-runtime.production.js`. A `key` among the properties is the key, and the element gets others without it. Otherwise it gets this very object. -/
  jsx (type props : Val) (key : Option Ex) : Run Val := do
    let .obj _ (.object ps) := props | stops
    let key ← match props.get "key" with | .undefined => keyOf key | own => do let _ ← keyOf key; pure (some (← textOf own))
    let keeps := Elements.keepsProps (ps.map fun (name, _) => (.ofUnits name, .val .undefined))
    let props ← if keeps then pure props else do mine (← newObject (.object (ps.filter (·.1 != ("key" : Units)))))
    mine (← newObject (.element type key props))

/-! ## Statements -/

/-- What a function of React returns. For one that returns an Array these are its parts. -/
def callApi (P : Page World) (api : Api) (args : List Val) : Run (List Val) := do
  let a (i : Nat) : Val := args[i]?.getD .undefined
  let one (x : Run Val) : Run (List Val) := return [← x]
  let two (x : Run (Val × Val)) : Run (List Val) := do let (v, w) ← x; return [v, w]
  let nothing (x : Run Unit) : Run (List Val) := do x; return [.undefined]
  match api with
  | .useState => two (Client.useState P (a 0))
  | .useReducer => two (useReducer P (a 0) (a 1) (a 2))
  | .useMemo => one (useMemo P (a 0) (a 1))
  | .useCallback => one (useCallback (a 0) (a 1))
  | .useMemoCache => match a 0 with | .number x => do one (useMemoCache (← (Facts.Source.toText (numberText x)).toNat?)) | _ => stops
  | .useEffect => nothing (useEffect (a 0) (a 1))
  | .useLayoutEffect => nothing (useLayoutEffect (a 0) (a 1))
  | .useInsertionEffect => nothing (useInsertionEffect (a 0) (a 1))
  | .useEffectEvent => one (useEffectEvent (a 0))
  | .useSyncExternalStore => one (useSyncExternalStore P (a 0) (a 1) (a 2))
  | .useImperativeHandle => nothing (useImperativeHandle (a 0) (a 1) (a 2))
  | .useContext => let read := one (readContext (a 0)); dispatch read read read
  | .use => match a 0 with | .obj _ .context => one (readContext (a 0)) | _ => one (useThenable (a 0))
  | .useRef => one (useRef (a 0))
  | .useId => one useId
  | .useDebugValue => return [.undefined]
  | .useTransition => two (useTransition P)
  | .useDeferredValue => one (useDeferredValue (a 0) (a 1))
  | .useOptimistic => two (useOptimistic P (a 0) (a 1))
  | .useActionState => do let (v, act, isPending) ← useActionState P (a 0) (a 1); return [v, act, isPending]
  | .useFormStatus => one useFormStatus
  | .flushSync => one (flushSync P (P.callVal (a 0) []))
  | .startTransition => nothing (startTransition P (a 0))
  | .render => nothing (render (a 0))
  | .unmount => nothing (unmount P)

/-- How the log calls what these functions return -/
def kindsOf : Api → List String
  | .useState | .useReducer | .useOptimistic => ["", "set"]
  | .useTransition => ["", "start"]
  | .useActionState => ["", "act"]
  | .useRef => ["ref"]
  | .useMemoCache => ["cache"]
  | .useEffectEvent => ["event"]
  | _ => []

def callMethod (P : Page World) (o : Val) (method : String) (args : List Val) : Run Unit := do
  match o, method, args with
  | .obj n .event, "stopPropagation", _ => stopPropagation n
  | .obj n .event, "preventDefault", _ => preventDefault n
  | .node n, "click", _ => click P n false
  | .node n, "addEventListener", .text type :: listener :: _ => addEventListener n type listener
  | .node n, "removeEventListener", .text type :: listener :: _ => removeEventListener n type listener
  | _, _, _ => stops

def settled (promise : Val) (isGood : Bool) (v : Val) : Run Unit := do
  trace s!"{← atom promise} {isGood} {← atom v}"
  settle promise isGood v

/-- Runs some statements. Something comes back when one of them was a `return`. -/
partial def run (P : Page World) (env : Env) : List St → Run (Option Val)
  | [] => return none
  | s :: rest => do
    let of (e : Ex) := value env e
    match s with
    | .const x e => run P ((x, ← of e) :: env) rest
    | .react xs api es => do
      let args ← es.mapM of
      trace (listed (← args.mapM atom))
      let gave ← callApi P api args
      for (v, kind) in gave.zip (kindsOf api) do
        if let .obj n _ := v then if kind != "" && !(← get).page.kinds.contains n then change fun w => { w with kinds := w.kinds.insert n kind }
      note s!"{api.name}: {", ".intercalate (← gave.mapM said)}"
      run P ((xs.zip (gave ++ List.replicate xs.length .undefined)).reverse ++ env) rest
    | .call x f es => do
      let f ← of f
      let args ← es.mapM of
      -- (a function of the page says itself what it got)
      if let .obj n .function := f then if !(← get).page.closures.contains n then
        trace s!"/{args.length}"
        note s!"{← said f}({← saidAll args})"
      let gave ← if f.isFunction then P.callVal f args else pure .undefined
      run P ((x, gave) :: env) rest
    | .method x o m es => do
      let o ← of o
      let args ← es.mapM of
      match o with
      | .node _ | .obj _ .event => do
        trace s!"/{args.length}"
        note s!"{← said o}.{m}({← saidAll args})"
        callMethod P o m args
      | .undefined | .null => pure ()
      | _ => stops
      run P ((x, .undefined) :: env) rest
    | .put x e => do
      let v ← of e
      change fun w => { w with globals := (x, v) :: w.globals.filter (·.1 != x) }
      run P env rest
    | .set o x e => do
      let o ← of o
      let v ← of e
      match o with
      | .obj n .other => do
        if x == "length" || isOneOf x Page.inherited then stops
        trace s!"{← atom o}.{quoted x}={← atom v}"
        setField n x v
      | .obj .. | .node _ => stops
      | _ => pure ()
      run P env rest
    | .when c yes no => do
      match ← run P env (if (← of c) matches .bool true then yes else no) with
      | some v => return some v
      | none => run P env rest
    | .give e => return some (← of e)
    | .throw e => do throw (.error (← of e))
    | .log e => do note s!"log {← said (← of e)}"; run P env rest
    | .promise x => do run P ((x, ← mine (← newPromise)) :: env) rest
    | .settle p isGood e => do
      settled (← of p) isGood (← of e)
      run P env rest
    | .spend ms => do modify fun s => { s with now := s.now + ms }; run P env rest

/-! ## The page -/

/-- An app that calls more functions is left out, here and in `apps.js`. Of 20000 random apps one does. -/
def mostCalls : Nat := 5000

/-- A call of the function with the number `f`, with what it got and gave -/
def callClosure (P : Page World) (f : Nat) (c : Closure) (args : List Val) : Run Val := do
  if mostCalls ≤ (← get).page.calls then stops
  change fun w => { w with calls := w.calls + 1 }
  trace s!"{← idOf f}/{args.length}"
  note s!"{c.name}({← saidAll args})"
  let env := (c.parameters.zip (args ++ List.replicate c.parameters.length .undefined)).reverse ++ c.env
  tryCatch (do
    let gave := (← run P env c.body).getD .undefined
    note s!"{c.name}: {← said gave}"
    return gave) fun thrown => do
    note s!"{c.name} throws {← saidThrown thrown}"
    throw thrown

/-- A class that catches errors, `boundary` in `apps.js`. It's called with the name of its method in front (`What.boundary`). -/
def callBoundary (P : Page World) (name : String) : List Val → Run Val
  | [.text method, error] => do
    if method == ("getDerivedStateFromError" : Units) then note s!"{name} gets {← said error}"; newObject (.list [error])
    else if method == ("componentDidCatch" : Units) then note s!"{name} caught {← said error}"; return .undefined
    else stops
  | [.text _, props, caught, again] => do
    note s!"{name} renders"
    if let .obj n _ := again then change fun w => { w with kinds := w.kinds.insert n "again" }
    match caught with
    | .obj _ (.list [error]) => let fallback := props.get "fallback"; if fallback.isFunction then P.callVal fallback [error, again] else return fallback
    | _ => return props.get children
  | _ => stops

/-- The functions of an app, and what it does when it's told about an error. -/
def page : Page World := pageOf
  (fun P f args => do
    let w := (← get).page
    match w.closures[f]?, w.boundaries[f]? with
    | some c, _ => callClosure P f c args
    | none, some name => callBoundary P name args
    | none, none => stops)
  (fun report v => do note s!"{match report with | .reported => "reported" | .uncaught => "uncaught" | .caught => "handled" | .recoverable => "recoverable"} {← said v}")
  100

/-- A thing of the app, when the page is loaded -/
def newThing (name : String) : Thing → Run Val
  | .func parameters body => value [] (.func (.mk name parameters body))
  | .context e => do createContext (← value [] e)
  | .memo type compare => do
    let type ← value [] type
    newObject (.memo type (match ← value [] (compare.getD .null) with | .undefined => .null | compare => compare))
  | .forwardRef e => do newObject (.forwardRef (← value [] e))
  | .lazy e => do newObject (.lazy (← value [] e))
  | .boundary => do
    let n := (← get).nextObject
    change fun w => { w with boundaries := w.boundaries.insert n name }
    newObject .boundary
  | .promise => newPromise
  | .node _ => stops -- a node outside of the container, for `createPortal` (#43)
  | .value e => value [] e

/-! ## What happens -/

/-- The elements in a node, in the order of the document. What React hasn't made has no number. -/
partial def elementsIn (d : Page.Dom) (n : Nat) : List (Option Nat) := match d n with
  | some ⟨_, .element _ _ own children⟩ => own.flatMap ofOwn ++ children.flatMap fun c => match d c with
    | some ⟨_, .element ..⟩ => some c :: elementsIn d c
    | _ => []
  | _ => []
where
  ofOwn : Page.Node → List (Option Nat)
    | .element _ _ children => none :: children.flatMap ofOwn
    | .text _ => []

/-- The element with this number, counted round and round -/
def elementAt (k : Nat) : Run (Option (Option Nat)) := do
  let all := elementsIn (← (← get).page.dom) 0
  return if all.isEmpty then none else all[k % all.length]?

/-- Says what happens to an element, and does it. React hears nothing of an event at a node that it hasn't made. -/
def at_ (what : String) (k : Nat) (x : Nat → Run Unit) : Run Unit := do
  let node ← elementAt k
  note s!"> {what} at {match node with | none => "nothing" | some none => "?" | some (some n) => toString n}"
  if let some (some n) := node then x n

def happen : Event → Run Unit
  | .render isSync e => do
    note "> render"
    let e ← value [] e
    trace (← atom e)
    if isSync then flushSync page (render e) else render e
  | .hydrate .. => stops -- the server has a page of its own, with the nodes of `Server.lean` (#47)
  | .unmount => do note "> unmount"; unmount page
  | .click k byScript => at_ "click" k fun n => click page n !byScript
  | .fire k type isBubbling related => do
    let related ← match related with | some r => elementAt r | none => pure none
    at_ type k fun n => fire page n type isBubbling related.join
  | .input k text => at_ "input" k fun n => typeText page n text
  | .settle p isGood e => do
    note "> settle"
    settled (← value [] p) isGood (← value [] e)
  | .outside body => do note "> outside"; let _ ← run page [] body
  | .task => do note "> task"; performWorkUntilDeadline page
  | .time ms => do note s!"> time {ms}"; modify (fun s => { s with now := s.now + ms }); runTimers page

/-- An event, the microtasks behind it, and what the container has then -/
def happens (e : Event) : Run Unit := do
  tryCatch (happen e) fun thrown => do note s!"throws {← saidThrown thrown}"
  runMicrotasks page
  takeOps
  let w := (← get).page
  let .element _ _ nodes := (← w.dom).look ((← w.nodes).size + 1) 0 | stops
  note s!"=> {nodesText nodes}"

/-- The log of an app, as `apps.js` writes it, when `ReactDom/Client` says something of all that happens to it -/
def App.says (a : App) : Option (List String) := do
  let a := a.placed
  let all : Run Unit := do
    for (name, t) in a.things do
      let v ← mine (← newThing name t)
      change fun w => { w with things := (name, v) :: w.things, names := match v with | .obj n _ => w.names.insert n name | _ => w.names }
    for e in a.events do happens e
  let (.ok _, s) ← all.run.run (createRoot {}) | none
  return s.page.log.reverse

end ReactDom.Client.Try
