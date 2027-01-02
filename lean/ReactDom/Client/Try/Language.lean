import ReactDom.Try

/-!
# A small language for apps

An app has things with names, such as components and contexts, and events that happen to it. Its functions are in a small part of JavaScript: each variable is made once, a function keeps the variables
that it sees, and only statements call functions. `tests/react-dom/apps.js` runs an app in React itself.

The language has all that React's hooks, elements and events need, also where `ReactDom/Client` has no rule yet. So whoever writes a rule doesn't have to change it.
-/

namespace ReactDom.Client.Try

open EcmaEngine ReactDom.Try

/-- The functions of React that an app calls, by their names. `useMemoCache` is what the output of React Compiler calls, and `render` and `unmount` are those of the root. -/
inductive Api where
  | useState | useReducer
  | useMemo | useCallback | useMemoCache
  | useEffect | useLayoutEffect | useInsertionEffect | useEffectEvent | useSyncExternalStore | useImperativeHandle
  | useContext | use | useRef | useId | useDebugValue
  | useTransition | useDeferredValue | useOptimistic | useActionState | useFormStatus
  | flushSync | startTransition | render | unmount
deriving Repr, DecidableEq, Inhabited

def Api.name (a : Api) : String := ((toString (repr a)).splitOn ".").getLast!

mutual
/-- An expression. It calls no function, and where JavaScript would throw an error it's *undefined*. Where else it means something else than in JavaScript, that's written beside it. -/
inductive Ex where
  | undefined
  | null
  | bool (b : Bool)
  | num (x : Binary64)
  | text (s : String)
  | var (name : String)
  /-- a thing of the app, or `Fragment`, `Suspense`, `Activity`, `StrictMode`, `Profiler` or `ViewTransition` of React, or the `sentinel` of React Compiler -/
  | the (name : String)
  /-- a variable outside of all functions, which each of them can change (`St.put`) -/
  | global (name : String)
  /-- a new function -/
  | func (f : Func)
  | list (items : List Ex)
  | object (properties : List (String × Ex))
  /-- `<type key={key} …properties />`, where the properties are a new object -/
  | element (type : Ex) (key : Option Ex) (properties : List (String × Ex))
  /-- `jsx(type, properties, key)`, where they are an object that is there already -/
  | jsx (type : Ex) (key : Option Ex) (properties : Ex)
  | portal (children into : Ex) (key : Option Ex)
  | get (of : Ex) (name : String)
  /-- adds two Numbers, and joins all else as texts. Of an object or a Symbol, and for more than 99 code units, it's *undefined*. So nothing gets longer and longer. -/
  | plus (a b : Ex)
  /-- `a < b` for two Numbers, and *false* for all else -/
  | less (a b : Ex)
  /-- `Object.is(a, b)` -/
  | same (a b : Ex)
  /-- `condition ? yes : no`, where only *true* counts as true -/
  | either (condition yes no : Ex)
  /-- `items.map((name) => body)` -/
  | each (items : Ex) (name : String) (body : Ex)
inductive St where
  | const (name : String) (e : Ex)
  /-- a call of a function of React. Where it returns an Array, such as `useState`, each name gets one part of it. -/
  | react (names : List String) (api : Api) (args : List Ex)
  /-- Nothing happens when `f` isn't a function. -/
  | call (name : String) (f : Ex) (args : List Ex)
  /-- `of.method(args)`, such as `event.stopPropagation()` or `node.click()`. Nothing happens when there is no such method. -/
  | method (name : String) (of : Ex) (method : String) (args : List Ex)
  | put (global : String) (e : Ex)
  /-- `of.name = e`. Nothing happens when `of` is no object. -/
  | set (of : Ex) (name : String) (e : Ex)
  /-- `if (condition) { yes } else { no }`, where only *true* counts as true -/
  | when (condition : Ex) (yes no : List St)
  | give (e : Ex)
  | throw (e : Ex)
  /-- `console.log(e)` -/
  | log (e : Ex)
  /-- a new promise, which stays as it is until somebody settles it -/
  | promise (name : String)
  | settle (promise : Ex) (isGood : Bool) (value : Ex)
  /-- This takes so many milliseconds. The clock stands still otherwise. -/
  | spend (ms : Nat)
inductive Func where
  /-- `place` says where in the app it is (`App.placed`). -/
  | mk (name : String) (parameters : List String) (body : List St) (place : Nat := 0)
end

instance : Inhabited Ex := ⟨.undefined⟩
instance : Inhabited St := ⟨.give .undefined⟩

/-- Something that is made once, when the page is loaded. It can speak of the things before it, and inside its functions of all. -/
inductive Thing where
  | func (parameters : List String) (body : List St)
  | context (value : Ex)
  | memo (type : Ex) (compare : Option Ex)
  | forwardRef (render : Ex)
  | lazy (load : Ex)
  /-- A class that catches errors. It has the properties `children` and `fallback`: what it shows after an error, or a function that returns it and gets the error and a function that begins again. -/
  | boundary
  | promise
  /-- an element of the page that isn't in the container -/
  | node (tag : String)
  | value (e : Ex)
deriving Inhabited

/-- What a server has sent: what `renderToString` makes of an element, or a text that somebody has written. -/
inductive Sent where
  | of (e : Ex)
  | html (s : String)

/-- What happens to an app. Behind each event the microtasks run. Elements are those in the container in the order of the document, counted round and round. -/
inductive Event where
  | render (isSync : Bool) (e : Ex)
  /-- the first event, in the place of `createRoot` -/
  | hydrate (e : Ex) (sent : Sent)
  | unmount
  /-- by a person, and then the microtasks also run behind each listener, or by a script, which calls `node.click()` -/
  | click (element : Nat) (byScript : Bool := false)
  /-- another event of the DOM. `related` is the element that the pointer or the focus comes from or goes to. -/
  | fire (element : Nat) (type : String) (isBubbling : Bool := true) (related : Option Nat := none)
  /-- Somebody types this text into a field, or chooses it. -/
  | input (element : Nat) (text : String)
  | settle (promise : Ex) (isGood : Bool) (value : Ex)
  /-- A script runs this, such as a call of a setter that a component has put into a variable outside. -/
  | outside (body : List St)
  /-- The next task of the page: the Scheduler works until something is to be painted. -/
  | task
  /-- So much time goes by, and what waits for it with `setTimeout` runs. -/
  | time (ms : Nat)
deriving Inhabited

structure App where
  things : List (String × Thing)
  events : List Event
deriving Inhabited

/-! ## Where in an app a function is

Two functions can have the same name, and one can be made where the other one should be. So each has a number, and the log says it. -/

mutual
/-- The same with a number for each function in it. Here each kind of expression has to be named, so that no function is without one. -/
partial def Ex.placed : Ex → StateM Nat Ex
  | .func f => return .func (← f.placed)
  | .list es => return .list (← es.mapM Ex.placed)
  | .object ps => return .object (← ps.mapM placedIn)
  | .element type key ps => return .element (← type.placed) (← key.mapM Ex.placed) (← ps.mapM placedIn)
  | .jsx type key p => return .jsx (← type.placed) (← key.mapM Ex.placed) (← p.placed)
  | .portal c into key => return .portal (← c.placed) (← into.placed) (← key.mapM Ex.placed)
  | .get e x => return .get (← e.placed) x
  | .plus a b => return .plus (← a.placed) (← b.placed)
  | .less a b => return .less (← a.placed) (← b.placed)
  | .same a b => return .same (← a.placed) (← b.placed)
  | .either c a b => return .either (← c.placed) (← a.placed) (← b.placed)
  | .each es x e => return .each (← es.placed) x (← e.placed)
  | e@.undefined | e@.null | e@(.bool _) | e@(.num _) | e@(.text _) | e@(.var _) | e@(.the _) | e@(.global _) => return e
partial def placedIn : String × Ex → StateM Nat (String × Ex)
  | (name, e) => return (name, ← e.placed)
partial def St.placed : St → StateM Nat St
  | .const x e => return .const x (← e.placed)
  | .react xs api es => return .react xs api (← es.mapM Ex.placed)
  | .call x f es => return .call x (← f.placed) (← es.mapM Ex.placed)
  | .method x o m es => return .method x (← o.placed) m (← es.mapM Ex.placed)
  | .put x e => return .put x (← e.placed)
  | .set o x e => return .set (← o.placed) x (← e.placed)
  | .when c yes no => return .when (← c.placed) (← yes.mapM St.placed) (← no.mapM St.placed)
  | .give e => return .give (← e.placed)
  | .throw e => return .throw (← e.placed)
  | .log e => return .log (← e.placed)
  | .settle p isGood e => return .settle (← p.placed) isGood (← e.placed)
  | s@(.promise _) | s@(.spend _) => return s
partial def Func.placed : Func → StateM Nat Func
  | .mk name ps body _ => do
    let place ← modifyGet fun n => (n + 1, n + 1)
    return .mk name ps (← body.mapM St.placed) place
end

def Thing.placed : Thing → StateM Nat Thing
  | .func ps body => return .func ps (← body.mapM St.placed)
  | .context e => return .context (← e.placed)
  | .memo type compare => return .memo (← type.placed) (← compare.mapM Ex.placed)
  | .forwardRef e => return .forwardRef (← e.placed)
  | .lazy e => return .lazy (← e.placed)
  | .value e => return .value (← e.placed)
  | t@.boundary | t@.promise | t@(.node _) => return t

def Event.placed : Event → StateM Nat Event
  | .render isSync e => return .render isSync (← e.placed)
  | .hydrate e (.of sent) => return .hydrate (← e.placed) (.of (← sent.placed))
  | .hydrate e sent@(.html _) => return .hydrate (← e.placed) sent
  | .settle p isGood e => return .settle (← p.placed) isGood (← e.placed)
  | .outside body => return .outside (← body.mapM St.placed)
  | e@.unmount | e@(.click ..) | e@(.fire ..) | e@(.input ..) | e@.task | e@(.time _) => return e

/-- The functions that are things of the app have the place 0, and a name of their own. -/
def App.placed (a : App) : App :=
  (do return { things := ← a.things.mapM fun (name, t) => return (name, ← t.placed), events := ← a.events.mapM Event.placed } : StateM Nat App).run' 0

/-! ## As JSON, for `apps.js` -/

def tagged (tag : String) (parts : List String) : String := listed (quoted tag :: parts)
def names (ns : List String) : String := listed (ns.map fun (n : String) => quoted n)

mutual
partial def Ex.json : Ex → String
  | .undefined => tagged "undefined" []
  | .null => tagged "is" ["null"]
  | .bool b => tagged "is" [toString b]
  | .text s => tagged "is" [quoted s]
  | .num x => tagged "num" [if x == .zero true then "\"-0\"" else quoted (numberText x)]
  | .var x => tagged "var" [quoted x]
  | .the x => tagged "the" [quoted x]
  | .global x => tagged "global" [quoted x]
  | .func f => f.json
  | .list es => tagged "list" [listed (es.map Ex.json)]
  | .object ps => tagged "object" [propertiesJson ps]
  | .element type key ps => tagged "element" [type.json, keyJson key, propertiesJson ps]
  | .jsx type key p => tagged "jsx" [type.json, keyJson key, p.json]
  | .portal c into key => tagged "portal" [c.json, into.json, keyJson key]
  | .get e x => tagged "get" [e.json, quoted x]
  | .plus a b => tagged "plus" [a.json, b.json]
  | .less a b => tagged "less" [a.json, b.json]
  | .same a b => tagged "same" [a.json, b.json]
  | .either c a b => tagged "either" [c.json, a.json, b.json]
  | .each es x e => tagged "each" [es.json, quoted x, e.json]
partial def keyJson (key : Option Ex) : String := (key.map Ex.json).getD "null"
partial def propertiesJson (ps : List (String × Ex)) : String := listed (ps.map fun p => listed [quoted p.1, p.2.json])
partial def St.json : St → String
  | .const x e => tagged "const" [quoted x, e.json]
  | .react xs api es => tagged "react" [names xs, quoted api.name, listed (es.map Ex.json)]
  | .call x f es => tagged "call" [quoted x, f.json, listed (es.map Ex.json)]
  | .method x o m es => tagged "method" [quoted x, o.json, quoted m, listed (es.map Ex.json)]
  | .put x e => tagged "put" [quoted x, e.json]
  | .set o x e => tagged "set" [o.json, quoted x, e.json]
  | .when c yes no => tagged "when" [c.json, bodyJson yes, bodyJson no]
  | .give e => tagged "give" [e.json]
  | .throw e => tagged "throw" [e.json]
  | .log e => tagged "log" [e.json]
  | .promise x => tagged "promise" [quoted x]
  | .settle p good e => tagged "settle" [p.json, toString good, e.json]
  | .spend ms => tagged "spend" [toString ms]
partial def bodyJson (body : List St) : String := listed (body.map St.json)
partial def Func.json : Func → String
  | .mk name ps body place => tagged "func" [quoted name, names ps, bodyJson body, toString place]
end

def Thing.json (name : String) : Thing → String
  | .func ps body => (Func.mk name ps body).json
  | .context e => tagged "context" [e.json]
  | .memo type compare => tagged "memo" [type.json, keyJson compare]
  | .forwardRef e => tagged "forwardRef" [e.json]
  | .lazy e => tagged "lazy" [e.json]
  | .boundary => tagged "boundary" []
  | .promise => tagged "promise" []
  | .node tag => tagged "node" [quoted tag]
  | .value e => tagged "value" [e.json]

def Event.json : Event → String
  | .render isSync e => tagged "render" [toString isSync, e.json]
  | .hydrate e sent => tagged "hydrate" [e.json, match sent with | .of e => e.json | .html s => tagged "html" [quoted s]]
  | .unmount => tagged "unmount" []
  | .click k byScript => tagged "click" [toString k, toString byScript]
  | .fire k type isBubbling related => tagged "fire" [toString k, quoted type, toString isBubbling, (related.map toString).getD "null"]
  | .input k s => tagged "input" [toString k, quoted s]
  | .settle p good e => tagged "settle" [p.json, toString good, e.json]
  | .outside body => tagged "outside" [bodyJson body]
  | .task => tagged "task" []
  | .time ms => tagged "time" [toString ms]

def App.json (a : App) : String := let a := a.placed; listed [listed (a.things.map fun (name, t) => listed [quoted name, t.json name]), listed (a.events.map Event.json)]

/-! ## As JavaScript, for people -/

def commas (ss : List String) : String := ", ".intercalate ss

/-- `indent` is what a line within a function begins with. -/
def block (indent : String) (lines : List String) : String :=
  if lines.isEmpty then "{}" else "{\n" ++ String.join (lines.map (indent ++ "  " ++ · ++ "\n")) ++ indent ++ "}"

mutual
partial def Ex.js (i : String) : Ex → String
  | .undefined => "undefined"
  | .null => "null"
  | .bool b => toString b
  | .text s => quoted s
  | .num x => if x == .zero true then "-0" else Facts.Source.toText (numberText x)
  | .var x | .the x | .global x => x
  | .func (.mk name ps body _) => s!"function {name}({commas ps}) {bodyJs i body}"
  | .list es => s!"[{commas (es.map (Ex.js i))}]"
  | .object ps => "{ " ++ commas (ps.map fun p => s!"{p.1}: {p.2.js i}") ++ " }"
  | .element type key ps =>
    let tag := match type with | .text s => s | e => e.js i
    let written := fun ((name, e) : String × Ex) => match e with | .text s => s!" {name}={quoted s}" | e => s!" {name}=\{{e.js i}}"
    let start := tag ++ String.join (((key.map fun k => ("key", k)).toList ++ ps.filter (·.1 != "children")).map written)
    match ps.lookup "children" with
    | none => s!"<{start} />"
    | some (.list es) => s!"<{start}>{String.join (es.map (childJs i))}</{tag}>"
    | some e => s!"<{start}>{childJs i e}</{tag}>"
  | .jsx type key p => s!"jsx({commas ([type, p] ++ key.toList |>.map (Ex.js i))})"
  | .portal c into key => s!"createPortal({commas ([c, into] ++ key.toList |>.map (Ex.js i))})"
  | .get e x => if x.toNat?.isSome then s!"{e.js i}[{x}]" else s!"{e.js i}.{x}"
  | .plus a b => s!"({a.js i} + {b.js i})"
  | .less a b => s!"{a.js i} < {b.js i}"
  | .same a b => s!"Object.is({a.js i}, {b.js i})"
  | .either c a b => s!"({c.js i} ? {a.js i} : {b.js i})"
  | .each es x e => s!"{es.js i}.map(({x}) => {e.js i})"
partial def childJs (i : String) : Ex → String
  | .text s => if s.all (fun c => c.isAlphanum || c == ' ') && s.trimAscii == s then s else s!"\{{quoted s}}"
  | e@(.element ..) => e.js i
  | e => s!"\{{e.js i}}"
partial def St.js (i : String) : St → String
  | .const x e => s!"const {x} = {e.js i};"
  | .react xs api es =>
    let call := s!"{api.name}({commas (es.map (Ex.js i))});"
    match xs with
    | [] => call
    | [x] => s!"const {x} = {call}"
    | xs => s!"const [{commas xs}] = {call}"
  | .call x f es => result x s!"{f.js i}({commas (es.map (Ex.js i))});"
  | .method x o m es => result x s!"{o.js i}.{m}({commas (es.map (Ex.js i))});"
  | .put x e => s!"{x} = {e.js i};"
  | .set o x e => s!"{(Ex.get o x).js i} = {e.js i};"
  | .when c yes no => s!"if ({c.js i}) {bodyJs i yes}" ++ if no.isEmpty then "" else s!" else {bodyJs i no}"
  | .give e => s!"return {e.js i};"
  | .throw e => s!"throw {e.js i};"
  | .log e => s!"console.log({e.js i});"
  | .promise x => s!"const {x} = new Promise(…);"
  | .settle p good e => s!"{if good then "resolve" else "reject"}({p.js i}, {e.js i});"
  | .spend ms => s!"spend({ms});"
partial def result (x call : String) : String := if x == "_" then call else s!"const {x} = {call}"
partial def bodyJs (i : String) (body : List St) : String := match body with
  | [] => "{}"
  | [s@(.when ..)] => block i [s.js (i ++ "  ")]
  | [s] => "{ " ++ s.js i ++ " }"
  | _ => block i (body.map (St.js (i ++ "  ")))
end

def Thing.js (name : String) : Thing → String
  | .func ps body => s!"function {name}({commas ps}) {block "" (body.map (St.js "  "))}"
  | t => s!"const {name} = " ++ match t with
    | .context e => s!"createContext({e.js ""});"
    | .memo type compare => s!"memo({commas (type :: compare.toList |>.map (Ex.js ""))});"
    | .forwardRef e => s!"forwardRef({e.js ""});"
    | .lazy e => s!"lazy({e.js ""});"
    | .boundary => "class extends Component { … };"
    | .promise => "new Promise(…);"
    | .node tag => s!"document.createElement({quoted tag});"
    | .value e => e.js "" ++ ";"
    | .func .. => ""

def Event.js : Event → String
  | .render isSync e => let call := s!"root.render({e.js ""})"; if isSync then s!"flushSync(() => {call});" else call ++ ";"
  | .hydrate e sent => s!"hydrateRoot(container, {e.js ""}); // the server sent {match sent with | .of e => e.js "" | .html s => s}"
  | .unmount => "root.unmount();"
  | .click k byScript => if byScript then s!"element({k}).click();" else s!"// a click at element {k}"
  | .fire k type _ related => s!"// {type} at element {k}{(related.map fun r => s!", and {r} is the related one").getD ""}"
  | .input k s => s!"// {quoted s} is typed into element {k}"
  | .settle p good e => (St.settle p good e).js ""
  | .outside body => " ".intercalate (body.map (St.js ""))
  | .task => "// the next task"
  | .time ms => s!"// {ms} ms go by"

def App.js (a : App) : String := "\n".intercalate (a.things.map (fun (name, t) => t.js name) ++ a.events.map Event.js)

/-! ## To write apps by hand -/

instance : Coe String Ex := ⟨.text⟩
instance (n : Nat) : OfNat Ex n := ⟨.num (.ofRat n)⟩

/-- `<A>` is a thing with the name `A`, and `<p>` a tag. -/
def typeOf (name : String) : Ex := if name.front.isUpper then .the name else .text name

def v (name : String) : Ex := .var name
/-- `<name …properties>…children</name>` -/
def el (name : String) (properties : List (String × Ex) := []) (children : List Ex := []) : Ex :=
  .element (typeOf name) none (properties ++ match children with | [] => [] | [e] => [("children", e)] | es => [("children", .list es)])
/-- an element with a key -/
def Ex.keyed (e key : Ex) : Ex := match e with
  | .element type _ ps => .element type (some key) ps
  | e => e
def fn (name : String) (body : List St) (parameters : List String := []) : Ex := .func (.mk name parameters body)
def prop (name : String) : Ex := .get (v "props") name
/-- `function name(props) { … }` -/
def component (name : String) (body : List St) : String × Thing := (name, .func ["props"] body)
def useState (state set : String) (initial : Ex) : St := .react [state, set] .useState [initial]
def call (f : Ex) (args : List Ex := []) : St := .call "_" f args
/-- `onClick={() => { … }}` -/
def onClick (body : List St) : String × Ex := ("onClick", fn "click" body)
/-- `x => x + n`, with something that the log can show -/
def adds (n : Ex) : Ex := fn "add" [.give (.plus (v "x") n)] ["x"]

end ReactDom.Client.Try
