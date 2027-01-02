import ReactDom.Client.Try.ByHand

/-!
# Apps by hand: states, clicks, lists, what is skipped, and when something is rendered

Most of them have a component `A` with a state `n`, and each component says in the log when it runs.
-/

namespace ReactDom.Client.Try.Core

open ReactDom.Client.Try

/-- `function name(props) { const [n, set] = useState(initial); console.log("name " + n); …body; return tree; }` -/
def has (name : String) (tree : Ex) (body : List St := []) (initial : Ex := 0) : String × Thing :=
  component name ([useState "n" "set" initial, .log (.plus s!"{name} " (v "n"))] ++ body ++ [.give tree])
/-- A component that only says that it runs. -/
def says (name : String) (tree : Ex := .text "x") : String × Thing := component name [.log name, .give tree]
/-- An app with a component `A`, which is rendered at once, and what happens then -/
def rendered (things : List (String × Thing)) (events : List Event := [.click 0]) : App := { things, events := .render true (el "A") :: events }
/-- A component `A` that shows its state, with a click that does `body`. -/
def one (body : List St) (events : List Event) (initial : Ex := 0) : App := rendered [has "A" (el "p" [onClick body] [v "n"]) [.put "out" (v "set")] initial] events
/-- `set(n + 1)` -/
def more : St := call (v "set") [.plus (v "n") 1]
def set (e : Ex) : St := call (v "set") [e]
/-- A call of the setter that `A` has put into a variable outside -/
def out (args : List Ex) : Event := .outside [call (.global "out") args]
/-- `x => { console.log(name); return x + 1; }` -/
def loud (name : String) : Ex := fn name [.log name, .give (.plus (v "x") 1)] ["x"]
/-- A component in which a click at the element 0 changes its state from 0 to 1 and back, and what it shows depends on that. -/
def switch (yes no : Ex) (things : List (String × Thing)) (events : List Event := [.click 0]) : App :=
  rendered (things ++ [has "A" (el "div" [onClick [set (.either (.less (v "n") 1) 1 0)]] [.either (.less (v "n") 1) yes no])]) events

/-! ## States -/

def states : List ByHand := [
  { line := 5059, title := "the function for the first state is called in the first render only"
    app := one [set (loud "add")] [.click 0] (fn "init" [.log "init", .give 5]), logs := ["init", "A 5", "add", "A 6"], page := some "<p>[\"6\"]" },
  { line := 5862, title := "the setter is the same function in each render"
    app := rendered [has "A" (el "p" [onClick [more]] [v "n"]) [.log (.same (v "set") (.global "last")), .put "last" (v "set")]], logs := ["A 0", "false", "A 1", "true"] },
  { line := 4846, title := "a function gets the state that the update before it has made, and all else is the next state"
    app := one [set (adds 1), set (adds 1), set 5, set (adds 1)] [.click 0], logs := ["A 0", "A 6"] },
  { line := 13456, title := "a handler keeps the state that it was made with, and all that it asks for is one render after it"
    app := one [more, .log (v "n"), more, .log "through"] [.click 0, .click 0], logs := ["A 0", "0", "through", "A 1", "1", "through", "A 2"] },
  { line := 5690, title := "a state that is the same by Object.is changes nothing, and then nothing is rendered"
    app := one [set 0] [.click 0], logs := ["A 0"], page := some "<p>[\"0\"]" },
  { line := 5690, title := "for a state NaN is the same as itself", app := one [set (.num .nan)] [.click 0] (.num .nan), logs := ["A NaN"] },
  { line := 5690, title := "for a state -0 is another one than 0", app := one [set (.num (.zero true))] [.click 0], logs := ["A 0", "A 0"] },
  { line := 5687, title := "when nothing waits, the first function runs already in the setter, and the others in the render"
    app := one [set (loud "first"), .log "between", set (loud "second"), .log "through"] [.click 0], logs := ["A 0", "first", "between", "through", "second", "A 2"] },
  { line := 5682, title := "after a change the same state once more gives one more render, without what is in the component, and only then none"
    app := rendered [says "B", has "A" (el "div" [onClick [set 1]] [el "B"])] [.click 0, .click 0, .click 0], logs := ["A 0", "B", "A 1", "B", "A 1"] },
  { line := 5682, title := "after two changes, too: then it's the other one of the two fibers that hasn't learned that the update is done"
    app := one [set (.either (.less (v "n") 2) (.plus (v "n") 1) (v "n"))] [.click 0, .click 0, .click 0, .click 0, .click 0], logs := ["A 0", "A 1", "A 2", "A 2"] },
  { line := 5692, title := "an update that changed nothing stays in its queue, and the next render of its component comes twice, since it isn't in the same lane"
    app := one [set (v "n")] [.click 0, .render false (el "A"), .task], logs := ["A 0", "A 0", "A 0"] },
  { line := 4884, title := "what comes behind an update that was left out runs again together with it"
    app := one [set (v "n")] [.click 0, .outside [call (.global "out") [loud "first"], call (.global "out") [loud "second"]], .task], logs := ["A 0", "first", "second", "A 2", "second", "A 2"] },
  { line := 5682, title := "the setter of a component that has gone calls its function, but only once, and nothing is rendered"
    app := switch (el "B") .null [component "B" [useState "m" "setM" 0, .log "B", .put "out" (v "setM"), .give (v "m")]] [.click 0, out [loud "late"], out [loud "later"], .task]
    logs := ["A 0", "B", "A 1", "late"] },
  { line := 10173, title := "a component that has gone has only one fiber any more, and what the other one hadn't learned doesn't count"
    app := switch (el "B") .null [has "B" (v "n") [.put "out" (v "set")]] [out [1], .task, out [2], .task, .click 0, out [loud "late"], .task], logs := ["A 0", "B 0", "B 1", "B 2", "A 1", "late"] },
  { line := 2598, title := "a component can set the state of the one around it, and then both run"
    app := rendered [component "B" [.log "B", .give (el "b" [onClick [call (prop "set") [7]]] [prop "a"])], has "A" (el "p" [] [el "B" [("a", v "n"), ("set", v "set")]])] [.click 1]
    logs := ["A 0", "B", "A 7", "B"], page := some "<p>[<b>[\"7\"]]" },
  { line := 5827, title := "useReducer: the third argument makes the first state of the second"
    app := rendered [component "A" [.react ["n", "act"] .useReducer [.undefined, 2, loud "init"], .log (v "n"), .give (v "n")]] [], logs := ["init", "3"] },
  { line := 5652, title := "a reducer doesn't run in the setter, but in the render"
    app := rendered [component "A" [.react ["n", "act"] .useReducer [fn "reduce" [.log (.plus "reduce " (v "action")), .give (.plus (v "x") (v "action"))] ["x", "action"], 0], .log (v "n"),
      .give (el "p" [onClick [call (v "act") [2], .log "through"]] [v "n"])]], logs := ["0", "through", "reduce 2", "2"] },
  { line := 4850, title := "the reducer is the one of the render that it runs in"
    app := rendered [component "A" [useState "step" "setStep" 1, .react ["n", "act"] .useReducer [fn "reduce" [.give (.plus (v "x") (v "step"))] ["x"], 0], .log (v "n"),
      .give (el "p" [onClick [call (v "setStep") [10], call (v "act")]])]] [.click 0, .click 0]
    logs := ["0", "10", "20"] },
  { line := 6808, title := "a reducer that comes to the same state: the component has run, but what is in it doesn't"
    app := rendered [says "B", component "A" [.react ["n", "act"] .useReducer [fn "keep" [.give (v "x")] ["x"], 0], .log "A", .give (el "p" [onClick [call (v "act")]] [el "B"])]] [.click 0, .click 0]
    logs := ["A", "B", "A", "A"] },
  { line := 4749, title := "each hook keeps its own state, by its place among the hooks"
    app := rendered [component "A" [useState "n" "set" 1, useState "m" "setM" 2, .log (v "n"), .log (v "m"), .give (el "p" [onClick [call (v "setM") [9]]])]]
    logs := ["1", "2", "1", "9"] },
  { line := 4659, title := "a render that calls no hook is no mistake, and the states are forgotten"
    app := { things := [component "A" [.when (.less (prop "a") 1) [useState "n" "set" 0, .log (v "n"), .give (el "p" [onClick [more]] [v "n"])] [.give "none"]]]
             events := [.render true (el "A" [("a", 0)]), .click 0, .render true (el "A" [("a", 1)]), .render true (el "A" [("a", 0)])] }, logs := ["0", "1", "0"] },
  -- (an error makes React render once more at once, and call the component without arguments to learn its name, #46)
  { line := 4665, title := "a render with fewer hooks than before is an error, and then the root is empty"
    app := hooks [useState "n" "set" 0, useState "m" "setM" 0] [useState "n" "set" 0], logs := List.replicate 7 "A", page := some "", isDescribed := false },
  { line := 4766, title := "a render with more hooks than before is an error, too"
    app := hooks [useState "n" "set" 0] [useState "n" "set" 0, useState "m" "setM" 0], logs := List.replicate 7 "A", page := some "", isDescribed := false },
  { line := 5057, title := "a class is a function, too: useState calls it for the first state, and that's an error of JavaScript"
    app := rendered [("Catch", .boundary), component "A" [.log "A", useState "n" "set" (.the "Catch"), .give "x"]] [], logs := List.replicate 6 "A", page := some "", isDescribed := false }]
where
  hooks (first second : List St) : App :=
    { things := [component "A" [.log "A", .when (.less (prop "a") 1) (first ++ [.give "x"]) (second ++ [.give "y"])]], events := [.render true (el "A" [("a", 0)]), .render true (el "A" [("a", 1)])] }

/-! ## What is skipped -/

def skipped : List ByHand := [
  { line := 7770, title := "an element that is the very one of before isn't rendered again"
    app := rendered [says "B", ("same", .value (el "B")), has "A" (el "p" [onClick [more]] [.the "same"])], logs := ["A 0", "B", "A 1"] },
  { line := 7770, title := "properties with the same in them are other ones all the same"
    app := rendered [says "B", has "A" (el "p" [onClick [more]] [el "B" [("a", 1)]])], logs := ["A 0", "B", "A 1", "B"] },
  { line := 7625, title := "only the component with an update runs, and what is in it, but not those around it and beside it"
    app := rendered [says "D", has "B" (el "b" [onClick [more]] [el "D"]), says "C", says "A" (el "p" [] [el "B", el "C"])] [.click 1], logs := ["A", "B 0", "D", "C", "B 1", "D"] },
  { line := 7770, title := "what a component gets as children stays the same when only its own state changes"
    app := rendered [says "C", has "B" (el "p" [onClick [more]] [prop "children"]), says "A" (el "B" [] [el "C"])], logs := ["A", "B 0", "C", "B 1"] },
  { line := 7891, title := "root.render with the very element of before does nothing"
    app := { things := [says "A", ("same", .value (el "A"))], events := [.render true (.the "same"), .render true (.the "same"), .render true (el "A")] }, logs := ["A", "A"] },
  { line := 7640, title := "a component far below is found through elements and fragments that are skipped"
    app := rendered [has "B" (el "b" [onClick [more]] [v "n"]), says "A" (el "p" [] [el "i" [] ["x"], el "Fragment" [] [.list [el "div" [] [el "B"]], "y"]])] [.click 3, .click 3]
    logs := ["A", "B 0", "B 1", "B 2"], page := some "<p>[<i>[\"x\"],<div>[<b>[\"2\"]],\"y\"]" }]

/-! ## The properties of an element -/

/-- A paragraph with a property, or without it after a click -/
def withProperty (name : String) (e : Ex) : App :=
  rendered [has "A" (el "div" [onClick [more]] [.either (.less (v "n") 1) (el "p" [(name, e)]) (.either (.less (v "n") 2) (el "p" [(name, e)]) (el "p"))])] [.click 0, .click 0]

def properties : List ByHand := [
  { line := 7770, title := "jsx makes new properties when it gets some with the name `key`, also when that is undefined (line 19 of react-jsx-runtime)"
    app := rendered [says "B", ("config", .value (.object [("key", .undefined), ("a", 1)])), has "A" (el "p" [onClick [more]] [.jsx (.the "B") none (.the "config")])], logs := ["A 0", "B", "A 1", "B"] },
  { line := 7770, title := "without it the element has the very object that jsx got"
    app := rendered [says "B", ("config", .value (.object [("a", 1)])), has "A" (el "p" [onClick [more]] [.jsx (.the "B") none (.the "config")])], logs := ["A 0", "B", "A 1"] },
  { line := 15028, title := "a property that is there twice has its last value, at its first place"
    app := rendered [says "B" (prop "x"), says "A" (el "p" [("title", "a"), ("id", "b"), ("title", "c")] [el "B" [("x", 1), ("x", 2)]])] [], logs := ["A", "B"], page := some "<p title=\"c\" id=\"b\">[\"2\"]" },
  { line := 7770, title := "a property can have any name, and the one who looks on doesn't ask it for anything"
    app := rendered [component "B" [.log "B", .give (.get (prop "a") "constructor")], says "A" (el "B" [("constructor", .null), ("then", fn "then" []), ("a", .object [("constructor", "x"), ("then", fn "then" [])])])] []
    logs := ["A", "B"], page := some "\"x\"" },
  { line := 8031, title := "a page can have many elements in each other"
    app := rendered [says "A" ((List.range 150).foldl (fun e _ => el "div" [] [e]) "x")] [], logs := ["A"] },
  { line := 4247, title := "a function and a Symbol show nothing as a child"
    app := rendered [has "A" (el "p" [onClick [more]] [.list [fn "f" [], "x", .the "Fragment"], v "set", .the "Suspense"])], logs := ["A 0", "A 1"], page := some "<p>[\"x\"]" },
  { line := 15372, title := "a Symbol is the same as itself, and then nothing is asked of the element", app := withProperty "title" (.the "Fragment"), logs := ["A 0", "A 1", "A 2"] },
  { line := 15006, title := "an element without an end can't have a content: error 137, and then the root is empty"
    app := rendered [says "A" (el "br" [] ["x"])] [], logs := List.replicate 6 "A", page := some "", isDescribed := false },
  { line := 15006, title := "false is a content, too, for such an element"
    app := rendered [says "A" (.list ["y", el "br" [] [.bool false]])] [], logs := List.replicate 6 "A", page := some "", isDescribed := false },
  { line := 1459, title := "a text as style is error 62", app := withProperty "style" "x", logs := List.replicate 2 "A 0", page := some "", isDescribed := false },
  { line := 14519, title := "a text as dangerouslySetInnerHTML is error 61", app := withProperty "dangerouslySetInnerHTML" "x", logs := List.replicate 2 "A 0", page := some "", isDescribed := false },
  { line := 15029, title := "React calls the hasOwnProperty of the properties, and with one of their own that is an error of JavaScript"
    app := withProperty "hasOwnProperty" 1, logs := List.replicate 2 "A 0", page := some "", isDescribed := false },
  { line := 14532, title := "muted is a property of the node, and not an attribute", app := withProperty "muted" (.bool true), logs := ["A 0", "A 1", "A 2"], isDescribed := false }]

/-! ## What stays, and what begins anew -/

def item : String × Thing := component "Item" [useState "n" "set" 0, .log (.plus (prop "a") (v "n")), .give (el "li" [onClick [more]] [prop "a", v "n"])]
/-- `keys.map((k) => <Item key={k} a={k} />)` -/
def items (keys : List String) : Ex := .each (.list (keys.map .text)) "k" ((el "Item" [("a", v "k")]).keyed (v "k"))
/-- `keys.map((k) => <li key={k}>{k}</li>)` -/
def plain (keys : List String) : Ex := .each (.list (keys.map .text)) "k" ((el "li" [] [v "k"]).keyed (v "k"))

def lists : List ByHand := [
  { line := 3967, title := "a component with a key keeps its state wherever it goes"
    app := switch (items ["a", "b", "c"]) (items ["c", "x", "a"]) [item] [.click 1]
    logs := ["A 0", "a0", "b0", "c0", "A 1", "c0", "x0", "a1"], page := some "<div>[<li>[\"c\",\"0\"],<li>[\"x\",\"0\"],<li>[\"a\",\"1\"]]" },
  { line := 9253, title := "a new element isn't put before one that has to move itself"
    app := switch (plain ["a", "b"]) (plain ["b", "x", "a"]) [], logs := ["A 0", "A 1"], page := some "<div>[<li>[\"b\"],<li>[\"x\"],<li>[\"a\"]]" },
  { line := 4129, title := "a component of another type at the same place begins anew"
    app := switch (el "B") (el "C") [component "B" [useState "m" "setM" "b", .log (v "m"), .give (el "b" [] [v "m"])], component "C" [useState "m" "setM" "c", .log (v "m"), .give (el "b" [] [v "m"])]]
    logs := ["A 0", "b", "A 1", "c"], page := some "<div>[<b>[\"c\"]]" },
  { line := 4131, title := "the same type with another key begins anew, too"
    app := switch ((el "B").keyed "a") ((el "B").keyed "b") [component "B" [useState "m" "setM" (fn "init" [.log "init", .give 1]), .give (v "m")]], logs := ["A 0", "init", "A 1", "init"] },
  { line := 3920, title := "null has a place in a list, and what is behind it stays"
    app := switch (.list [.null, el "B"]) (.list [el "i", el "B"]) [component "B" [useState "m" "setM" (fn "init" [.log "init", .give 1]), .give (el "b")]]
    logs := ["A 0", "init", "A 1"], page := some "<div>[<i>[],<b>[]]" },
  { line := 4113, title := "a component that is made in a render is another one each time"
    app := rendered [has "A" (el "div" [onClick [more]] [.element (v "Inner") none []]) [.const "Inner" (fn "Inner" [useState "m" "setM" (fn "init" [.log "init", .give 1]), .give (v "m")])]]
    logs := ["A 0", "init", "A 1", "init"] },
  { line := 9250, title := "a component with several nodes comes before the first node behind it, past a component that shows nothing"
    app := switch (.list [el "B", el "None", el "Two"]) (.list [.null, el "None", el "Two"]) [says "None" .null, says "Two" (.list [el "i", el "b"]), says "B" (.list [el "p", "x"])] [.click 0, .click 0]
    logs := ["A 0", "B", "None", "Two", "A 1", "None", "Two", "A 0", "B", "None", "Two"], page := some "<div>[<p>[],\"x\",<i>[],<b>[]]" },
  { line := 9240, title := "a new component at the end of the one around it comes before what is behind that one"
    app := rendered [says "C" (el "b"), has "B" (.list [el "i" [onClick [more]], .either (.less (v "n") 1) .null (el "C")]), says "A" (el "p" [] [el "B", el "u"])] [.click 1]
    logs := ["A", "B 0", "B 1", "C"], page := some "<p>[<i>[],<b>[],<u>[]]" },
  { line := 10201, title := "a component that goes takes all its nodes with it, also those of the components in it"
    app := switch (.list [el "B", "end"]) (.list [.null, "end"]) [says "C" (.list [el "i", "y"]), says "B" (.list ["x", el "C", el "b" [] [el "C"]])]
    logs := ["A 0", "B", "C", "C", "A 1"], page := some "<div>[\"end\"]" },
  { line := 1427, title := "the text of an element comes into the one that is there already, and where there is none or it's empty, the element gets it"
    app := rendered [has "A" (el "p" [onClick [more]] [.either (.less (v "n") 1) "a" (.either (.less (v "n") 2) "b" (.either (.less (v "n") 3) "" "c"))])] [.click 0, .click 0, .click 0]
    logs := ["A 0", "A 1", "A 2", "A 3"], page := some "<p>[\"c\"]" },
  { line := 8058, title := "a text and then a component, and back: the text of the element goes before the component comes"
    app := switch "x" (el "B") [says "B" (el "b")] [.click 0, .click 0], logs := ["A 0", "A 1", "B", "A 0"], page := some "<div>[\"x\"]" },
  { line := 3588, title := "what goes is taken away in its order, before what comes is put in"
    app := switch (items ["a", "b", "c"]) (items ["x", "b"]) [item], logs := ["A 0", "a0", "b0", "c0", "A 1", "x0", "b0"], page := some "<div>[<li>[\"x\",\"0\"],<li>[\"b\",\"0\"]]" }]

/-! ## When something is rendered -/

def times : List ByHand := [
  { line := 13545, title := "root.render waits for a task, and until then the container has what was there before"
    app := { things := [says "A"], events := [.render false (el "A"), .task] }, logs := ["A"], page := some "\"x\"" },
  { line := 9922, title := "the first commit empties the container", app := rendered [says "A" .null] [], logs := ["A"], page := some "" },
  { line := 4410, title := "of two calls of root.render before the task only the last one counts"
    app := { things := [component "A" [.log (prop "a"), .give (prop "a")]], events := [.render false (el "A" [("a", 1)]), .render false (el "A" [("a", 2)]), .task, .task] }
    logs := ["2"], page := some "\"2\"" },
  { line := 12013, title := "a setter outside of any event waits for a task, too, and all that is asked for until then is one render"
    app := one [] [.outside [call (.global "out") [1], .log "through"], out [adds 1], .task], logs := ["A 0", "through", "A 2"] },
  { line := 12404, title := "flushSync renders before it returns, also in a handler"
    app := one [.react [] .flushSync [fn "now" [more]], .log "through", set (adds 1)] [.click 0], logs := ["A 0", "A 1", "through", "A 2"] },
  { line := 12405, title := "flushSync in a component renders nothing more, and what it has asked for comes behind the commit"
    app := { things := [has "B" (v "n") [.put "setB" (v "set")],
               component "A" [.log "A", .react [] .flushSync [fn "now" [.when (.less (.global "count") 1) [.put "count" 1, call (.global "setB") [5]] []]], .log "through", .give (el "B")]]
             events := [.outside [.put "count" 1], .render true (el "A"), .outside [.put "count" 0], .render true (el "A")] }, logs := ["A", "through", "B 0", "A", "through", "B 0", "B 5"] },
  { line := 697, title := "a click renders what waits for a task, too, and then the task has nothing to do"
    app := one [set (adds 10)] [out [1], .click 0, .task], logs := ["A 0", "A 11"] },
  { line := 18506, title := "root.unmount takes away everything at once"
    app := one [] [.unmount, .task], logs := ["A 0"], page := some "" },
  { line := 18494, title := "after root.unmount a render is an error", app := one [] [.unmount, .render false (el "A"), .task], logs := ["A 0"], page := some "" },
  { line := 18502, title := "a second root.unmount does nothing", app := one [] [.unmount, .unmount, out [1], .task], logs := ["A 0"], page := some "" },
  { line := 13545, title := "what was asked for before root.unmount isn't rendered any more", app := one [] [.render false (el "A"), .unmount, .task], logs := ["A 0"], page := some "" }]

/-! ## Clicks -/

/-- A handler that looks at its event -/
def event (body : List St) (events : List Event) : App := rendered [has "A" (el "p" [("onClick", fn "click" body ["e"])])] events

/-- `<div onClick… onClickCapture…><p onClick… onClickCapture…>n</p></div>`, where each handler says its name and does something. -/
def nested (body : List St) (events : List Event) : App :=
  let on (property name : String) : String × Ex := (property, fn name (.log name :: body))
  rendered [has "A" (el "div" [on "onClick" "outer", on "onClickCapture" "outerCapture"] [el "p" [on "onClick" "inner", on "onClickCapture" "innerCapture"] [v "n"]])] events

/-- Something in a `<div>` that says when it hears of a click -/
def inDiv (e : Ex) (events : List Event) : App := rendered [has "A" (el "div" [onClick [.log "outer"]] [e])] events

def clicks : List ByHand := [
  { line := 13757, title := "on the way down the outermost handler comes first, and on the way up the innermost one"
    app := nested [] [.click 1, .click 0], logs := ["A 0", "outerCapture", "innerCapture", "inner", "outer", "outerCapture", "outer"] },
  { line := 13830, title := "when a person clicks, what onClickCapture has asked for is on the page before onClick runs"
    app := nested [set (adds 1)] [.click 1], logs := ["A 0", "outerCapture", "innerCapture", "A 2", "inner", "outer", "A 4"] },
  { line := 13830, title := "when a script calls click(), everything is one render, behind the script"
    app := nested [set (adds 1)] [.click 1 true], logs := ["A 0", "outerCapture", "innerCapture", "inner", "outer", "A 4"] },
  { line := 9222, title := "the handlers are those of the last render, also where no attribute has changed"
    app := one [.log (v "n"), more] [.click 0, .click 0], logs := ["A 0", "0", "A 1", "1", "A 2"] },
  { line := 1691, title := "the handler is looked for when the event comes: what a handler on the way down has changed counts on the way up"
    app := rendered [has "A" (el "p" [("onClickCapture", fn "first" [more]), ("onClick", fn "second" [.log (v "n")])] [])], logs := ["A 0", "A 1", "1"] },
  { line := 14034, title := "a handler that takes away its element doesn't keep the handlers around it from running"
    app := rendered [has "A" (el "div" [onClick [.log "outer"]] [.either (.less (v "n") 1) (el "p" [onClick [.react [] .flushSync [fn "now" [more]], .log "inner"]]) .null])] [.click 1]
    logs := ["A 0", "A 1", "inner", "outer"], page := some "<div>[]" },
  { line := 1793, title := "a handler gets an event of React, with the type of the event in the browser", app := event [.log (.get (v "e") "type")] [.click 0], logs := ["A 0", "click"] },
  { line := 4157, title := "a portal that nobody renders is an object like any other, and null as its key is none (line 55 of react-dom)", logs := ["A 0", "#6=portal null \"x\" node 1"]
    app := event [.log (.portal "x" (.get (v "e") "target") (some .null))] [.click 0] },
  { line := 1797, title := "an event has more properties than those that are described", app := event [.log (.get (v "e") "bubbles")] [.click 0], logs := ["A 0", "true"], isDescribed := false },
  { line := 1719, title := "a handler that is no function is error 231, and after it an update from outside waits for a task as before"
    app := rendered [has "A" (el "p" [("onClick", "bad")] [v "n"]) [.put "out" (v "set")]] [.click 0, out [1], .task], logs := ["A 0", "A 1"], isDescribed := false },
  { line := 13830, title := "a click by a script within a click on the same node does nothing, when that one is by a script, too"
    app := event [.log "click", .method "_" (.get (v "e") "currentTarget") "click" []] [.click 0 true, .click 0], logs := ["A 0", "click", "click", "click"] },
  { line := 1795, title := "an event says which element was hit, and which one has the handler", logs := ["A 0", "true", "false"]
    app := let same := .log (.same (.get (v "e") "target") (.get (v "e") "currentTarget"))
      rendered [has "A" (el "div" [("onClick", fn "outer" [same] ["e"])] [el "p" [("onClick", fn "inner" [same] ["e"])]])] [.click 1] },
  { line := 13884, title := "a click at a label is another one at what it's for, and that comes up to the label, too", isDescribed := false
    app := rendered [has "A" (el "label" [onClick [set (adds 1)]] [el "output" [] [v "n"]])] [.click 0 true], logs := ["A 0", "A 2"] },
  { line := 13884, title := "for the browser a laBel is a label, too", isDescribed := false
    app := rendered [has "A" (el "laBel" [onClick [set (adds 1)]] [el "output" [] [v "n"]])] [.click 0 true], logs := ["A 0", "A 2"] },
  { line := 13884, title := "a script can't click anything in a field set that is disabled, and DISABLED is that, too, also when it's empty", isDescribed := false
    app := rendered [has "A" (el "fieldset" [("DISABLED", "")] [el "span" [onClick [.log "span"]]])] [.click 1 true], logs := ["A 0"] },
  { line := 14803, title := "a button is an element as any other", logs := ["A 0", "A 1", "A 2"], page := some "<button type=\"button\">[\"2\"]"
    app := rendered [has "A" (el "button" [("type", "button"), onClick [more]] [v "n"])] [.click 0, .click 0 true] },
  { line := 13884, title := "a person can't click a button that is disabled, nor what is in it, and a script can't click the button itself. Nobody around it hears of that"
    app := inDiv (el "button" [("disabled", 1), onClick [.log "button"]] [el "b" [onClick [.log "b"]]]) [.click 1, .click 2, .click 1 true], logs := ["A 0"] },
  { line := 1693, title := "what is in such a button can be clicked by a script, and React calls all handlers but those of the button"
    app := inDiv (el "button" [("disabled", 1), onClick [.log "button"]] [el "b" [onClick [.log "b"]]]) [.click 2 true], logs := ["A 0", "b", "outer"] },
  { line := 1693, title := "with a Symbol for disabled the browser lets a click through, and React doesn't call the handler of the button"
    app := inDiv (el "button" [("disabled", .the "Fragment"), onClick [.log "button"]]) [.click 1, .click 1 true], logs := ["A 0", "outer", "outer"] },
  { line := 1707, title := "for the browser a buTTon is a button, too, and DISABLED disables it. For React neither is so"
    app := inDiv (.list [el "buTTon" [("disabled", 1), onClick [.log "first"]] [el "b"], el "button" [("DISABLED", ""), onClick [.log "second"]] [el "b"]])
      [.click 1, .click 1 true, .click 3, .click 3 true, .click 2 true, .click 4 true], logs := ["A 0", "first", "outer", "second", "outer"] },
  { line := 1693, title := "a button that its first click disables hears no second one"
    app := rendered [has "A" (el "button" [("disabled", .less 0 (v "n")), onClick [more]])] [.click 0, .click 0, .click 0 true], logs := ["A 0", "A 1"] },
  { line := 1693, title := "a button that is disabled on the way down isn't called on the way up"
    app := rendered [has "A" (el "div" [("onClickCapture", fn "first" [more])] [el "button" [("disabled", .less 0 (v "n")), onClick [.log "button"]]])] [.click 1], logs := ["A 0", "A 1"] },
  { line := 9203, title := "React focuses a button with autoFocus", app := rendered [has "A" (el "button" [("autoFocus", .object [])])] [], logs := ["A 0"], isDescribed := false },
  { line := 13884, title := "a button can open something in the browser", logs := ["A 0", "button"], isDescribed := false
    app := rendered [has "A" (el "button" [("popoverTarget", "x"), onClick [.log "button"]])] [.click 0] },
  { line := 13884, title := "and it can ask another element to do something", logs := ["A 0", "button"], isDescribed := false
    app := rendered [has "A" (el "button" [("commandFor", "x"), ("command", "close"), onClick [.log "button"]])] [.click 0] },
  { line := 1020, title := "when an element is gone before the event comes up again, nobody hears of it"
    app := rendered [has "A" (el "div" [onClick [.log "outer"]] [.either (.less (v "n") 1) (el "p" [("onClickCapture", fn "inner" [.log "inner", more])]) .null])] [.click 1]
    logs := ["A 0", "inner", "A 1"], page := some "<div>[]" }]

def byHand : List ByHand := states ++ skipped ++ properties ++ lists ++ times ++ clicks

/-! ## What the check counts -/

/-- Apps with the numbers that `apps.js` has to write for them: how many components there are at most, and whether a state changes, the keys of a list do, and a component is skipped. -/
def counted : List (App × List Nat) := [
  (rendered [has "A" (v "n")] [], [1, 0, 0, 0]),
  (rendered [has "A" (el "p" [onClick [more]] [v "n"])], [1, 1, 0, 0]),
  -- the very same element once more: nobody runs, and the component is skipped
  ({ things := [says "A", ("same", .value (el "A"))], events := [.render true (.the "same"), .render true (.the "same")] }, [1, 0, 0, 1]),
  (switch (plain ["a", "b"]) (plain ["b", "a"]) [], [1, 1, 1, 0]),
  (switch (plain ["a", "b"]) (plain ["b"]) [], [1, 1, 1, 0]),
  (switch (plain ["a"]) (plain ["b"]) [], [1, 1, 0, 0]),
  (switch (plain ["a", "b,c"]) (plain ["a,b", "c"]) [], [1, 1, 1, 0]),
  -- `A` runs twice and `B` never
  (rendered [says "B", ("same", .value (el "B")), has "A" (el "p" [onClick [.react [] .flushSync [fn "now" [more]], more]] [.the "same"])] [.click 0, .click 0], [2, 1, 0, 1])]

/-! ## The language itself -/

/-- A script by which nothing is rendered, with some things that it can speak of -/
def script (body : List St) : App := { things := [("Catch", .boundary), ("Fragment", .value 1), ("f", .func ["x"] [.give (v "x")])], events := [.outside body] }

/-- Scripts, and whether something is said of them here: then it's what JavaScript does. Of all else that JavaScript has nothing is said. -/
def scripts : List (List St × Bool) := [
  ([.log (.object [("ä \"", 1), ("then", fn "then" [])])], true),
  ([.log (.get (.list [1, 2]) "1"), .log (.get (.list [1, 2]) "2"), .log (.get (.list [1, 2]) "length")], true),
  ([.log (.get (.list [1, 2]) "01")], false), ([.log (.get (.list []) "map")], false),
  ([.log (.get (.object [("toString", 1)]) "toString"), .log (.get (.object []) "x")], true), ([.log (.get (.object []) "toString")], false),
  ([.log (.get (el "p") "ref"), .log (.get (el "p" [("ref", 1)]) "ref"), .log (.get ((el "p").keyed 1) "key")], true), ([.log (.get (el "p") "$$typeof")], false),
  ([.log (.get (fn "f" []) "length")], false), ([.log (.get "ab" "length")], false), ([.log (.get .null "length")], true),
  ([.method "_" "ab" "trim" [], .log "through"], false), ([.method "_" .undefined "trim" [], .log "through"], true),
  -- a class that is called is an error
  ([call (.the "Catch"), .log "through"], false), ([call 1, call (.the "f") [2], .log "through"], true),
  -- the right side is made first, also when there is no object that could get it
  ([.set .null "x" (.list []), .log (.list [])], true),
  ([.log (.the "Fragment"), .log (.the "Suspense"), .log (.the "none")], true),
  -- a Symbol with a line break in its text
  ([.method "x" (.the "Suspense") "constructor" ["a\nb"], .log (v "x")], false)]

/-! ## What the log doesn't say -/

/-- A click calls one of two functions with the same name. -/
def calls (f : String) (args : List Ex) : App :=
  rendered [has "A" (el "p" [onClick [call (v f) args]]) [.const "f" (fn "f" [.put "x" 1] ["a"]), .const "g" (fn "f" [.put "x" 2] ["a"])]]

/-- A handler is one of two functions with the same name, each made when the other one isn't. -/
def chosen (isFirst : Bool) : App := rendered [has "A" (el "p" [("onClick", .either (.bool isFirst) (fn "f" [.put "x" 1]) (fn "f" [.put "x" 2]))])]

def apart : List Apart := [
  { title := "which of two functions with the same name is called", one := calls "f" [], other := calls "g" [] },
  { title := "where in the app a function is, when another one is never made in its place", one := chosen true, other := chosen false },
  { title := "what is a name in an object, and what is a value", one := script [.log (.object [("x", 1), ("y", 2)])], other := script [.log (.object [("x:1,y", 2)])] },
  { title := "whether the type of an element is a Symbol or a text", one := script [.log (.element (.the "Suspense") none [])], other := script [.log (.element "Suspense" none [])] },
  { title := "which of two copies of the same properties an element has (jsx makes one when there is a `key` in them)", one := copied "x", other := copied "y" },
  { title := "what root.render gets, when nothing else speaks of it", one := clicked ((el "Fragment" [] [el "p"]).keyed "a"), other := clicked ((el "Fragment" [] [el "p"]).keyed "b") },
  { title := "what a hook is given, when it doesn't count any more", one := given 1, other := given 2 },
  { title := "at which element an event is", one := clicked (el "div" [onClick []] [el "p"]), other := clicked (el "div" [] [el "p" [onClick []]]) },
  { title := "whether a function gets undefined or nothing", one := calls "f" [], other := calls "f" [.undefined] },
  { title := "which of two events it is: on the way up a handler gets another one than on the way down", one := events "x", other := events "e" }]
  -- a name in the log can be that of a thing of the app, or a value that is no object
  ++ [("Fragment", .the "saved"), ("NaN", .num .nan), ("undefined", .undefined)].map fun (name, value) =>
    { title := s!"which argument is a thing with the name {name}, and which is {name} itself", one := exchanged name [.the name, value, .null], other := exchanged name [value, .the name, .null] }
where
  exchanged (name : String) (args : List Ex) : App :=
    { things := [("saved", .value (.the "Fragment")), (name, .func [] []), ("wrap", .func ["a", "b"] [])], events := [.outside [call (.the "wrap") args]] }
  copied (x : String) : App :=
    let copy (key : String) : Ex := .get (.jsx "p" none (.object [("key", key)])) "props"
    rendered [says "B" "ok", component "A" [.const "x" (copy "a"), .const "y" (copy "b"), .give (.jsx (.the "B") none (v x))]] []
  given (later : Nat) : App := rendered [has "A" (el "p" [onClick [more]]) [useState "m" "setM" (.either (.less (v "n") 1) 0 (.num (.ofRat later)))]]
  clicked (e : Ex) : App := { things := [("page", .value e)], events := [.render true (.the "page"), .click 1] }
  events (x : String) : App :=
    rendered [has "A" (el "p" [("onClickCapture", fn "down" [.put "x" (v "e")] ["e"]), ("onClick", fn "up" [.log (if x == "x" then .global "x" else v "e")] ["e"])])]

end ReactDom.Client.Try.Core
