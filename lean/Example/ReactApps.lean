import ReactDom.Client.Try.Play

/-!
# What small apps do

Some apps with states and clicks, in the small language of `ReactDom/Client/Try/Language.lean`, and behind each of them what it is in JavaScript. What it does is said by the functions of
`ReactDom/Client`, and no React runs here. `lake exe react-dom-check apps` holds the same functions against React itself.
-/

namespace Example.ReactApps

open ReactDom.Client.Try

/-- What the container has after each event -/
def pages (a : App) : List String := (a.says.getD ["=> nothing is said"]).filterMap fun e => if e.startsWith "=> " then some (e.drop 3).toString else none

/-- The functions of the app that run in all these events, one after the other -/
def runs (a : App) : List String := (a.says.getD ["nothing is said()"]).filterMap fun e =>
  let name := (e.takeWhile Char.isAlpha).toString
  if (e.drop name.length).startsWith "(" then some name else none

/-- What the last event asks of the DOM. The nodes have the numbers in which they are made. -/
def asked (a : App) : List String := (((a.says.getD []).map readable).reverse.drop 1 |>.takeWhile fun e => !e.startsWith "> ").reverse.filter fun e => e.front.isDigit

/-! ## A counter -/

/-- A paragraph that counts its clicks. `next` is what the handler gives to `setN`, twice. -/
def counter (next : Ex) : App where
  things := [component "Counter" [useState "n" "setN" 0, .give (el "p" [onClick [call (v "setN") [next], call (v "setN") [next]]] [v "n"])]]
  events := [.render true (el "Counter"), .click 0, .click 0]

#guard (counter (.plus (v "n") 1)).js = "function Counter(props) {
  const [n, setN] = useState(0);
  return <p onClick={function click() {
    setN((n + 1));
    setN((n + 1));
  }}>{n}</p>;
}
flushSync(() => root.render(<Counter />));
// a click at element 0
// a click at element 0"

-- `n` is a constant of the render that has made the handler. So both calls ask for the same, and a click counts once.
#guard pages (counter (.plus (v "n") 1)) = ["<p>[\"0\"]", "<p>[\"1\"]", "<p>[\"2\"]"]
-- A function gets the state that the update before it has made.
#guard pages (counter (fn "next" [.give (.plus (v "n") 1)] ["n"])) = ["<p>[\"0\"]", "<p>[\"2\"]", "<p>[\"4\"]"]
-- All that this handler asks for is one render after it.
#guard runs (counter (.plus (v "n") 1)) = ["Counter", "click", "Counter", "click", "Counter"]
-- Setting the state that is there already renders nothing.
#guard runs (counter (v "n")) = ["Counter", "click", "click"]

/-! ## Who renders -/

/-- A component with a state around another one, which it gets as `children`. -/
def around : App where
  things := [
    component "Slow" [.give "slow"],
    component "Fast" [useState "n" "setN" 0, .give (el "p" [onClick [call (v "setN") [.plus (v "n") 1]]] [v "n", prop "children"])],
    component "Page" [.give (el "Fast" [] [el "Slow"])]]
  events := [.render true (el "Page"), .click 0]

#guard around.js = "function Slow(props) {
  return \"slow\";
}
function Fast(props) {
  const [n, setN] = useState(0);
  return <p onClick={function click() { setN((n + 1)); }}>{n}{props.children}</p>;
}
function Page(props) {
  return <Fast><Slow /></Fast>;
}
flushSync(() => root.render(<Page />));
// a click at element 0"

-- `Page` has made `<Slow />`, and doesn't run again. So `Fast` gets the very same element, and React skips it.
#guard runs around = ["Page", "Fast", "Slow", "click", "Fast"]
#guard pages around = ["<p>[\"0\",\"slow\"]", "<p>[\"1\",\"slow\"]"]
#guard asked around = ["1 data \"1\""]

/-! ## A list -/

/-- A list of things to do, which can be done. A click at the first paragraph puts one more in front. -/
def list (withKeys : Bool) : App where
  things := [
    component "Item" [useState "isDone" "setDone" "", .give (el "li" [onClick [call (v "setDone") [" is done"]]] [prop "name", v "isDone"])],
    component "List" [useState "names" "setNames" (.list ["b", "c"]),
      .give (el "div" [] [el "p" [onClick [call (v "setNames") [.list ["a", "b", "c"]]]] ["more"],
        el "ul" [] [.each (v "names") "name" (if withKeys then (el "Item" [("name", v "name")]).keyed (v "name") else el "Item" [("name", v "name")])]])]]
  events := [.render true (el "List"), .click 3, .click 1]

#guard (list true).js = "function Item(props) {
  const [isDone, setDone] = useState(\"\");
  return <li onClick={function click() { setDone(\" is done\"); }}>{props.name}{isDone}</li>;
}
function List(props) {
  const [names, setNames] = useState([\"b\", \"c\"]);
  return <div><p onClick={function click() { setNames([\"a\", \"b\", \"c\"]); }}>more</p><ul>{names.map((name) => <Item key={name} name={name} />)}</ul></div>;
}
flushSync(() => root.render(<List />));
// a click at element 3
// a click at element 1"

-- With keys each item takes its state and its nodes with it, and only the new one is put in.
#guard asked (list true) = ["9 = text \"a\"", "10 = element \"li\"", "10 append 9", "6 insert 10 before 3"]
#guard pages (list true) = [
  "<div>[<p>[\"more\"],<ul>[<li>[\"b\"],<li>[\"c\"]]]",
  "<div>[<p>[\"more\"],<ul>[<li>[\"b\",\" is done\"],<li>[\"c\"]]]",
  "<div>[<p>[\"more\"],<ul>[<li>[\"a\"],<li>[\"b\",\" is done\"],<li>[\"c\"]]]"]
-- Without them the state stays at its place: it was `b` that was done, and now it is `a`.
#guard (pages (list false)).getLast? = some "<div>[<p>[\"more\"],<ul>[<li>[\"a\",\" is done\"],<li>[\"b\"],<li>[\"c\"]]]"

/-! ## A state that begins anew -/

/-- A name that somebody can change, for a person that somebody can change, too. With a key each person has a name of their own. -/
def profile (withKey : Bool) : App where
  things := [
    component "Name" [useState "name" "setName" (prop "person"), .give (el "b" [onClick [call (v "setName") [.plus (v "name") "!"]]] [v "name"])],
    component "Profile" [useState "person" "setPerson" "Ada", .give (el "div" [] [el "p" [onClick [call (v "setPerson") ["Bob"]]] ["next"],
      if withKey then (el "Name" [("person", v "person")]).keyed (v "person") else el "Name" [("person", v "person")]])]]
  events := [.render true (el "Profile"), .click 2, .click 1]

#guard (profile true).js = "function Name(props) {
  const [name, setName] = useState(props.person);
  return <b onClick={function click() { setName((name + \"!\")); }}>{name}</b>;
}
function Profile(props) {
  const [person, setPerson] = useState(\"Ada\");
  return <div><p onClick={function click() { setPerson(\"Bob\"); }}>next</p><Name key={person} person={person} /></div>;
}
flushSync(() => root.render(<Profile />));
// a click at element 2
// a click at element 1"

-- The first state is taken from the properties only once. So without a key nothing changes when the person does.
#guard (pages (profile false)).getLast? = some "<div>[<p>[\"next\"],<b>[\"Ada!\"]]"
#guard (pages (profile true)).getLast? = some "<div>[<p>[\"next\"],<b>[\"Bob\"]]"
#guard asked (profile true) = ["4 = element \"b\"", "4 content \"Bob\"", "3 without 2", "3 append 4"]

end Example.ReactApps
