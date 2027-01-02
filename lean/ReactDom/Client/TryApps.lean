import ReactDom.Client.Try.Contexts
import ReactDom.Client.Try.Core
import ReactDom.Client.Try.Effects
import ReactDom.Client.Try.Errors
import ReactDom.Client.Try.Events
import ReactDom.Client.Try.Hydration
import ReactDom.Client.Try.Lists
import ReactDom.Client.Try.Memo
import ReactDom.Client.Try.Nodes
import ReactDom.Client.Try.Play
import ReactDom.Client.Try.Random
import ReactDom.Client.Try.Refs
import ReactDom.Client.Try.States
import ReactDom.Client.Try.Suspense
import ReactDom.Client.Try.Transitions

/-!
# The description of components in a browser beside React itself

`tests/react-dom/apps.js` has React run some apps, and writes down what happens: each call of a function of the page with what it got and gave, what each hook gave, each operation of the DOM, and the
nodes that the container has after each event. Here `ReactDom/Client` says the same. First come apps by hand, for each rule one, and behind them random ones (spec 031 FR7).
-/

namespace ReactDom.Client.Try

open ReactDom.Try Facts.Syntax.Random

/-- The app by hand for each rule, and what it shows in React. -/
def byHand : List ByHand :=
  Core.byHand ++ States.byHand ++ Memo.byHand ++ Effects.byHand ++ Contexts.byHand ++ Refs.byHand ++ Nodes.byHand ++ Lists.byHand ++ Events.byHand ++ Errors.byHand ++ Suspense.byHand ++
    Transitions.byHand ++ Hydration.byHand

/-- React's files that run, as `apps.js` names them: `react`, its `jsx-runtime`, `scheduler`, and `react-dom` with its `client` and its `server` -/
def filesOfApps : String := " ".intercalate [
  "0b5529981841afa1b58c76ba85c29bb681ff5f07cd8cde6a10b967d3915b8e1c", "1e46f15002696985e80c61d47aaa30dabb03c954270a690f5f7dfbbacfa9002b", "679adff761d31e9426604f80c0e99be44a3e6f4c6834b0218ecf0312a67c171f",
  "7a05d7f7bb2b02aae84018a88d4815a2181eef48d2cb8172d403eaa2b131eefd", client, server]

/-- What `apps.js` says of an app in front of its log: how many components there are at most, and whether a state changes, the keys of a list do, and a component is skipped, each as 0 or 1. -/
def statistics (line : String) : Option (List Nat) := do
  let numbers ← (line.splitOn " ").mapM String.toNat?
  if numbers.length == 4 && (numbers.drop 1).all (· ≤ 1) && " ".intercalate (numbers.map toString) == line then some numbers else none

#guard statistics "3 1 0 1" = some [3, 1, 0, 1]
#guard ["oops 1 3 4 0", "1 1 0", "1 1 0 0 0", "1 2 0 0", "1  1 0 0", "1 1 0 -0", "more than 5000 calls", ""].all (statistics · == none)

/-- What `apps.js` writes in the place of a log -/
def tooLong : String := s!"more than {mostCalls} calls"

/-- Has React run some apps, and gives what it writes of each: some numbers about the app, and then its log, or only that it's too long. Anything else is a mistake of the check. -/
def runApps (folder : String) (apps : List App) : IO (List (List String)) := do
  let node ← IO.Process.spawn { cmd := "node", args := #["tests/react-dom/apps.js", folder, toString mostCalls], stdin := .piped, stdout := .piped }
  let (input, node) ← node.takeStdin
  let output ← IO.asTask node.stdout.readToEnd
  input.putStr ("\n".intercalate (apps.map App.json) ++ "\n")
  input.flush
  drop input
  let lines := (← IO.ofExcept (← IO.wait output)).splitOn "\n"
  if (← node.wait) != 0 || lines.length != apps.length + 2 then throw (.userError "apps.js didn't come to its end")
  if lines.head? != some filesOfApps then throw (.userError s!"React's files in {folder} aren't those of 19.3.1")
  let outs := (lines.drop 1).take apps.length |>.map (·.splitOn "\t")
  for (app, out) in apps.zip outs do
    if (statistics (out.headD "")).isNone && out != [tooLong] then throw (.userError s!"apps.js wrote {out} for this app:\n{app.js}")
  return outs
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

/-- Where two logs begin to differ, with what was before. What is only compared is shown where nothing else differs. -/
def difference (react here : List String) : String :=
  let same := ((react.zip here).takeWhile fun (a, b) => a == b).length
  let (a, b) := (react[same]?.getD "nothing more", here[same]?.getD "nothing more")
  let shown (e : String) : String := if readable a == readable b then e.replace "\x01" "   which is only compared: " else readable e
  "\n".intercalate (((react.take same).drop (same - 12)).map (fun e => "         " ++ readable e) ++ [s!"  React: {shown a}", s!"  here:  {shown b}"])

/-- What is wrong with what is said here of an app, when this is its log in React. `isDescribed` says whether something should be said of it, where somebody has written that down. -/
def App.differs (a : App) (isDescribed : Option Bool) (log : List String) : Option String := match a.says, isDescribed with
  | some says, _ => if says != log then some (difference log says) else if isDescribed == some false then some "  It's described now, and `isDescribed` says that it isn't." else none
  | none, some true => some "  Nothing is said of it here."
  | none, _ => none

/-- What came out for some random apps. -/
structure Count where
  all : Nat := 0
  /-- apps with more than `mostCalls` -/
  long : Nat := 0
  severalComponents : Nat := 0
  changedStates : Nat := 0
  changedLists : Nat := 0
  skipped : Nat := 0
  said : Nat := 0
  /-- the apps for which something else is said, and what differs -/
  wrong : List (App × String) := []

def Count.add (a b : Count) : Count where
  all := a.all + b.all
  long := a.long + b.long
  severalComponents := a.severalComponents + b.severalComponents
  changedStates := a.changedStates + b.changedStates
  changedLists := a.changedLists + b.changedLists
  skipped := a.skipped + b.skipped
  said := a.said + b.said
  wrong := a.wrong ++ b.wrong

/-- What came out for one app. -/
def count (app : App) (out : List String) : Count := match statistics (out.headD ""), app.says with
  | some [components, states, lists, skips], says =>
    let c : Count := { all := 1, severalComponents := if 1 < components then 1 else 0, changedStates := states, changedLists := lists, skipped := skips }
    match says with
    | some says => { c with said := 1, wrong := if says == out.tail then [] else [(app, difference out.tail says)] }
    | none => c
  | _, some _ => { all := 1, wrong := [(app, s!"  In React it has {tooLong}, and here it comes to its end.")] }
  | _, none => { all := 1, long := 1 }

/-- Whether the check tells the two apps of a pair apart, when `one` and `other` are their logs in React: each app has the same log here, and the two differ in what is only compared. -/
def Apart.isSeen (p : Apart) (one other : List String) : Bool :=
  p.one.says == some one && p.other.says == some other && one.map readable == other.map readable && one != other

-- when one app does here what the other one should do, it's seen
#guard Core.apart.all fun p => match p.one.says, p.other.says with | some a, some b => p.isSeen a b && !p.isSeen b a | _, _ => false

/-- The random apps of the batch `b`. -/
def someApps (has : Feature → Bool) (count seed b : Nat) : List App :=
  let start : Gen Unit := do for _ in [0:20] do let _ ← below 2
  ((do start; (List.range count).mapM fun _ => someApp has : Gen (List App)).run (UInt64.ofNat (2 * (seed * 1000003 + b) + 1))).1

/-- Has React run the apps by hand and `total` random ones, and says for how many of them `ReactDom/Client` says the same. `more` are features that the random apps can have in addition to those in `on`. The
check also fails when it has compared none of the random ones. -/
def check (folder : String) (total seed : Nat) (more : List String) : IO UInt32 := do
  if let some name := more.find? fun name => name != "all" && !features.any (·.name == name) then
    IO.eprintln s!"There is no feature {name}. There are {", ".intercalate (features.map Feature.name)}, and all"
    return 2
  let all := (← runApps folder (byHand.map (·.app))).map (·.drop 1)
  let wrong := (byHand.zip all).filterMap fun (b, log) => (b.wrong (log.map readable)).map (b, ·)
  for (b, what) in wrong do IO.println s!"line {b.line}: {b.title}\n  {what}\n  written beside it: {b.logs}{b.page.getD ""}\n"
  let described := (byHand.zip all).filter (·.1.isDescribed)
  let wrongHere := (byHand.zip all).filterMap fun (b, log) => (b.app.differs (some b.isDescribed) log).map (b, ·)
  for (b, what) in wrongHere.take 5 do IO.println s!"line {b.line}: {b.title}\n{b.app.js}\n{what}\n"
  IO.println s!"{byHand.length - wrong.length} of {byHand.length} apps by hand do in React what is written beside them"
  IO.println s!"{described.length - (wrongHere.filter (·.1.isDescribed)).length} of the {described.length} that are described do the same here"
  let pairs := Core.apart
  let (ones, others) := (← runApps folder (pairs.map (·.one)), ← runApps folder (pairs.map (·.other)))
  let blind := (pairs.zip (ones.zip others)).filter fun (p, one, other) => !p.isSeen (one.drop 1) (other.drop 1)
  for (p, _) in blind do IO.println s!"The check doesn't see {p.title}.\n{p.one.js}\n"
  IO.println s!"{pairs.length - blind.length} of {pairs.length} pairs of apps, whose logs read the same, are told apart"
  let numbers := (← runApps folder (Core.counted.map (·.1))).map fun out => statistics (out.headD "")
  let miscounted := (Core.counted.zip numbers).filter fun ((_, n), got) => some n != got
  for ((a, n), got) in miscounted do IO.println s!"{a.js}\n  apps.js counts {got}, and that should be {n}\n"
  -- the language itself
  let some_ (n : Nat) (script : Gen (List St)) : List (List St) := (((List.range n).mapM fun _ => script).run (UInt64.ofNat (2 * seed + 1))).1
  let scripts := [
    ("by which nothing is rendered", Core.scripts.map (fun (body, isDescribed) => (Core.script body, some isDescribed)) ++ (some_ 2000 someScriptAlone).map fun body => (Core.script body, none)),
    ("in a handler of a click", (some_ 2000 someHandledScript).map fun body => (Core.handled body, none))]
  let mut misread := 0
  for (place, all) in scripts do
    let wrong := (all.zip (← runApps folder (all.map (·.1)))).filterMap fun ((a, isDescribed), out) => (a.differs isDescribed (out.drop 1)).map (a, ·)
    for (a, what) in (wrong.mergeSort fun a b => a.1.json.length ≤ b.1.json.length).take 3 do IO.println s!"{a.js}\n{what}\n"
    let said := (all.filter (·.1.says.isSome)).length
    IO.println s!"{said - wrong.length} of {said} scripts {place} do the same as in JavaScript, and of {all.length - said} more nothing is said"
    misread := misread + wrong.length
  let has (f : Feature) := on.contains f || more.contains "all" || more.contains f.name
  let size := 2500
  let mut c : Count := {}
  let mut rest := (List.range ((total + size - 1) / size)).map fun b => (b, min size (total - b * size))
  while !rest.isEmpty do
    let tasks ← (rest.take 6).mapM fun (b, n) => IO.asTask do
      let apps := someApps has n seed b
      let out ← runApps folder apps
      return (apps.zip out).foldl (fun c (app, out) => c.add (count app out)) {}
    for t in tasks do c := c.add (← IO.ofExcept (← IO.wait t))
    rest := rest.drop 6
  for (app, what) in (c.wrong.mergeSort fun a b => a.1.json.length ≤ b.1.json.length).take 3 do IO.println s!"{app.js}\n{what}\n"
  IO.println s!"{c.said - c.wrong.length} of {c.said} random apps do the same. Of {c.all - c.said - c.long} more nothing is said, and {c.long} are left out, since they have more than {mostCalls} calls"
  IO.println s!"{c.severalComponents} have more than one component, {c.changedStates} a state that changes, {c.changedLists} a list whose keys change, {c.skipped} a component that is skipped"
  let isIdle := total != 0 && c.said == 0
  if isIdle then IO.println "Nothing was compared: of none of these random apps something is said"
  return if wrong.isEmpty && wrongHere.isEmpty && blind.isEmpty && misread == 0 && miscounted.isEmpty && c.wrong.isEmpty && !isIdle then 0 else 1

/-- Prints the apps by hand for some lines of React, or all of them, each with its log in React, but without what is only compared. -/
def explain (folder : String) (lines : List Nat) : IO UInt32 := do
  let chosen := byHand.filter fun b => lines.isEmpty || lines.contains b.line
  for (b, log) in chosen.zip (← runApps folder (chosen.map (·.app))) do IO.println s!"## Line {b.line}: {b.title}\n\n{b.app.js}\n\n{"\n".intercalate ((log.drop 1).map fun e => "    " ++ readable e)}\n"
  return 0

end ReactDom.Client.Try
