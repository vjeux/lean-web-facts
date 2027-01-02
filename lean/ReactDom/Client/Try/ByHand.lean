import ReactDom.Client.Try.Language

/-!
# An app by hand for each rule

What such an app shows is written beside it, and `lake exe react-dom-check apps` holds that against React itself, also where `ReactDom/Client` has no rule for it yet.
-/

namespace ReactDom.Client.Try

open ReactDom.Try

structure ByHand where
  /-- where React has the rule, a line in `react-dom-client.production.js` -/
  line : Nat
  title : String
  app : App
  /-- all that the app writes with `console.log`, in this order -/
  logs : List String
  /-- the nodes of the container in the end, when that says more -/
  page : Option String := none
  /-- whether `ReactDom/Client` has a rule for it already -/
  isDescribed : Bool := true

/-- Two apps that do something else, although a person reads the same in both logs. So that the check can't be blind for it, what is only compared has to differ. -/
structure Apart where
  title : String
  one : App
  other : App

/-- What is wrong with what an app by hand says, when this is its log in React. -/
def ByHand.wrong (b : ByHand) (log : List String) : Option String :=
  let logs := log.filterMap fun e => if e.startsWith "log " then some (e.drop 4).toString else none
  let page := (log.filter (·.startsWith "=> ")).getLast?.getD ""
  let isSaid := logs.length == b.logs.length && (logs.zip b.logs).all fun (got, said) => got == said || got == quoted (said : String)
  if !isSaid then some s!"React logs: {logs}"
  else match b.page with
    | some p => if page == "=> " ++ p then none else some s!"React shows: {page}"
    | none => none

end ReactDom.Client.Try
