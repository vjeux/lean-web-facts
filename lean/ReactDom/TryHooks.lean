import ReactDom.Hooks
import ReactDom.TryElements

/-!
# The description of hooks beside React itself

Components in a small language, which use hooks, set states while they render, and hand functions to hooks that use hooks again. `tests/react-dom/hooks.js` has React's own `renderWithHooks` run
them, and here `Hooks.lean` does. What every hook gives on the way is compared, in every run of a component. First come components for each line of React's functions, and behind them random ones
(spec 031 FR7).
-/

namespace ReactDom.Hooks.Try

open Ecma Ecma.Machine EcmaEngine Facts.Pieces Facts.Syntax.Random ReactDom.Try Elements Elements.Try

/-! ## The functions of a page -/

/-- An expression. A page has registers, which all its functions read and write. `plus` joins texts and adds Numbers, and gives *undefined* for objects and for a text of more than 99 code units. An
Array in an Array is *null*. So nothing gets longer and longer in a component that runs again and again. -/
inductive Ex where
  | const (v : Val sorts)
  | reg (i : Nat)
  | arg (i : Nat)
  | func (k : Nat)
  | list (es : List Ex)
  | plus (a b : Ex)
  | less (a b : Ex)
deriving Inhabited

/-- A statement. What a hook gives goes to the register `r`, and its setter to `q`. -/
inductive St where
  | put (r : Nat) (e : Ex)
  | useState (r q : Nat) (init : Ex)
  | useReducer (r q : Nat) (reducer arg init : Ex)
  | useMemo (r : Nat) (f deps : Ex)
  | useCallback (r : Nat) (f deps : Ex)
  | useRef (r : Nat) (init : Ex)
  | useContext (r c : Nat)
  | useId (r : Nat)
  | useEffect (r which : Nat)
  | useDeferredValue (r : Nat) (value init : Ex)
  | useTransition (r : Nat)
  | useOptimistic (r : Nat) (e : Ex)
  | useSyncExternalStore (r : Nat) (f : Ex)
  | useMemoCache (r size : Nat)
  | read (r ref : Nat)
  | write (ref : Nat) (e : Ex)
  | set (q : Nat) (e : Ex)
  | call (r : Nat) (f : Ex) (args : List Ex)
  | when (c : Ex) (body : List St)
deriving Inhabited

structure Func where
  body : List St
  result : Ex
deriving Inhabited

instance {W : Type} : Inhabited (Page W) := ⟨⟨fun _ => false, fun _ _ _ => none⟩⟩

structure Own where
  regs : List (Nat × Data) := []
  /-- the setters so far, each with its queue -/
  setters : List (Nat × Setter) := []
  log : List String := []
  calls : Nat := 0

abbrev Run := React Own

/-- The objects of a page: its functions have the numbers from 10 on, the setters those from 1000 on, and what `useRef` makes those from 1000000 on. -/
def functionAt (k : Nat) : Data := .val (.obj (10 + k))
def setterAt (queue : Nat) : Data := .val (.obj (1000 + queue))
def refAt (number : Nat) : Data := .val (.obj (1000000 + number))

def refOf : Data → Option Nat
  | .val (.obj r) => if 1000000 ≤ (r : Nat) then some ((r : Nat) - 1000000) else none
  | _ => none

partial def value (args : List Data) : Ex → Run Data
  | .const v => return .val v
  | .reg i => return ((← get).page.regs.lookup i).getD (.val .undefined)
  | .arg i => return args[i]?.getD (.val .undefined)
  | .func k => return functionAt k
  | .list es => do return .list ((← es.mapM (value args)).map fun | .list _ => .val .null | d => d)
  | .plus a b => do
    let a ← value args a
    let b ← value args b
    match a, b with
    | .val (.num x), .val (.num y) => return .val (.num ((model .v8).numAdd x y))
    | _, _ => match textOf a, textOf b with
      | some s, some t => return if s.length + t.length < 100 then .val (.str (.ofUnits (s.units ++ t.units))) else .val .undefined
      | _, _ => return .val .undefined
  | .less a b => do
    let a ← value args a
    let b ← value args b
    match a, b with
    | .val (.num x), .val (.num y) => return .val (.bool ((model .v8).numLt x y))
    | _, _ => return .val (.bool false)

partial def said : Data → String
  | .val (.obj r) => if 1000000 ≤ (r : Nat) then s!"[\"ref\",{(r : Nat) - 1000000}]" else if 1000 ≤ (r : Nat) then s!"[\"set\",{(r : Nat) - 1000}]" else s!"[\"f\",{(r : Nat) - 10}]"
  | .list ds => listed ["\"l\"", listed (ds.map said)]
  | d => dataText d

def put (r : Nat) (d : Data) : Run Unit := modify fun s =>
  { s with page := { s.page with regs := (r, d) :: s.page.regs.filter (·.1 != r), log := s.page.log ++ [said d] } }

def both (r q : Nat) (x : Data × Setter) : Run Unit := do
  modify fun s => { s with page := { s.page with setters := (x.2.queue, x.2) :: s.page.setters } }
  put r x.1
  put q (setterAt x.2.queue)

mutual
partial def step (table : List Func) (args : List Data) (s : St) : Run Unit := do
  let of := value args
  let P : Page Own := page table
  let here := put
  match s with
  | .put r e => here r (← of e)
  | .useState r q e => both r q (← useState P (← of e))
  | .useReducer r q f e g =>
    let f ← of f
    let e ← of e
    both r q (← useReducer P (.of f) e (← of g))
  | .useMemo r f deps => let f ← of f; here r (← useMemo P f (← of deps))
  | .useCallback r f deps => let f ← of f; here r (← useCallback f (← of deps))
  | .useRef r e => here r (refAt (← useRef (← of e)))
  | .useContext r c => here r (← useContext c)
  | .useId r => here r (.val (.str (.ofUnits (← useId))))
  | .useEffect r _ => here r (← useEffect)
  | .useDeferredValue r a b => let a ← of a; here r (← useDeferredValue a (← of b))
  | .useTransition r => here r (← useTransition)
  | .useOptimistic r e => here r (← useOptimistic (← of e))
  | .useSyncExternalStore r f => here r (← useSyncExternalStore P (← of f))
  | .useMemoCache r n => here r (← useMemoCache 0 n)
  | .read r i => do match ← of (.reg i) with
    | .val .undefined | .val .null => stops
    | d => match refOf d with
      | some n => here r ((← get).refs[n]?.getD (.val .undefined))
      | none => here r (.val .undefined)
  | .write i e => do match refOf (← of (.reg i)) with
    | some n => do
      let d ← of e
      modify fun s => { s with refs := s.refs.set n d }
    | none => stops
  | .set q e => do
    let f ← of (.reg q)
    if P.isFunction f then do let _ ← P.call f [← of e] else stops
  | .call r f es =>
    let f ← of f
    here r (← if P.isFunction f then do P.call f (← es.mapM of) else pure (.val .undefined))
  | .when c body => match ← of c with
    | .val (.bool true) => body.forM (step table args)
    | _ => return ()
partial def page (table : List Func) : Page Own where
  isFunction
    | .val (.obj r) => (r : Nat) < 1000000
    | _ => false
  call f args := do
    let .val (.obj r) := f | stops
    if 1000 ≤ (r : Nat) then
      let some setter := (← get).page.setters.lookup ((r : Nat) - 1000) | stops
      dispatchAction setter (args.head?.getD (.val .undefined))
      return .val .undefined
    let some g := table[(r : Nat) - 10]? | stops
    let s ← get
    if 300 ≤ s.page.calls then stops
    set { s with page := { s.page with calls := s.page.calls + 1 } }
    g.body.forM (step table args)
    value args g.result
end

/-! ## Tests -/

/-- Some functions, and which of them are rendered, one after the other: with which value as their properties, and at which place in the tree. Without a place the function is only called, as no
component. -/
structure Rendered where
  functions : List Func
  contexts : List (Val sorts) := []
  idPrefix : Units := []
  rounds : List (Nat × Val sorts × Option (List (Nat × Nat))) := [(0, .undefined, some [])]
deriving Inhabited

def contextAt (places : List (Nat × Nat)) : TreeContext := places.foldl (fun c p => pushTreeContext c p.1 p.2) {}

def Rendered.says (t : Rendered) : Option String :=
  let P := page t.functions
  let root : Place := { contexts := t.contexts.zipIdx.map fun (v, i) => (i, .val v), idPrefix := t.idPrefix }
  let all : Run (List String) := t.rounds.mapM fun (f, props, places) => do
    let (d, usedId) ← match places with
      | some places => renderWithHooks P { root with treeContext := contextAt places } (functionAt f) (.val props)
      | none => (·, false) <$> P.call (functionAt f) [.val props]
    return s!"{said d} {usedId}"
  (all.run { page := {}, place := root }).map fun (out, s) => " ".intercalate (out ++ s.page.log)

/-! ### As JSON -/

partial def Ex.json : Ex → String
  | .const v => listed ["\"const\"", valText v]
  | .reg i => listed ["\"reg\"", toString i]
  | .arg i => listed ["\"arg\"", toString i]
  | .func k => listed ["\"func\"", toString k]
  | .list es => listed ["\"list\"", listed (es.map Ex.json)]
  | .plus a b => listed ["\"plus\"", a.json, b.json]
  | .less a b => listed ["\"less\"", a.json, b.json]

partial def St.json : St → String
  | .put r e => listed ["\"put\"", toString r, e.json]
  | .useState r q e => listed ["\"useState\"", toString r, toString q, e.json]
  | .useReducer r q f e g => listed ["\"useReducer\"", toString r, toString q, f.json, e.json, g.json]
  | .useMemo r f deps => listed ["\"useMemo\"", toString r, f.json, deps.json]
  | .useCallback r f deps => listed ["\"useCallback\"", toString r, f.json, deps.json]
  | .useRef r e => listed ["\"useRef\"", toString r, e.json]
  | .useContext r c => listed ["\"useContext\"", toString r, toString c]
  | .useId r => listed ["\"useId\"", toString r]
  | .useEffect r which => listed ["\"useEffect\"", toString r, toString which]
  | .useDeferredValue r a b => listed ["\"useDeferredValue\"", toString r, a.json, b.json]
  | .useTransition r => listed ["\"useTransition\"", toString r]
  | .useOptimistic r e => listed ["\"useOptimistic\"", toString r, e.json]
  | .useSyncExternalStore r f => listed ["\"useSyncExternalStore\"", toString r, f.json]
  | .useMemoCache r n => listed ["\"useMemoCache\"", toString r, toString n]
  | .read r i => listed ["\"read\"", toString r, toString i]
  | .write i e => listed ["\"write\"", toString i, e.json]
  | .set q e => listed ["\"set\"", toString q, e.json]
  | .call r f es => listed ["\"call\"", toString r, f.json, listed (es.map Ex.json)]
  | .when c body => listed ["\"when\"", c.json, listed (body.map St.json)]

def placesJson (ps : List (Nat × Nat)) : String := listed (ps.map fun p => listed [toString p.1, toString p.2])

def Rendered.json (t : Rendered) : String := listed [
  listed (t.functions.map fun f => "{\"body\":" ++ listed (f.body.map St.json) ++ ",\"result\":" ++ f.result.json ++ "}"), listed (t.contexts.map valText), quoted t.idPrefix,
  listed (t.rounds.map fun (f, props, places) => listed [toString f, valText props, (places.map placesJson).getD "null"])]

/-! ## A component for each line -/

def num (k : Int) : Ex := .const (.num (.ofRat k))
def str (s : String) : Ex := .const (.str (.ofUnits (s : Units)))
def none_ : Ex := .const .undefined
def one (body : List St) (more : List Func := []) (rounds : List (Nat × Val sorts × Option (List (Nat × Nat))) := [(0, .undefined, some [])]) : Rendered :=
  { functions := ⟨body, .reg 0⟩ :: more, contexts := [.null, .num (.ofRat 5)], idPrefix := "p", rounds }
/-- `v => v + k`, or `() => r + k` for a register -/
def adds (k : Int) : Func := ⟨[], .plus (.arg 0) (num k)⟩
def counts (r : Nat) : Func := ⟨[.put 9 (.plus (.reg 9) (str "!"))], .plus (.reg r) (num 1)⟩
/-- `if (reg < n) set(...)` -/
def upTo (r : Nat) (n : Int) (q : Nat) (e : Ex) : St := .when (.less (.reg r) (num n)) [.set q e]

def byHand : List Rendered := [
  -- line 3284: a state, what it begins with, and where it is set again
  one [.useState 0 1 (num 1)], one [.useState 0 1 none_], one [.useState 0 1 (.func 1)] [⟨[.useId 5], str "made"⟩], one [.useState 0 1 (num 0), upTo 0 3 1 (.plus (.reg 0) (num 1))],
  one [.useState 0 1 (num 0), upTo 0 3 1 (.func 1)] [adds 2], one [.useState 0 1 (num 0), .when (.less (.reg 0) (num 1)) [.set 1 (num 1), .set 1 (.func 1), .set 1 (.func 1)]] [adds 2],
  one [.useState 0 1 (num 0), .useState 2 3 (num 9), upTo 0 2 1 (.func 1), upTo 2 10 3 (num 11)] [adds 1],
  -- line 3354: 25 runs more, and no one behind them
  one [.useState 0 1 (num 0), upTo 0 25 1 (.func 1)] [adds 1], one [.useState 0 1 (num 0), upTo 0 26 1 (.func 1)] [adds 1], one [.useState 0 1 (num 0), .set 1 (num 0)],
  -- line 3307: with a function of the page that makes the next state
  one [.useReducer 0 1 (.func 1) (num 1) none_, upTo 0 9 1 (num 4)] [⟨[], .plus (.arg 0) (.arg 1)⟩], one [.useReducer 0 1 (.func 1) (num 1) (.func 2)] [adds 1, adds 7],
  one [.useReducer 0 1 (.func 1) (.func 2) none_] [adds 1, adds 7], one [.useReducer 0 1 (.func 1) (num 1) (.const .null)] [adds 1],
  -- hooks within the functions that a hook calls: the last one of them gets what was made
  one [.useState 0 1 (.func 1), .useState 2 3 (num 8)] [⟨[.useState 4 5 (num 3)], num 2⟩], one [.useMemo 0 (.func 1) (.list []), .useRef 1 (num 1)] [⟨[.useRef 5 (num 3)], num 2⟩],
  one [.useReducer 0 1 (.func 1) (num 0) none_, upTo 0 1 1 (num 1)] [⟨[.useId 5], .arg 1⟩], one [.useReducer 0 1 (.func 1) (num 0) none_, upTo 0 1 1 (num 1)] [⟨[.useContext 5 1], .arg 1⟩],
  one [.useReducer 0 1 (.func 1) (num 0) none_, upTo 0 2 1 (num 1)] [⟨[.when (.less (.arg 0) (num 1)) [.set 1 (num 5)]], .plus (.arg 0) (.arg 1)⟩],
  -- line 3320: what is kept, for which dependencies
  one [.useState 2 3 (num 0), .useMemo 0 (.func 1) (.list [num 1]), upTo 2 3 3 (.func 2)] [counts 2, adds 1], one [.useState 2 3 (num 0), .useMemo 0 (.func 1) (.list [.reg 2]), upTo 2 3 3 (.func 2)] [counts 2, adds 1],
  one [.useState 2 3 (num 0), .useMemo 0 (.func 1) none_, upTo 2 3 3 (.func 2)] [counts 2, adds 1], one [.useState 2 3 (num 0), .useMemo 0 (.func 1) (.list []), upTo 2 3 3 (.func 2)] [counts 2, adds 1],
  one [.useState 2 3 (num 0), .useMemo 0 (.func 1) (.const .null), upTo 2 3 3 (.func 2)] [counts 2, adds 1],
  one [.useState 2 3 (num 0), .useMemo 0 (.func 1) (.list [.const (.num .nan), .const (.num (.zero true))]), upTo 2 3 3 (.func 2)] [counts 2, adds 1],
  one [.useState 2 3 (.const (.num (.zero true))), .useMemo 0 (.func 1) (.list [.reg 2]), .useRef 4 (num 0), .read 5 4, .write 4 (num 1), .when (.less (.reg 5) (num 1)) [.set 3 (num 0)]] [counts 2],
  one [.useState 2 3 (num 0), .useCallback 0 (.func 1) (.list []), .useCallback 1 (.func 2) (.list [.reg 2]), upTo 2 1 3 (num 1)] [adds 1, adds 2], one [.useCallback 0 (num 3) none_],
  -- line 3460: one object for all runs
  one [.useState 2 3 (num 0), .useRef 0 (.reg 2), .read 1 0, .write 0 (.plus (.reg 1) (str "+")), upTo 2 3 3 (.func 1)] [adds 1],
  -- a setter is a function, too: where a hook calls it, and in the dependencies of another one
  one [.useState 2 3 (num 0), .when (.less (.reg 2) (num 1)) [.set 3 (num 1), .useMemo 0 (.reg 3) (.list [])]], one [.useState 2 3 (num 0), .useRef 4 (num 1), .useMemo 0 (.func 1) (.list [.reg 3, .reg 4, .func 1]), upTo 2 3 3 (.func 2)] [counts 2, adds 1],
  -- line 3454: contexts, and what there is without a hook of its own
  one [.useContext 0 0, .useContext 1 1], one ((List.range 5).map (.useEffect 0)), one [.useDeferredValue 0 (num 1) none_, .useDeferredValue 1 (num 1) (.const .null), .useTransition 2, .useOptimistic 3 (str "a")],
  one [.useSyncExternalStore 0 (.func 1)] [⟨[.useId 1], str "now"⟩], one [.useSyncExternalStore 0 (.const .undefined)], one [.useMemoCache 0 2, .useMemoCache 1 0],
  -- line 3490: ids, which begin again in each run of a component
  one [.useId 0, .useId 1, .useState 2 3 (num 0), upTo 2 2 3 (.func 1), .when (.less (.reg 2) (num 1)) [.useId 4]] [adds 1], one (List.replicate 40 (.useId 0)),
  -- line 3270: nothing is left for the next component, and the setter of the last one does nothing
  one [.useState 0 1 (num 0), .useRef 2 (num 0), .useId 3] [] [(0, .undefined, some []), (0, .undefined, some [(3, 1)]), (0, .null, some [(3, 1), (1, 0), (40, 39)])],
  one [.when (.less (.arg 0) (num 1)) [.useState 0 1 (num 7)], .when (.less (num 1) (.arg 0)) [.set 1 (num 8), .useState 0 2 (num 1), .set 1 (num 9)]] [] [(0, .num (.ofRat 0), some []), (0, .num (.ofRat 2), some [])],
  -- line 3244: hooks outside of a component are an error, and what needs none works
  one [.useContext 0 0] [] [(0, .undefined, some []), (0, .undefined, none)], one [.useState 0 1 (num 0)] [] [(0, .undefined, none)], one [.useRef 0 (num 0)] [] [(0, .undefined, none)],
  one [.useMemo 0 (.func 1) none_] [adds 1] [(0, .undefined, none)], one [.useId 0] [] [(0, .undefined, none)], one [.useDeferredValue 0 (num 0) none_] [] [(0, .undefined, none)],
  one [.useTransition 0] [] [(0, .undefined, none)], one [.useOptimistic 0 (num 0)] [] [(0, .undefined, none)], one [.useEffect 0 0, .useMemoCache 1 1, .useSyncExternalStore 2 (.func 1)] [adds 1] [(0, .undefined, none)],
  -- another number of hooks in the next run: one more is an error, and one less isn't
  one [.useState 0 1 (num 0), .when (.less (num 0) (.reg 0)) [.useRef 2 (num 0)], upTo 0 1 1 (num 1)], one [.useState 0 1 (num 0), .when (.less (.reg 0) (num 1)) [.useRef 2 (num 0)], upTo 0 1 1 (num 1)]]

/-! ## Random components -/

def someConst : Gen Ex := do
  match ← below 8 with
  | 0 => return none_
  | 1 => return .const .null
  | 2 => return .const (.bool (← flag))
  | 3 => return str (← oneOf ["", "a", "b"])
  | 4 => return .const (.num (← oneOf [.nan, .zero true, .ofRat (1/2)]))
  | _ => return num (← below 4)

mutual
partial def someEx (own count depth : Nat) : Gen Ex := do
  match ← below 12 with
  | 0 | 1 | 2 => someConst
  | 3 | 4 | 5 | 6 => return .reg (← below 8)
  | 7 => return .arg (← below 2)
  | 8 => if own + 1 < count then return .func (own + 1 + (← below (count - own - 1))) else someConst
  | 9 => if depth = 0 then someConst else return .list (← listOf 0 2 (someEx own count (depth - 1)))
  | _ => if depth = 0 then someConst else return .plus (← someEx own count (depth - 1)) (← someEx own count (depth - 1))
partial def someDeps (own count : Nat) : Gen Ex := do
  match ← below 5 with
  | 0 => return none_
  | 1 => return .const .null
  | _ => return .list (← listOf 0 3 (someEx own count 0))
/-- A function of the page with a greater number, or now and then something else. -/
partial def someFunc (own count : Nat) : Gen Ex := do
  if own + 1 < count && (← below 8) != 0 then return .func (own + 1 + (← below (count - own - 1))) else someEx own count 0
partial def someSt (own count depth : Nat) : Gen St := do
  let r ← below 8
  let ex := someEx own count 2
  let func := someFunc own count
  match ← below 24 with
  | 0 | 1 | 2 | 3 => return .useState r (8 + (← below 3)) (← ex)
  | 4 | 5 => do
    let init ← if ← flag then pure none_ else func
    return .useReducer r (8 + (← below 3)) (← func) (← ex) init
  | 6 | 7 => return .useMemo r (← func) (← someDeps own count)
  | 8 => return .useCallback r (← func) (← someDeps own count)
  | 9 => return .useRef (11 + (← below 2)) (← ex)
  | 10 => return .useContext r (← below 2)
  | 11 => return .useId r
  | 12 => match ← below 6 with
    | 0 => return .useEffect r (← below 5)
    | 1 => return .useDeferredValue r (← ex) (← ex)
    | 2 => return .useTransition r
    | 3 => return .useOptimistic r (← ex)
    | 4 => return .useSyncExternalStore r (← func)
    | _ => return .useMemoCache r (← below 3)
  | 13 | 14 => return .read r (11 + (← below 2))
  | 15 => return .write (11 + (← below 2)) (← ex)
  | 16 => return .call r (← func) (← listOf 0 2 ex)
  | 17 => return .put r (← ex)
  | 18 => do
    let e ← ex
    return if (← below 4) == 0 then .set (8 + r % 3) e else .put r e
  | _ =>
    -- something that ends after some runs, most of the time
    let more ← if ← flag then pure (Ex.plus (.reg (← below 8)) (num 1)) else someFunc own count
    let set : St := .set (8 + (← below 3)) more
    let body ← if depth = 0 || (← below 3) != 0 then pure [set] else listOf 1 2 (someSt own count (depth - 1))
    return .when (.less (.reg (← below 8)) (num (1 + (← below 4)))) body
end

/-- Whether a statement works with a setter or an object of `useRef` that isn't there: what is there so far is in `known`. Then the component would end with an error of its own. -/
partial def lacks (known : List Nat) : St → Bool
  | .set q _ => !known.contains q
  | .read _ i | .write i _ => !known.contains i
  | .when _ body => body.any (lacks known)
  | _ => false

def given : St → List Nat
  | .useState _ q _ | .useReducer _ q _ _ _ => [q]
  | .useRef r _ => [r]
  | _ => []

def settled (known : List Nat) : List St → List St
  | [] => []
  | s :: ss => if lacks known s then settled known ss else s :: settled (given s ++ known) ss

def someRendered : Gen Rendered := do
  let count := 1 + (← below 5)
  let functions ← (List.range count).mapM fun (k : Nat) => do
    let most ← if (← below 3) == 0 then pure 3 else pure 1
    let body ← if k = 0 then listOf 1 9 (someSt k count 1) else listOf 0 most (someSt k count 0)
    return ⟨if (← below 20) == 0 then body else settled [] body, ← someEx k count 2⟩
  let rounds ← listOf 1 3 do
    let f ← if (← below 4) == 0 then below count else pure 0
    let props ← oneOf [.undefined, .null, .num (.ofRat 1), .num (.ofRat 3)]
    let places ← listOf 0 4 do let total := 1 + (← below (2 ^ (1 + (← below 12)))); return (total, ← below total)
    return (f, props, if (← below 30) == 0 then none else some places)
  return { functions, contexts := [.null, .num (.ofRat 2)], idPrefix := ← oneOf ["", "a", ":", "é"], rounds }

/-! ## The comparison -/

/-- Has React render the components by hand and `count` random ones, and says how many of them do the same here. -/
def check (folder script : String) (count seed : Nat) : IO UInt32 := do
  let components := ((List.range count).mapM fun _ => someRendered : Gen (List Rendered)).run (UInt64.ofNat (2 * seed + 1)) |>.1
  let all := (byHand ++ components).map fun t => (t.json, t.says)
  let node ← IO.Process.spawn { cmd := "node", args := #[script, folder], stdin := .piped, stdout := .piped }
  let (input, node) ← node.takeStdin
  let output ← IO.asTask node.stdout.readToEnd
  input.putStr ("\n".intercalate (all.map (·.1)) ++ "\n")
  input.flush
  drop input
  let text ← IO.ofExcept (← IO.wait output)
  let code ← node.wait
  let lines := text.splitOn "\n"
  if code != 0 || lines.head? != some ReactDom.Try.server then IO.eprintln s!"React's file in {folder} isn't the one of 19.3.1"; return 2
  let mut (said, threw, silent) := (0, 0, 0)
  let mut errors : List (String × Nat) := []
  let mut wrong := []
  for (((call, says), got), i) in (all.zip lines.tail).zipIdx do
    match says with
    | some s => said := said + 1; if s != got then wrong := (call, s, got) :: wrong
    | none =>
      let got := if got.startsWith "throws" then got else "silent"
      errors := match errors.lookup got with | some n => errors.map fun e => if e.1 == got then (got, n + 1) else e | none => (got, 1) :: errors
      if got.startsWith "throws" then threw := threw + 1 else silent := silent + 1
      -- of a component by hand something has to be said
      if got == "silent" && i < byHand.length then wrong := (call, "nothing", got) :: wrong
  for (reason, n) in errors.mergeSort fun a b => b.2 ≤ a.2 do IO.println s!"{n} {reason}"
  for (call, s, got) in (wrong.mergeSort fun a b => a.1.length ≤ b.1.length).take 5 do
    IO.println s!"{call}\n  React: {got}\n  here:  {s}"
  IO.println s!"{said - wrong.length} of {said} do the same. React throws an error for {threw}, and nothing is said of {silent}"
  return if wrong.isEmpty && lines.length == all.length + 2 then 0 else 1
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

end ReactDom.Hooks.Try
