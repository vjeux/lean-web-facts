import Facts.Lacking
import Facts.Pages.Copies
import Std.Data.HashMap

/-!
# Finding a certificate

Makes the list of states that `Watch.verify` checks, with the cases of each event. Nothing here is trusted (spec 030 FR13).

The list begins with the first state, and each event is tried in each state of it. Where a run would have to know more, it gets a term for that, or it goes on twice, once with each
answer (`Facts.Lacking`). When the page waits again, the event leads to a state of the list, or to one that joins it. Some states are the same but for their Numbers and Strings.
When one of these has had more than `limit` values, it becomes an unknown, "the count is some Number", and the search begins again with that. So the list comes to an end although a
page counts its clicks.
-/

namespace Facts.Certify

open Ecma Ecma.Machine EcmaEngine

variable {p : EcmaEngine.Profile} {W : Watch p}

/-! ## Loops

A click can lead into a loop that goes round as often as the visitor has clicked, or that never ends. Then the place where a round begins is a state, too (`Watch.Next.runs`). Which
loops need that is found by trying: one with a question in more than one of its rounds, when there are more questions than there can be, and one that goes round very often. -/

/-- A loop: the algorithm that it is in, the step that each round begins with, and the node of the script's text that it belongs to, where there is one. -/
structure Loop where
  alg : AlgId
  pc : Nat
  node : Nat
deriving DecidableEq, Repr

/-- The loops of each of the two scripts whose rounds begin with a state. -/
structure Loops where
  one : List Loop := []
  two : List Loop := []
  /-- Whether a loop that asks nothing is left to itself. -/
  isPatient : Bool := false
deriving DecidableEq, Repr

/-- The node of the text that the innermost activations work on, as a number. For a loop of the script it is a part of the loop, and for one of a built-in function the call. -/
def nodeOf {S : Sorts} : List (Frame S) → Nat
  | [] => 0
  | .alg _ _ L _ :: fs => match L.toList.findSome? fun
      | .node _ (.node id ..) => some (id + 1)
      | _ => none with
    | some n => n
    | none => nodeOf fs
  | _ :: fs => nodeOf fs

/-- Whether a round of one of these loops begins here. -/
def isRound {S : Sorts} : List Loop → List (Frame S) → Bool
  | [], _ => false
  | ls, fs@(.alg id pc _ _ :: _) => ls.any fun l => Nat.beq l.pc pc && Nat.beq l.alg id && Nat.beq l.node (nodeOf fs)
  | _, _ => false

/-- The loops in the code of an algorithm: where a round begins, and where the code goes back to that. -/
def loopsIn (P : Machine.Program) (alg : AlgId) : List (Nat × Nat) := match P.def? alg with
  | some (.proc q) => q.code.toList.zipIdx.filterMap fun (l, i) => match l.instr with
    | .loop back => some (i - back, i)
    | _ => none
  | _ => []

/-- A loop that a run is in: how many activations there are down from that of the loop, where its code goes back, and how many rounds have begun. -/
structure Going where
  loop : Loop
  depth : Nat
  last : Nat
  rounds : Nat

/-- The loops that a run is in where it stops, or after so many steps, the innermost one first. -/
def goingOf {M : Model} {H : HostOps M} (K : Knowledge M.toSorts) (ss : List (Summary M)) (P : Machine.Program) :
    (budget : Nat) → (code : Std.HashMap Nat (List (Nat × Nat))) → List Going → Config M H → List Going
  | 0, _, gs, _ => gs
  | budget + 1, code, gs, c =>
    let (gs, code) := match c.frames with
      | .alg id pc _ _ :: _ =>
        let (here, code) := match code[id]? with
          | some here => (here, code)
          | none => let here := loopsIn P id; (here, code.insert id here)
        let depth := c.frames.length
        -- without those that it has left
        let gs := gs.dropWhile fun g => depth < g.depth || (depth == g.depth && (!Nat.beq g.loop.alg id || pc < g.loop.pc || g.last < pc))
        match here.find? (·.1 == pc), gs with
        | none, _ => (gs, code)
        | some (_, last), g :: gs =>
          if g.depth == depth && g.loop.pc == pc then ({ g with rounds := g.rounds + 1 } :: gs, code) else (⟨⟨id, pc, nodeOf c.frames⟩, depth, last, 1⟩ :: g :: gs, code)
        | some (_, last), [] => ([⟨⟨id, pc, nodeOf c.frames⟩, depth, last, 1⟩], code)
      | _ => (gs, code)
    match K.call ss P c with
    | some c => goingOf K ss P budget code gs c
    | none => match K.step P H c with
      | .next c => goingOf K ss P budget code gs c
      | _ => gs

/-- The loop that there are too many questions in: the one with a question in the most of its rounds, if these are two at least, and of several the outermost one. `asked` are the loops that
a run was in at each of its questions. -/
def loopOf (asked : List (List Going)) : Option Loop :=
  let each := asked.flatMap List.reverse
  let rounds := fun (g : Going) => ((each.filter fun h => decide (h.loop = g.loop) && h.depth == g.depth).map (·.rounds)).eraseDups.length
  let most := (each.map rounds).foldl max 0
  if most < 2 then none else (each.filter fun g => rounds g == most).foldl (fun best g => match best with
    | some b => if g.depth < b.depth then some g else best
    | none => some g) none |>.map (·.loop)

/-- Why there is no certificate. -/
inductive Failure where
  /-- The two scripts show different things, when the unknowns can be anything. -/
  | different (what : String)
  /-- The search doesn't know how to go on. -/
  | stopped (why : String)
  /-- A loop of either script goes on and on, with a question in each round or without one. -/
  | goesOn (one two : Loop)
  /-- A loop goes on and on in one of the scripts alone. -/
  | goesOnAlone
deriving Inhabited

/-- How many steps a run can have until somebody looks at how often its loops have gone round. Where a loop is left to itself, the run can have 20 times as many. -/
def patience : Nat := 1000000

/-- The outermost loop that has gone round very often. -/
def longLoopOf (going : List Going) : Option Loop := (going.reverse.find? fun g => decide (1000 < g.rounds)).map (·.loop)

/-! ## One event -/

/-- Where a run stops: where the page waits again, where a round of a loop begins, where it has had `patience` steps, or where something would have to be known. `n` is how many steps there
were until then. -/
inductive Halt (W : Watch p) (K : Knowledge sorts) (agent : Ref) where
  | waits (c : W.Small K agent)
  | round (n : Nat) (c : W.Small K agent)
  | long (n : Nat) (c : W.Small K agent)
  | lacks (n : Nat) (c : W.Small K agent) (op : Op) (args : List (Val sorts))
  | fails (why : String)

def describe : Stop → String
  | .unsupported what => s!"no answer from {Name.toString what}"
  | .stuck alg _ why => s!"{Name.toString alg}: {Name.toString why}"
  | .assertionFailed alg _ => s!"a wrong assertion in {Name.toString alg}"
  | .limit which => s!"a limit: {Name.toString which}"
  | .invalidChoice => "a choice that isn't allowed"

/-- The step that comes next, and what called it. -/
def whereIs {S : Sorts} (fs : List (Frame S)) : String :=
  let steps := (fs.take 4).map fun
    | .alg id pc _ _ => s!"{Name.toString id}:{pc}"
    | .resumed .. => "…"
  s!"at {" < ".intercalate steps}"

/-- The same for any model and any host. They are arguments of this function, so what they can do is made once for a run, and not for every step. `n` is how many steps there were. -/
def haltOf {M : Model} {H : HostOps M} {α : Type} (K : Knowledge M.toSorts) (ss : List (Summary M)) (P : Machine.Program) (loops : List Loop) (waits : Config M H → α)
    (round long : Nat → Config M H → α) (lacks : Nat → Config M H → Op → List (Value M) → α) (fails : String → α) : (budget n : Nat) → Config M H → α
  | 0, _, _ => fails "too many steps"
  | budget + 1, n, c => match !Nat.beq n 0 && isRound loops c.frames, Nat.beq n patience with
    | true, _ => round n c
    | false, true => long n c
    | false, false => match K.call ss P c with
      | some c => haltOf K ss P loops waits round long lacks fails budget (n + 1) c
      | none => match K.lacksToCall ss P c with
        | some (op, args) => lacks n c op args
        | none => match K.step P H c with
          | .next c => haltOf K ss P loops waits round long lacks fails budget (n + 1) c
          -- The configuration that comes back is where the run is. Nobody has the one from before then, so its store is changed in place.
          | .needs c _ => waits c
          | .done _ _ => fails "the page ends"
          | .stop why c => match K.lacksToStep P c with
            | some (op, args) => lacks n c op args
            | none => fails s!"{describe why} {whereIs c.frames}"

def runUntil {K : Knowledge sorts} {agent : Ref} (loops : List Loop) (budget n : Nat) (c : W.Small K agent) : Halt W K agent :=
  haltOf (M := Page.M p) K Summary.all W.page.P loops .waits .round .long .lacks .fails budget n c

/-- A run where an event has just happened in a state, or from a state on the way, where none happens. -/
def begun (K : Knowledge sorts) (a : W.State) : Option W.Event → Option (W.Small K a.agent)
  | some x => match Knowledge.step (M := Page.M p) K W.page.P (W.host K a.agent) (a.small K) with
    | .needs _ f => f x
    | _ => none
  | none => some (a.small K)

/-- All that can happen in a state. -/
def happening (K : Knowledge sorts) (a : W.State) : List W.Event :=
  match Knowledge.calls (M := Page.M p) K W.page.P (a.small K) with
  | some (alg, args, σ) => W.events alg args σ a.host
  | none => []

/-- Whether the page waits in a state. -/
def isWaiting (K : Knowledge sorts) (a : W.State) : Bool := match Knowledge.step (M := Page.M p) K W.page.P (W.host K a.agent) (a.small K) with
  | .needs _ _ => true
  | _ => false

/-- The same run, for which something else is known. -/
def knowing {K : Knowledge sorts} {agent : Ref} (K' : Knowledge sorts) (c : W.Small K agent) : W.Small K' agent := ⟨c.frames, c.context, c.agent, c.store, c.host, c.steps⟩

/-- Copies of the two scripts' states, and what is in both. -/
structure Two (W : Watch p) where
  one : Copy W
  two : Copy W
  content : Content

def isString (K : Knowledge sorts) (r : Ref) : Bool := match K.shape r with
  | some (.string _) => true
  | _ => false

/-- What the search goes by: how the host's state is copied, what all states have in common, and how many steps a run can have. -/
structure Setting (W : Watch p) where
  copies : Copies W
  ground : Exact.Ground
  inPage : ground.Place
  budget : Nat

/-- The ground of a page is what there is when its script begins. -/
def settingOf (C : Copies W) (budget : Nat) (c : W.Conf) : Option (Setting W) := do
  let g ← groundOf c.store (rootsOf C (ofConf C c))
  return { copies := C, budget, ground := g.ground, inPage := g.inPage }

/-- `here` says where the ground is in both states. -/
def Setting.two (S : Setting W) (here : S.ground.Place) (K : Knowledge sorts) (a b : W.State) : Two W :=
  let one := copy S.copies here a
  let two := copy S.copies here b
  { one, two, content := (({} : Content).addCopy S.copies S.ground (isString K) one).addCopy S.copies S.ground (isString K) two }

/-- Where a script comes to: the state, what it has logged on the way, how far that is, and whether the page waits there. -/
structure Came (W : Watch p) where
  state : W.State
  said : List (Said sorts)
  far : Watch.Far
  waits : Bool

/-- Where both scripts come to in one case, how far that is for either, and what is known there. -/
structure Leaf (W : Watch p) where
  two : Two W
  farOne : Watch.Far
  farTwo : Watch.Far
  known : Knowledge sorts

/-- A run from where an event has just happened in a state, on its own, while others go on. -/
def runFrom (S : Setting W) (loops : List Loop) (K : Knowledge sorts) (a : W.State) (x : Option W.Event) : Task (Option (Halt W K a.agent)) :=
  Task.spawn fun _ => (begun K a x).map (runUntil loops S.budget 0)

/-- How a loop goes on that a run from a state is in. -/
def goingFrom (budget : Nat) (K : Knowledge sorts) (a : W.State) (x : Option W.Event) : List Going := match begun K a x with
  | some c => goingOf (M := Page.M p) K Summary.all W.page.P budget {} [] c
  | none => []

/-- There are too many questions after an event in the states `a` and `b` of the two scripts. `asked` is what was known at each of them. Both go through their loops side by side, so the
loop of the second script is the one that it is in when it knows as much. -/
def tooMany (S : Setting W) (a b : W.State) (x : Option W.Event) (asked : List (Knowledge sorts)) : Failure :=
  match loopOf (asked.map fun K => goingFrom S.budget K a x), loopOf (asked.map fun K => goingFrom S.budget K b x) with
  | some l, some l' => .goesOn l l'
  | _, _ => .stopped "too many questions"

/-- The cases of an event in the states `a` and `b` of the two scripts, with the states that it leads to and what is known there. `first` is where the first script came to, when it is
the second one's turn. `n` is the number of the next term, and `depth` how many more questions there can be. `asked` is what was known at each question until now, the last one first. With an
answer both scripts begin again, since what they made before it can look another way with it: where the answer says that a count is 3, its text is "3". The check goes the same way, with all
answers from the beginning. `second` is a run of the second script that began together with the first one. It counts when the first one comes to its end with what is known at the beginning. -/
partial def casesOf (S : Setting W) (L : Loops) (a b : W.State) (x : Option W.Event) (K : Knowledge sorts) (n depth : Nat) (asked : List (Knowledge sorts)) (first : Option (Came W))
    (second : Option (Task (Option (Halt W K b.agent)))) {agent : Ref} (run : Halt W K agent) : Except Failure (Cases sorts (Leaf W)) := do
  let came (c : Came W) : Except Failure (Cases sorts (Leaf W)) := match first with
    | none => do
      let some run := (second.getD (runFrom S L.two K b x)).get | throw (.stopped "the second script doesn't wait")
      casesOf S L a b x K n depth asked (some c) none run
    | some c' => do
      if c'.waits ≠ c.waits then throw (.stopped "one script goes round a loop where the other one doesn't")
      if c'.said ≠ c.said then throw (.different "log")
      return .leaf { two := S.two S.ground.itself K c'.state c.state, farOne := c'.far, farTwo := c.far, known := K }
  match run with
  | .fails why => throw (.stopped why)
  | .waits w => came { state := ofSmall w, said := W.said w.host, far := .toWait S.budget, waits := true }
  | .long steps c =>
    match L.isPatient, longLoopOf (goingFrom patience K a x), longLoopOf (goingFrom patience K b x) with
    | false, some l, some l' => throw (.goesOn l l')
    | false, some _, none | false, none, some _ => throw .goesOnAlone
    -- one step more, and nobody looks at it again
    | _, _, _ => casesOf S L a b x K n depth asked first second (runUntil (if first.isNone then L.one else L.two) (if L.isPatient then 20 * patience else S.budget) (steps + 1) c)
  | .round steps w => came { state := ofSmall w, said := W.said w.host, far := .steps steps, waits := false }
  | .lacks steps c op args =>
    let some shapes := Knowledge.shapesOf (M := Page.M p) K args | throw (.stopped "something is unknown that nothing is known of")
    if op.asks shapes then
      let asked := K :: asked
      if depth = 0 then throw (tooMany S a b x asked)
      let branch := fun (answer : Bool) => do
        let K' := Knowledge.assume (M := Page.M p) K op args answer
        let some c := begun K' a x | throw (.stopped "the first script doesn't wait")
        let second := runFrom S L.two K' b x
        casesOf S L a b x K' n (depth - 1) asked none (some second) (runUntil L.one S.budget 0 c)
      return .ask op args (← branch true) (← branch false)
    else match Knowledge.shapeOfTerm (M := Page.M p) K op args with
      | none => throw (.stopped s!"nothing is known of {repr op}")
      | some shape =>
        let t : Term sorts := ⟨termBase + n, op, args, shape⟩
        let K' := Knowledge.also (M := Page.M p) K t
        return .term t (← casesOf S L a b x K' (n + 1) depth asked first none (runUntil (if first.isNone then L.one else L.two) S.budget steps (knowing K' c)))

/-! ## States with unknowns -/

/-- How an unknown is computed of another one, by the place of that in `Unknown.each`: it is the Number of an integer, or an integer that is always as much more. -/
inductive Rule where
  | number (of : Nat)
  | more (of : Nat) (difference : Int)
deriving DecidableEq

/-- An unknown of a state: its shape, and how it is computed, if it is. -/
structure Each where
  shape : Shape
  rule : Option Rule := none
deriving DecidableEq

/-- What is unknown in states that are the same but for their Numbers, Strings and integers: the places of these, each with the number of its unknown, and the unknowns. One that is computed
comes after the one that it is computed of. -/
structure Unknown where
  places : Std.HashMap Nat Nat := {}
  each : Array Each := #[]

/-- What stands for the unknown with a number. -/
def Each.val (e : Each) (n : Nat) : Val sorts := match e.shape.isMarked with
  | true => mark (base + n)
  | false => .sym (base + n)

/-- A state of the list. Its unknowns have the numbers from `base` on. -/
structure Draft (W : Watch p) where
  each : Array Each
  one : W.State
  two : W.State
  content : Content

/-- Whether two of them are the same. -/
def Draft.isSame (d e : Draft W) : Bool :=
  d.content.rest == e.content.rest && decide (d.each = e.each) && decide (d.content.scalars = e.content.scalars) && decide (d.content.fixed = e.content.fixed)

/-- The unknowns as the check wants them. -/
def givenOf (each : Array Each) : Given sorts :=
  let all := each.toList.zipIdx
  let val (n : Nat) : Val sorts := (each[n]?.map (·.val n)).getD .undefined
  { free := all.filterMap fun (e, n) => if e.rule.isNone then some (base + n, e.shape) else none
    terms := all.filterMap fun (e, n) => e.rule.map fun
      | .number m => ⟨base + n, .toNumber, [val m], e.shape⟩
      | .more m c => ⟨base + n, .sum, [val m, .math (.int c)], e.shape⟩ }

def Draft.unknowns (d : Draft W) : Given sorts := givenOf d.each

/-- A state of the list from one that the page comes to. -/
def draft (C : Copies W) (ground : Exact.Ground) (u : Unknown) (t : Two W) : Draft W :=
  let g := fun i => u.places[i]?.bind fun n => u.each[n]?.map (·.val n)
  if u.places.isEmpty then { each := #[], one := t.one.state, two := t.two.state, content := t.content } else
    let (one, n) := (putCopy g C ground t.one).run 0
    let (two, _) := (putCopy g C ground t.two).run n
    { each := u.each, one := one.state, two := two.state, content := { t.content with scalars := t.content.scalars.mapIdx fun i v => (g i).getD v } }

/-- Whether two states are the same but for their Numbers, Strings and integers. -/
def alike (a b : Content) : Bool := a.rest == b.rest && a.scalars.size == b.scalars.size && decide (a.fixed = b.fixed)

/-- What the unknowns of a state of the list are in another state, if that one is the same. -/
def Draft.values (d : Draft W) (K : Knowledge sorts) (s : Content) : Option Values := do
  guard (alike d.content s)
  let mut found : Array (Option (Val sorts)) := .replicate d.each.size none
  for i in [0:s.scalars.size] do
    let v := d.content.scalars[i]!
    let w := s.scalars[i]!
    match unknownNumber? v with
    | some r => match found[r - base]? with
      | some none => found := found.set! (r - base) (some w)
      | some (some w') => guard (decide (w = w'))
      | none => failure
    | none => guard (decide (v = w))
  let values ← found.toList.mapM id
  guard (Given.fitsHere (M := Page.M p) d.unknowns K values)
  return values

/-- The Numbers up to here are all integers that follow on each other. -/
def farthest : Int := 9007199254740992

/-- The least integer that something can be, when it is less than it was: one of some that often are the least. -/
def lessThanBefore (bounds : List Int) : Option Int → Option Int → Option Int
  | some a, some c => if a ≤ c then some a else bounds.find? (· ≤ c)
  | _, _ => none

def moreThanBefore (bounds : List Int) : Option Int → Option Int → Option Int
  | some b, some d => if d ≤ b then some b else bounds.find? (d ≤ ·)
  | _, _ => none

/-- One shape for what has either, and a wider one than both when a String gets longer, or an integer greater or less than it was. Up to 2^31 - 1 is what Web IDL calls a `long`, such as the
number of a timer. -/
def shapeOfBoth : Shape → Shape → Shape
  | .string n, .string m => if m ≤ n then .string n else .string (max (2 * n) m)
  | .whole a b, .whole c d => .whole (lessThanBefore [-farthest] a c) (moreThanBefore [farthest] b d)
  | .integer a b, .integer c d => .integer (lessThanBefore [1, 0, -2147483648] a c) (moreThanBefore [2147483647] b d)
  | .whole _ _, .number => .number
  | s, _ => s

/-- The shape of a value. Of an integer the answers say more. With a Number that counts they would say how far it is by now, and so there would be a wider shape in each round. -/
def shapeNow (K : Knowledge sorts) (v : Val sorts) : Option Shape :=
  match Knowledge.shapeOf (M := Page.M p) K v, Knowledge.span (M := Page.M p) K v with
  | some (.integer _ _), some (a, b) => some (.integer a b)
  | s, _ => s

/-- Whether a value is what a rule gives for another one, as far as it is known. -/
def Rule.gives (K : Knowledge sorts) (v w : Val sorts) : Rule → Bool
  | .number _ => Knowledge.gives (M := Page.M p) K .toNumber [v] w
  | .more _ c => Knowledge.gives (M := Page.M p) K .sum [v, .math (.int c)] w

/-- Places that had the same value in each state: the unknown that they were, if they were one, and their values, those of the new state last. -/
structure Group where
  old : Option Nat
  values : List (Val sorts)
deriving DecidableEq

def Group.isInteger (g : Group) : Bool := g.values.all fun
  | .math (.int _) => true
  | .real x => (marked x).isSome
  | _ => false

/-- How a group is computed of another one, if it is. Of two that were unknowns before it is the rule that they had. Of two new ones it has to have been so in each state until now. -/
def ruleOf (p : EcmaEngine.Profile) (K : Knowledge sorts) (each : Array Each) (g h : Group) (n : Nat) : Option Rule := do
  let v ← h.values.getLast?
  let w ← g.values.getLast?
  guard h.isInteger
  let rule ← match g.old, h.old with
    | some i, some j => match (← each[i]?).rule with
      | some (.number m) => if m = j then some (.number n) else none
      | some (.more m c) => if m = j then some (.more n c) else none
      | none => none
    | none, none =>
      let rule ← match g.isInteger, h.values.head?, g.values.head? with
        | true, some (.math (.int a)), some (.math (.int b)) => some (.more n (b - a))
        | true, _, _ => none
        | false, _, _ => some (.number n)
      guard ((h.values.dropLast.zip g.values.dropLast).all fun (v, w) => rule.gives (p := p) Knowledge.nothing v w)
      some rule
    | _, _ => none
  guard (rule.gives (p := p) K v w)
  return rule

/-- Some of the states that are alike but for their Numbers, Strings and integers: those with these values, where there is one, and what is unknown in them. -/
structure Class where
  known : Array (Option (Val sorts)) := #[]
  unknown : Unknown := {}

def Class.has (c : Class) (s : Content) : Bool := c.known.size == s.scalars.size && (c.known.zip s.scalars).all fun (k, v) => k.all fun k => decide (k = v)

/-- Whether every state of a class is in another one. -/
def Class.isIn (c d : Class) : Bool := c.known.size == d.known.size && (c.known.zip d.known).all fun (k, l) => l.isNone || decide (k = l)

/-- What has to be unknown beside, when a state comes that is none of the list: what has an unknown in it, and what had more than `limit` values until now. Two places have the same
unknown when their values were always the same, and one is computed of the other when it always was (`Rule`). `none` when nothing has to be.

What is known of an unknown comes from the states of its class. With `isApart` these have the same values as the new one in all places that have only a few. So a count that began when a flag
was set is at least 1 where the flag is set, and isn't thought to be 0 there. -/
def Unknown.wider (u : Unknown) (isApart : Bool) (limit : Nat) (list : List Content) (K : Knowledge sorts) (s : Content) : Option Class := do
  let list := list.filter (alike s)
  let isUnknown (v : Val sorts) : Bool := (unknownNumber? v).isSome
  let isOpen (i : Nat) (v : Val sorts) : Bool := u.places.contains i || isUnknown v ||
    (list.any (fun c => decide (c.scalars[i]! ≠ v)) && (v :: list.map fun c => c.scalars[i]!).eraseDups.length > limit)
  let few : List (Nat × Val sorts) := if isApart then (s.scalars.toList.zipIdx.map fun (v, i) => (i, v)).filter fun (i, v) => !isOpen i v else []
  let list := list.filter fun c => few.all fun (i, v) => decide (c.scalars[i]! = v)
  let mut groups : Array Group := #[]
  let mut places : Std.HashMap Nat Nat := {}
  for i in [0:s.scalars.size] do
    let v := s.scalars[i]!
    let group ← match u.places[i]? with
      | some n => pure (some ⟨some n, [v]⟩)
      | none =>
        if isUnknown v || list.any fun c => decide (c.scalars[i]! ≠ v) then
          let values := (list.map fun c => c.scalars[i]!) ++ [v]
          if isUnknown v || values.eraseDups.length > limit then pure (some ⟨none, values⟩) else pure none
        else pure none
    if let some group := group then
      match groups.findIdx? fun g => decide (g = group) with
      | some n => places := places.insert i n
      | none =>
        places := places.insert i groups.size
        groups := groups.push group
  -- first those that are free, then the integers that are always as much more than one of these, and then the Numbers of integers
  let mut rules : Array (Option Rule) := #[]
  for g in groups, i in [0:groups.size] do
    let of := (List.range groups.size).findSome? fun j => do
      guard (if g.isInteger then j < i && (rules[j]?.join).isNone else j ≠ i)
      ruleOf p K u.each g (← groups[j]?) j
    rules := rules.push of
  let rank (i : Nat) : Nat := match rules[i]?.join with
    | none => 0
    | some (.more ..) => 1
    | some (.number _) => 2
  let order := [0, 1, 2].flatMap fun r => (List.range groups.size).filter fun i => rank i == r
  let place (i : Nat) : Nat := (order.idxOf? i).getD 0
  let mut each : Array Each := #[]
  for i in order do
    let g ← groups[i]?
    let e ← match rules[i]?.join with
      | none => do
        let shapes ← g.values.mapM (shapeNow (p := p) K)
        let shape ← match g.old with
          | some n => (u.each[n]?).map (·.shape)
          | none => shapes.head?
        pure { shape := shapes.foldl shapeOfBoth shape }
      | some (.number j) => do
        let e ← each[place j]?
        pure { shape := ← Op.toNumber.shape [e.shape], rule := some (.number (place j)) }
      | some (.more j c) => do
        let e ← each[place j]?
        pure { shape := ← Op.sum.shape [e.shape, .integer (some c) (some c)], rule := some (.more (place j) c) }
    each := each.push e
  if places.size = u.places.size && decide (each = u.each) then none
  else some { known := s.scalars.mapIdx fun i v => if isApart && !places.contains i then some v else none, unknown := { places := places.map fun _ n => place n, each } }

/-! ## The list of states -/

/-- Why a list isn't complete yet. -/
inductive Gap where
  | failed (why : Failure)
  /-- More has to be unknown in some of the states that are alike but for their Numbers, Strings and integers. -/
  | wider (rest : UInt64) (c : Class)

def mapCases {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) : Cases sorts α → m (Cases sorts β)
  | .leaf a => return .leaf (← f a)
  | .term t rest => return .term t (← mapCases f rest)
  | .ask op args yes no => return .ask op args (← mapCases f yes) (← mapCases f no)

/-- What is unknown, for each kind of states that are alike. -/
abbrev Opened := Std.HashMap UInt64 (List Class)

def Opened.unknownIn (opened : Opened) (s : Content) : Unknown := (((opened.getD s.rest []).find? (·.has s)).map (·.unknown)).getD {}

/-- How the search for a certificate goes: whether classes of states are kept apart, and how many values are few. -/
structure Way where
  isApart : Bool
  limit : Nat

/-- Where the page is when it comes to a state: one of the list, or a new one at its end. -/
def settle (C : Copies W) (ground : Exact.Ground) (opened : Opened) (way : Way) : Leaf W → StateT (Array (Draft W)) (Except Gap) Watch.Turn := fun ⟨t, farOne, farTwo, K⟩ => do
  let list ← get
  let turn := fun next values => { farOne, farTwo, next, tableOne := t.one.table, tableTwo := t.two.table, values : Watch.Turn }
  for d in list, i in [0:list.size] do
    if let some values := d.values K t.content then return turn i values
  let u := opened.unknownIn t.content
  if let some c := u.wider (p := p) way.isApart way.limit (list.toList.map (·.content)) K t.content then throw (.wider t.content.rest c)
  let d := draft C ground u t
  let some values := d.values K t.content | throw (.failed (.stopped "a state that isn't itself"))
  set (list.push d)
  return turn list.size values

/-- How many questions there can be after one event, or in one round of a loop that begins with a state. -/
def mostQuestions : Nat := 8

/-- What comes next in a state of the list, and where it leads: each event, or the run itself where the page is on its way. Nothing of that depends on the other states, so it is done once
for each. -/
inductive Tried (W : Watch p) where
  | waits (events : List (W.Event × Cases sorts (Leaf W)))
  | runs (cases : Cases sorts (Leaf W))

def tryAll (S : Setting W) (L : Loops) (d : Draft W) : Except Failure (Tried W) := do
  let K := Watch.knownIn p d.unknowns
  let one := fun (x : Option W.Event) =>
    let second := runFrom S L.two K d.two x
    match begun K d.one x with
    | some c => casesOf S L d.one d.two x K 0 mostQuestions [] none (some second) (runUntil L.one S.budget 0 c)
    | none => throw (.stopped "the first script doesn't wait")
  if !isWaiting K d.one then return .runs (← one none)
  match W.sight K d.one.store d.one.host, W.sight K d.two.store d.two.host with
  | some s, some s' => if s ≠ s' then throw (.different "document")
  | _, _ => throw (.stopped "nobody knows what one sees")
  let first := happening K d.one
  let second := happening K d.two
  unless first.all second.contains && second.all first.contains do throw (.different "choice of what can happen")
  let tried := first.map fun x => (x, Task.spawn fun _ => one (some x))
  return .waits (← tried.mapM fun (x, cases) => return (x, ← cases.get))

/-- What was tried until now, or is being tried, each with the loops whose rounds began with a state. -/
abbrev Cache (W : Watch p) := Array (Loops × Draft W × Task (Except Failure (Tried W)))

/-- Begins to try some states, those that nobody has tried yet, side by side. -/
def begins (S : Setting W) (L : Loops) (ds : List (Draft W)) : StateM (Cache W) Unit := do
  for d in ds do
    unless (← get).any fun e => decide (L = e.1) && d.isSame e.2.1 do modify (·.push (L, d, Task.spawn fun _ => tryAll S L d))

def lifted {ε σ α : Type} : Except ε α → ExceptT ε (StateM σ) α
  | .ok a => return a
  | .error e => throw e

/-- All states that the page comes to from the first one, if there are `most` at most, and the cases of what comes next in each. What was tried before is kept. -/
def close (S : Setting W) (L : Loops) (way : Way) (most : Nat) (opened : Opened) (t : Two W) : ExceptT Gap (StateM (Cache W)) W.Certificate := do
  let first := draft S.copies S.ground (opened.unknownIn t.content) t
  let some values := first.values Knowledge.nothing t.content | throw (.failed (.stopped "a first state that isn't itself"))
  let mut list := #[first]
  let mut places : Array W.Place := #[]
  for i in [0:most] do
    let some d := list[i]? | break
    begins S L (list.toList.drop i |>.take (most - i))
    let tried := (((← get).find? fun e => decide (L = e.1) && d.isSame e.2.1).map fun e => e.2.2.get).getD (tryAll S L d)
    let settled := fun cases list => (mapCases (settle S.copies S.ground opened way) cases).run list
    let next ← match ← lifted (tried.mapError .failed) with
      | .runs cases => do
        let (cases, list') ← lifted (settled cases list)
        list := list'
        pure (.runs cases)
      | .waits each => do
        let mut events := []
        for (x, cases) in each do
          let (cases, list') ← lifted (settled cases list)
          list := list'
          events := events ++ [(x, cases)]
        pure (.waits events)
    places := places.push { unknowns := d.unknowns, one := d.one, two := d.two, next }
  if places.size < list.size then throw (.failed (.stopped s!"more than {most} states"))
  return { places, first := 0, tableOne := t.one.table, tableTwo := t.two.table, values }

/-- The same, with as much unknown as it takes. -/
def closeWith (S : Setting W) (L : Loops) (way : Way) (most : Nat) (t : Two W) : (rounds : Nat) → Opened → ExceptT Failure (StateM (Cache W)) W.Certificate
  | 0, _ => throw (.stopped "there is always more that has to be unknown")
  | n + 1, opened => do
    match ← (close S L way most opened t).run with
    | .ok cert => return cert
    | .error (.failed why) => throw why
    | .error (.wider rest c) => closeWith S L way most t n (opened.insert rest (c :: (opened.getD rest []).filter fun d => !d.isIn c))

/-- The same, where the rounds of a loop begin with a state when it has too many questions, for `n` loops of a script at most. At first each state is a place where the page waits. -/
def closeLoops (S : Setting W) (way : Way) (most : Nat) (t : Two W) : (n : Nat) → Loops → ExceptT Failure (StateM (Cache W)) W.Certificate
  | 0, _ => throw (.stopped "a loop goes on and on")
  | n + 1, L => do
    let found : Except Failure W.Certificate ← ExceptT.lift (closeWith S L way most t 32 {}).run
    -- a loop of a known length can go round very often, too
    let alone := fun (why : Failure) => if L.isPatient then throw why else tryCatch (closeLoops S way most t n { L with isPatient := true }) fun _ => throw why
    match found with
    | .ok cert => return cert
    | .error (.goesOn l l') =>
      if L.one.contains l && L.two.contains l' then throw (.stopped "too many questions in one round of a loop") else
        tryCatch (closeLoops S way most t n { L with one := L.one.insert l, two := L.two.insert l' }) fun why => if L.one.isEmpty then alone why else throw why
    | .error .goesOnAlone => alone .goesOnAlone
    | .error why => throw why

/-- How many values are few, one after the other. A page can have a count that comes back and a number that grows for ever, such as that of its last timer, and the second one has more values. -/
def limits : List Nat := [2, 3, 5, 8]

/-- How many loops of a script can begin their rounds with a state. -/
def mostLoops : Nat := 8

/-- A certificate for two scripts from where the page waits for the first time. If a Number with few values is taken for any Number, something can look possible that isn't. So the
search tries again with classes of states that are kept apart, and with more values. At last no Number is taken for any other one. Then a loop that goes round as often as a page counts has
no end, so no state is in one. -/
def certify (S : Setting W) (most : Nat) (c d : W.Conf) : Except Failure W.Certificate :=
  let t := S.two S.inPage Knowledge.nothing (ofConf S.copies c) (ofConf S.copies d)
  let try_ := fun isApart limit => closeLoops S ⟨isApart, limit⟩ most t (if limit < most then mostLoops else 1) {}
  ((limits.foldr (fun limit rest => tryCatch (try_ false limit) fun _ => tryCatch (try_ true limit) fun _ => rest) (try_ false most)).run.run #[]).1

end Facts.Certify
