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

/-- Why there is no certificate. -/
inductive Failure where
  /-- The two scripts show different things, when the unknowns can be anything. -/
  | different (what : String)
  /-- The search doesn't know how to go on. -/
  | stopped (why : String)
deriving Inhabited

/-! ## One event -/

/-- Where a run stops: where the page waits again, or where something would have to be known. -/
inductive Halt (W : Watch p) (K : Knowledge sorts) (agent : Ref) where
  | waits (c : W.Small K agent)
  | lacks (c : W.Small K agent) (op : Op) (args : List (Val sorts))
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

/-- The same for any model and any host. They are arguments of this function, so what they can do is made once for a run, and not for every step. -/
def haltOf {M : Model} {H : HostOps M} {α : Type} (K : Knowledge M.toSorts) (ss : List (Summary M)) (P : Machine.Program) (waits : Config M H → α)
    (lacks : Config M H → Op → List (Value M) → α) (fails : String → α) : (budget : Nat) → Config M H → α
  | 0, _ => fails "too many steps"
  | n + 1, c => match K.call ss P c with
    | some c => haltOf K ss P waits lacks fails n c
    | none => match K.lacksToCall ss P c with
      | some (op, args) => lacks c op args
      | none => match K.step P H c with
        | .next c => haltOf K ss P waits lacks fails n c
        -- The configuration that comes back is where the run is. Nobody has the one from before then, so its store is changed in place.
        | .needs c _ => waits c
        | .done _ _ => fails "the page ends"
        | .stop why c => match K.lacksToStep P c with
          | some (op, args) => lacks c op args
          | none => fails s!"{describe why} {whereIs c.frames}"

def runUntil {K : Knowledge sorts} {agent : Ref} (budget : Nat) (c : W.Small K agent) : Halt W K agent :=
  haltOf (M := Page.M p) K Summary.all W.page.P .waits .lacks .fails budget c

/-- A run where an event has just happened in a state. -/
def begun (K : Knowledge sorts) (a : W.State) (x : W.Event) : Option (W.Small K a.agent) :=
  match Knowledge.step (M := Page.M p) K W.page.P (W.host K a.agent) (a.small K) with
  | .needs _ f => f x
  | _ => none

/-- All that can happen in a state. -/
def happening (K : Knowledge sorts) (a : W.State) : List W.Event :=
  match Knowledge.calls (M := Page.M p) K W.page.P (a.small K) with
  | some (alg, args, σ) => W.events alg args σ a.host
  | none => []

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

/-- A run from where an event has just happened in a state, on its own, while others go on. -/
def runFrom (S : Setting W) (K : Knowledge sorts) (a : W.State) (x : W.Event) : Task (Option (Halt W K a.agent)) := Task.spawn fun _ => (begun K a x).map (runUntil S.budget)

/-- The cases of an event in the states `a` and `b` of the two scripts, with the states that it leads to and what is known there. `first` is where the first script came to, when it is
the second one's turn. `n` is the number of the next term, and `depth` how many more questions there can be. With an answer both scripts begin again, since what they made before it can look
another way with it: where the answer says that a count is 3, its text is "3". The check goes the same way, with all answers from the beginning. `second` is a run of the second script
that began together with the first one. It counts when the first one comes to its end with what is known at the beginning. -/
partial def casesOf (S : Setting W) (a b : W.State) (x : W.Event) (K : Knowledge sorts) (n depth : Nat) (first : Option (W.State × List (Said sorts)))
    (second : Option (Task (Option (Halt W K b.agent)))) {agent : Ref} (run : Halt W K agent) : Except Failure (Cases sorts (Two W × Knowledge sorts)) := do
  match run with
  | .fails why => throw (.stopped why)
  | .waits w => match first with
    | none =>
      let some run := (second.getD (runFrom S K b x)).get | throw (.stopped "the second script doesn't wait")
      casesOf S a b x K n depth (some (ofSmall w, W.said w.host)) none run
    | some (one, said) =>
      if said ≠ W.said w.host then throw (.different "log")
      return .leaf (S.two S.ground.itself K one (ofSmall w), K)
  | .lacks c op args =>
    let some shapes := Knowledge.shapesOf (M := Page.M p) K args | throw (.stopped "something is unknown that nothing is known of")
    if op.asks shapes then
      if depth = 0 then throw (.stopped "too many questions")
      let branch := fun (answer : Bool) => do
        let K' := Knowledge.assume (M := Page.M p) K op args answer
        let some c := begun K' a x | throw (.stopped "the first script doesn't wait")
        let second := runFrom S K' b x
        casesOf S a b x K' n (depth - 1) none (some second) (runUntil S.budget c)
      return .ask op args (← branch true) (← branch false)
    else match Knowledge.shapeOfTerm (M := Page.M p) K op args with
      | none => throw (.stopped s!"nothing is known of {repr op}")
      | some shape =>
        let t : Term sorts := ⟨termBase + n, op, args, shape⟩
        let K' := Knowledge.also (M := Page.M p) K t
        return .term t (← casesOf S a b x K' (n + 1) depth first none (runUntil S.budget (knowing K' c)))

/-! ## States with unknowns -/

/-- What is unknown in states that are the same but for their Numbers and Strings: the places of these, each with the number of its unknown, and the shape of each unknown. -/
structure Unknown where
  places : Std.HashMap Nat Nat := {}
  shapes : Array Shape := #[]

/-- A state of the list. Its unknowns have the numbers from `base` on. -/
structure Draft (W : Watch p) where
  shapes : Array Shape
  one : W.State
  two : W.State
  content : Content

/-- Whether two of them are the same. -/
def Draft.isSame (d e : Draft W) : Bool :=
  d.content.rest == e.content.rest && decide (d.shapes = e.shapes) && decide (d.content.scalars = e.content.scalars) && decide (d.content.fixed = e.content.fixed)

def Draft.unknowns (d : Draft W) : List (Nat × Shape) := d.shapes.toList.zipIdx.map fun (s, i) => (base + i, s)

/-- A state of the list from one that the page comes to. -/
def draft (C : Copies W) (ground : Exact.Ground) (u : Unknown) (t : Two W) : Draft W :=
  let g := fun i => u.places[i]?.map fun n => Val.sym (base + n)
  if u.places.isEmpty then { shapes := #[], one := t.one.state, two := t.two.state, content := t.content } else
    let (one, n) := (putCopy g C ground t.one).run 0
    let (two, _) := (putCopy g C ground t.two).run n
    { shapes := u.shapes, one := one.state, two := two.state, content := { t.content with scalars := t.content.scalars.mapIdx fun i v => (g i).getD v } }

/-- Whether two states are the same but for their Numbers and Strings. -/
def alike (a b : Content) : Bool := a.rest == b.rest && a.scalars.size == b.scalars.size && decide (a.fixed = b.fixed)

/-- What the unknowns of a state of the list are in another state, if that one is the same. -/
def Draft.values (d : Draft W) (K : Knowledge sorts) (s : Content) : Option Values := do
  guard (alike d.content s)
  let mut found : Array (Option (Val sorts)) := .replicate d.shapes.size none
  for i in [0:s.scalars.size] do
    let v := d.content.scalars[i]!
    let w := s.scalars[i]!
    match v with
    | .sym r => match found[(r : Nat) - base]? with
      | some none => found := found.set! (r - base) (some w)
      | some (some w') => guard (decide (w = w'))
      | none => failure
    | v => guard (decide (v = w))
  (found.zip d.shapes).toList.mapM fun (v, shape) => do
    let v ← v
    let fits : Bool := match Knowledge.shapeOf (M := Page.M p) K v with
      | some s => s.le shape
      | none => false
    guard fits
    v.language?

/-- The Numbers up to here are all integers that follow on each other. -/
def farthest : Int := 9007199254740992

/-- One shape for what has either, and a wider one than both when a String gets longer, or a Number that is an integer greater or less than it was. -/
def shapeOfBoth : Shape → Shape → Shape
  | .string n, .string m => if m ≤ n then .string n else .string (max (2 * n) m)
  | .whole a b, .whole c d =>
    .whole (match a, c with | some a, some c => if a ≤ c then some a else if -farthest ≤ c then some (-farthest) else none | _, _ => none)
      (match b, d with | some b, some d => if d ≤ b then some b else if d ≤ farthest then some farthest else none | _, _ => none)
  | .whole _ _, .number => .number
  | s, _ => s

/-- Some of the states that are alike but for their Numbers and Strings: those with these values, where there is one, and what is unknown in them. -/
structure Class where
  known : Array (Option (Val sorts)) := #[]
  unknown : Unknown := {}

def Class.has (c : Class) (s : Content) : Bool := c.known.size == s.scalars.size && (c.known.zip s.scalars).all fun (k, v) => k.all fun k => decide (k = v)

/-- Whether every state of a class is in another one. -/
def Class.isIn (c d : Class) : Bool := c.known.size == d.known.size && (c.known.zip d.known).all fun (k, l) => l.isNone || decide (k = l)

/-- What has to be unknown beside, when a state comes that is none of the list: what has an unknown in it, and what had more than `limit` values until now. Two places have the same
unknown when their values were always the same. `none` when nothing has to be.

What is known of an unknown comes from the states of its class. With `isApart` these have the same values as the new one in all places that have only a few. So a count that began when a flag
was set is at least 1 where the flag is set, and isn't thought to be 0 there. -/
def Unknown.wider (u : Unknown) (isApart : Bool) (limit : Nat) (list : List Content) (K : Knowledge sorts) (s : Content) : Option Class := do
  let list := list.filter (alike s)
  let isUnknown : Val sorts → Bool := fun | .sym _ => true | _ => false
  let isOpen (i : Nat) (v : Val sorts) : Bool := u.places.contains i || isUnknown v ||
    (list.any (fun c => decide (c.scalars[i]! ≠ v)) && (v :: list.map fun c => c.scalars[i]!).eraseDups.length > limit)
  let few : List (Nat × Val sorts) := if isApart then (s.scalars.toList.zipIdx.map fun (v, i) => (i, v)).filter fun (i, v) => !isOpen i v else []
  let list := list.filter fun c => few.all fun (i, v) => decide (c.scalars[i]! = v)
  let mut keys : Array (Option Nat × List (Val sorts)) := #[]
  let mut places : Std.HashMap Nat Nat := {}
  for i in [0:s.scalars.size] do
    let v := s.scalars[i]!
    let key ← match u.places[i]? with
      | some n => pure (some (some n, [v]))
      | none =>
        if isUnknown v || list.any fun c => decide (c.scalars[i]! ≠ v) then
          let values := (list.map fun c => c.scalars[i]!) ++ [v]
          if isUnknown v || values.eraseDups.length > limit then pure (some (none, values)) else pure none
        else pure none
    if let some key := key then
      match keys.findIdx? fun k => decide (k = key) with
      | some n => places := places.insert i n
      | none =>
        places := places.insert i keys.size
        keys := keys.push key
  let shapes ← keys.mapM fun (n, values) => do
    let shapes ← values.mapM fun v => Knowledge.shapeOf (M := Page.M p) K v
    let shape ← match n with
      | some n => u.shapes[n]?
      | none => shapes.head?
    return shapes.foldl shapeOfBoth shape
  if places.size = u.places.size && decide (shapes = u.shapes) then none
  else some { known := s.scalars.mapIdx fun i v => if isApart && !places.contains i then some v else none, unknown := { places, shapes } }

/-! ## The list of states -/

/-- Why a list isn't complete yet. -/
inductive Gap where
  | failed (why : Failure)
  /-- More has to be unknown in some of the states that are alike but for their Numbers and Strings. -/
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
def settle (budget : Nat) (C : Copies W) (ground : Exact.Ground) (opened : Opened) (way : Way) : Two W × Knowledge sorts → StateT (Array (Draft W)) (Except Gap) Watch.Turn := fun (t, K) => do
  let list ← get
  for d in list, i in [0:list.size] do
    if let some values := d.values K t.content then return { farOne := .toWait budget, farTwo := .toWait budget, next := i, tableOne := t.one.table, tableTwo := t.two.table, values }
  let u := opened.unknownIn t.content
  if let some c := u.wider (p := p) way.isApart way.limit (list.toList.map (·.content)) K t.content then throw (.wider t.content.rest c)
  let d := draft C ground u t
  let some values := d.values K t.content | throw (.failed (.stopped "a state that isn't itself"))
  set (list.push d)
  return { farOne := .toWait budget, farTwo := .toWait budget, next := list.size, tableOne := t.one.table, tableTwo := t.two.table, values }

/-- How many questions there can be after one event. -/
def mostQuestions : Nat := 8

/-- What can happen in a state of the list, and where it leads. Nothing of that depends on the other states, so it is done once for each. -/
abbrev Tried (W : Watch p) := List (W.Event × Cases sorts (Two W × Knowledge sorts))

def tryAll (S : Setting W) (d : Draft W) : Except Failure (Tried W) := do
  let K := Watch.knownIn p d.unknowns
  match W.sight K d.one.store d.one.host, W.sight K d.two.store d.two.host with
  | some s, some s' => if s ≠ s' then throw (.different "document")
  | _, _ => throw (.stopped "nobody knows what one sees")
  let first := happening K d.one
  let second := happening K d.two
  unless first.all second.contains && second.all first.contains do throw (.different "choice of what can happen")
  let tried := first.map fun x => (x, Task.spawn fun _ =>
    let second := runFrom S K d.two x
    match begun K d.one x with
    | some c => casesOf S d.one d.two x K 0 mostQuestions none (some second) (runUntil S.budget c)
    | none => throw (.stopped "the first script doesn't wait"))
  tried.mapM fun (x, cases) => return (x, ← cases.get)

/-- What was tried until now, or is being tried. -/
abbrev Cache (W : Watch p) := Array (Draft W × Task (Except Failure (Tried W)))

/-- Begins to try some states, those that nobody has tried yet, side by side. -/
def begins (S : Setting W) (ds : List (Draft W)) : StateM (Cache W) Unit := do
  for d in ds do
    unless (← get).any fun e => d.isSame e.1 do modify (·.push (d, Task.spawn fun _ => tryAll S d))

def lifted {ε σ α : Type} : Except ε α → ExceptT ε (StateM σ) α
  | .ok a => return a
  | .error e => throw e

/-- All states that the page comes to from the first one, if there are `most` at most, and the cases of their events. What was tried before is kept. -/
def close (S : Setting W) (way : Way) (most : Nat) (opened : Opened) (t : Two W) : ExceptT Gap (StateM (Cache W)) W.Certificate := do
  let first := draft S.copies S.ground (opened.unknownIn t.content) t
  let some values := first.values Knowledge.nothing t.content | throw (.failed (.stopped "a first state that isn't itself"))
  let mut list := #[first]
  let mut places : Array W.Place := #[]
  for i in [0:most] do
    let some d := list[i]? | break
    begins S (list.toList.drop i |>.take (most - i))
    let tried := (((← get).find? fun e => d.isSame e.1).map fun e => e.2.get).getD (tryAll S d)
    let mut events := []
    for (x, cases) in ← lifted (tried.mapError .failed) do
      let (cases, list') ← lifted ((mapCases (settle S.budget S.copies S.ground opened way) cases).run list)
      list := list'
      events := events ++ [(x, cases)]
    places := places.push { unknowns := d.unknowns, one := d.one, two := d.two, next := .waits events }
  if places.size < list.size then throw (.failed (.stopped s!"more than {most} states"))
  return { places, first := 0, tableOne := t.one.table, tableTwo := t.two.table, values }

/-- The same, with as much unknown as it takes. -/
def closeWith (S : Setting W) (way : Way) (most : Nat) (t : Two W) : (rounds : Nat) → Opened → ExceptT Failure (StateM (Cache W)) W.Certificate
  | 0, _ => throw (.stopped "there is always more that has to be unknown")
  | n + 1, opened => do
    match ← (close S way most opened t).run with
    | .ok cert => return cert
    | .error (.failed why) => throw why
    | .error (.wider rest c) => closeWith S way most t n (opened.insert rest (c :: (opened.getD rest []).filter fun d => !d.isIn c))

/-- How many values are few, one after the other. A page can have a count that comes back and a number that grows for ever, such as that of its last timer, and the second one has more values. -/
def limits : List Nat := [2, 3, 5, 8]

/-- A certificate for two scripts from where the page waits for the first time. If a Number with few values is taken for any Number, something can look possible that isn't. So the
search tries again with classes of states that are kept apart, and with more values. -/
def certify (S : Setting W) (most : Nat) (c d : W.Conf) : Except Failure W.Certificate :=
  let t := S.two S.inPage Knowledge.nothing (ofConf S.copies c) (ofConf S.copies d)
  let try_ := fun isApart limit => closeWith S ⟨isApart, limit⟩ most t 32 {}
  ((limits.foldr (fun limit rest => tryCatch (try_ false limit) fun _ => tryCatch (try_ true limit) fun _ => rest) (try_ false most)).run.run #[]).1

end Facts.Certify
