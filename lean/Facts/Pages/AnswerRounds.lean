import Facts.Lacking
import Facts.Pages.AnswerLoop
import Facts.Pages.AnswerMatch
import Facts.Pages.Certify
import Facts.Reasons

/-!
# Looking for what is said of a loop

Makes the `Loop` that `walk` looks at, for a run that is at the beginning of a loop. One round is run again and again, each time with more that is unknown in it: first as
the run is there, and then with an unknown in each place that a round has changed. What is known of these unknowns is tried, too: the bounds of each, and facts between
two of them, such as that one place in a text isn't behind another one. What doesn't hold again at the next round is dropped, until all that is left does. Nothing here is
trusted (spec 028 DEC-5).
-/

namespace Facts.Answers

open Ecma Ecma.Machine EcmaEngine Facts.Json

/-! ## Loops that a run is in -/

/-- A loop that a run is in: the algorithm and the step that each round begins with, the step that goes back to it, and how many activations there are with the one of the
loop. -/
structure Turning where
  alg : AlgId
  pc : Nat
  last : Nat
  depth : Nat
deriving DecidableEq, Repr

/-- The loops that the activations are in, the innermost one first. -/
def turningsOf (P : Machine.Program) (fs : List (Frame sorts)) : List Turning :=
  let n := fs.length
  fs.zipIdx.flatMap fun (f, i) => match f with
    | .alg id pc _ _ => ((Certify.loopsIn P id).filter fun (h, l) => h ≤ pc && pc ≤ l).reverse.map fun (h, l) => ⟨id, h, l, n - i⟩
    | _ => []

/-- Whether a round of the loop begins here. -/
def Turning.beginsAt (t : Turning) (fs : List (Frame sorts)) : Bool := match fs with
  | .alg id pc _ _ :: _ => Nat.beq pc t.pc && Nat.beq id t.alg && fs.length == t.depth
  | _ => false

/-- A number for the place in the program where a run is, from the activation of the loop on. Two questions at one place are in two rounds. -/
def Turning.placeIn (t : Turning) (fs : List (Frame sorts)) : UInt64 :=
  (fs.take (fs.length + 1 - t.depth)).foldl (fun n f => match f with
    | .alg id pc L _ =>
      let node := L.toList.findSome? fun | .node _ (.node id ..) => some (id + 1) | _ => none
      mixHash n (mixHash (hash id) (mixHash (hash pc) (hash node)))
    | .resumed _ d => mixHash n (hash d)) 7

/-! ## Locals that somebody can still read -/

partial def varsIn : Exp → List Nat
  | .var x => [x]
  | .closure _ xs => xs
  | .list es | .record _ _ es | .prim _ es | .childNodes es | .byValue _ es => es.flatMap varsIn
  | .field e _ | .elements e | .asCompletion e | .earlyErrors e => varsIn e
  | .index a b | .same _ a b | .parse a b => varsIn a ++ varsIn b
  | _ => []

partial def varsOfTest : Test → List Nat
  | .is a b | .contains a b | .compare _ a b | .compareByValue _ a b | .containsByValue a b => varsIn a ++ varsIn b
  | .isOneOf a bs | .isByValue a bs => (a :: bs).flatMap varsIn
  | .isA e _ | .isPresent e | .hasField e _ | .hasSlot e _ | .hasInternalMethod e _ | .isInstanceOf e _ | .isAByValue e _ => varsIn e
  | .not c => varsOfTest c
  | .and cs | .or cs => cs.flatMap varsOfTest
  | .implies c d => varsOfTest c ++ varsOfTest d
  | .pred _ es => es.flatMap varsIn

def readBy : Instr → List Nat
  | .eval _ e | .ret e | .returnIfAbrupt _ e | .mustBeNormal _ e => varsIn e
  | .setField r _ e => varsIn r ++ varsIn e
  | .setElem l i e => varsIn l ++ varsIn i ++ varsIn e
  | .act _ es => es.flatMap varsIn
  | .call _ _ es => es.flatMap varsIn
  | .branch c _ | .assert c => varsOfTest c
  | .next x r _ => [x, r]
  | .nextSuch x r c _ => x :: r :: varsOfTest c
  | .first x r xs c _ => x :: r :: varsIn xs ++ varsOfTest c
  | .search _ _ x xs c => x :: varsIn xs ++ varsOfTest c
  | .resume _ a b => varsIn a ++ varsIn b
  | .suspend _ a b c => varsIn a ++ varsIn b ++ varsIn c
  | _ => []

def writtenBy : Instr → List Nat
  | .eval d _ | .call d _ _ | .returnIfAbrupt d _ | .mustBeNormal d _ | .resume d .. | .suspend d .. => [d]
  | _ => []

def behindStep (pc : Nat) : Instr → List Nat
  | .ret _ | .unsupported _ => []
  | .branch _ s | .next _ _ s | .nextSuch _ _ _ s | .first _ _ _ _ s => [pc + 1, pc + 1 + s]
  | .jump s => [pc + 1 + s]
  | .loop b => [pc - b]
  | _ => [pc + 1]

/-- The locals of an algorithm that somebody can still read from a step on. -/
def liveAt (code : Array Line) (at_ : Nat) : List Nat := Id.run do
  let n := code.size
  let mut live : Array (List Nat) := .replicate (n + 1) []
  for _ in [0:n + 2] do
    for j in [0:n] do
      let pc := n - 1 - j
      let some line := code[pc]? | continue
      let after := (behindStep pc line.instr).flatMap fun q => live[q]?.getD []
      live := live.set! pc (readBy line.instr ++ after.filter fun x => !(writtenBy line.instr).contains x).eraseDups
  return live[at_]?.getD []

/-! ## One round -/

/-- Two values that were compared. -/
abbrev Compared := List (Val sorts × Val sorts)

/-- Where a next round begins: what is known there, the next free number, where the run is, and what was compared until then. -/
structure Next where
  known : Knowledge sorts
  free : Nat
  state : Small
  pairs : Compared

/-- What a round does, as far as it was run: as in `RoundTree`, with what is known where the next round begins. -/
inductive Way where
  | go (steps : Nat) (rest : Way)
  | term (t : Term sorts) (rest : Way)
  | ask (op : Op) (args : List (Val sorts)) (yes no : Way)
  | never (about : List (Val sorts)) (why : List (Nat × Why))
  | again (n : Next)
  | left
  | stuck (why : String)
deriving Inhabited

/-- Where the next rounds begin. -/
def Way.nexts : Way → List Next
  | .go _ rest | .term _ rest => rest.nexts
  | .ask _ _ yes no => yes.nexts ++ no.nexts
  | .again n => [n]
  | _ => []

def Way.stuckAt : Way → Option String
  | .go _ rest | .term _ rest => rest.stuckAt
  | .ask _ _ yes no => yes.stuckAt <|> no.stuckAt
  | .stuck why => some why
  | _ => none

def Way.leaves : Way → Bool
  | .go _ rest | .term _ rest => rest.leaves
  | .ask _ _ yes no => yes.leaves || no.leaves
  | .left => true
  | _ => false

section
variable {p : EcmaEngine.Profile}

/-- Where a run through a round comes to. `n` counts its steps, and a call that has a summary is one. -/
def roundOf {M : Model} {H : HostOps M} {α : Type} (K : Knowledge M.toSorts) (ss : List (Summary M)) (P : Machine.Program) (isNext isLeft wants : Config M H → Bool)
    (next : Nat → Config M H → α) (left : α) (lacks : Nat → Op → List (Value M) → Config M H → α) (fails : String → α) : (budget n : Nat) → (isFirst : Bool) → Config M H → α
  | 0, _, _, _ => fails "a round takes too many steps"
  | budget + 1, n, isFirst, c =>
    if !isFirst && isNext c then next n c else
    if isLeft c then left else
    if wants c then fails "a round reads an answer, or looks through a text" else
    match K.call ss P c with
    | some c => roundOf K ss P isNext isLeft wants next left lacks fails budget (n + 1) false c
    | none => match K.lacksToCall ss P c with
      | some (op, args) => lacks n op args c
      | none => match K.step P H c with
        | .next c => roundOf K ss P isNext isLeft wants next left lacks fails budget (n + 1) false c
        | .needs _ _ => fails "a round waits for an answer"
        | .done _ _ => fails "the script ends in a round"
        | .stop why d => match K.lacksToStep P d with
          | some (op, args) => lacks n op args c
          | none => fails s!"{Certify.describe why} {Certify.whereIs d.frames}"

/-- How many steps a round can have between two things that it has to know, and how many of these there can be. -/
def roundBudget : Nat := 50000
def roundQuestions : Nat := 48
/-- How many there can be in all cases of a round together. -/
def roundMost : Nat := 2000

/-- What an unknown is, when it is free: no operation made it. -/
def isFree (p : EcmaEngine.Profile) (K : Knowledge sorts) (v : Val sorts) : Bool := (Knowledge.madeOf K v).isNone && (Knowledge.shapeOf (M := Page.M p) K v).isSome

/-- The unknowns with these numbers that have a size. -/
def sizedFrom (K : Knowledge sorts) (k₀ k : Nat) : List (Val sorts) := (List.range (k - k₀)).flatMap fun i =>
  let r := k₀ + i
  (if (K.marks r).isKnown then [mark r] else []) ++ match K.shape r with
    | some (.string _) | some (.whole _ _) => [.sym r]
    | _ => []

/-- One round, as far as it can be run. `older` are values from before the loop that reasons may speak of, and the numbers from `k₀` on are those of the round. The state
is how many questions and terms there can be in all cases together. -/
partial def explore (P : Machine.Program) (t : Turning) (facts : List (Linear sorts)) (older : List (Val sorts)) (k₀ : Nat) (pairs : Compared) (K : Knowledge sorts) (k : Nat) (a : Small)
    (questions : Nat) (isFirst : Bool) : StateM Nat Way :=
  let gone (n : Nat) (w : StateM Nat Way) : StateM Nat Way := if n = 0 then w else return .go n (← w)
  let isNext := fun (c : Config (Page.M p) (unknownHost (Page.M p) K)) => t.beginsAt c.frames
  let isLeft := fun (c : Config (Page.M p) (unknownHost (Page.M p) K)) => c.frames.length < t.depth || (c.frames.length == t.depth && match c.frames with
    | .alg _ pc _ _ :: _ => pc < t.pc || t.last < pc
    | _ => true)
  roundOf (M := Page.M p) K Summary.all P isNext isLeft (fun c => callsParse P c || startsToLook c) (fun n c => gone n (pure (.again ⟨K, k, ofConf c, pairs⟩))) (pure .left)
    (fun n op args c => gone n (lacking op args (ofConf c))) (fun why => pure (.stuck why)) roundBudget 0 isFirst (a.conf (p := p) K k)
where
  lacking (op : Op) (args : List (Val sorts)) (b : Small) : StateM Nat Way := do match Knowledge.shapesOf (M := Page.M p) K args with
    | none => return .stuck s!"nothing is known of what {reprStr op} is asked for"
    | some shapes =>
      let left ← get
      if questions = 0 || left = 0 then return .stuck "there are too many questions in a round"
      set (left - 1)
      if op.asks shapes then
        let about := older ++ sizedFrom K k₀ k
        let pairs := match args with
          | [v, w] => (v, w) :: pairs
          | _ => pairs
        let one (yes : Bool) : StateM Nat Way :=
          let K := Knowledge.assume (M := Page.M p) K op args yes
          match Knowledge.whyNever (M := Page.M p) K facts about pairs with
          | some why => pure (.never about why)
          | none => explore P t facts older k₀ pairs K k b (questions - 1) false
        return .ask op args (← one true) (← one false)
      else match op.shape shapes with
        | none => return .stuck s!"nothing is known of {reprStr op}"
        | some shape =>
          let made : Term sorts := ⟨k, op, args, shape⟩
          if made.fits (M := Page.M p) K then return .term made (← explore P t facts older k₀ pairs (Knowledge.also (M := Page.M p) K made) (k + 1) b (questions - 1) false)
          return .stuck s!"no term fits for {reprStr op}"

/-! ## What a round has changed -/

/-- Where two states differ, with what either has there, or why that is no list of places. -/
def differences (s w : Small) : Except String (List (Spot × Val sorts × Val sorts)) := do
  let mut out : Array (Spot × Val sorts × Val sorts) := #[]
  match s.frames, w.frames with
  | .alg i pc L d :: fs, .alg j qc M e :: gs =>
    unless i == j && pc == qc && d == e && L.size == M.size && sameFrames fs gs do throw "a round changes what called the loop"
    for ((v, u), x) in (L.toList.zip M.toList).zipIdx do
      if !sameVal v u then out := out.push (.local 0 x, v, u)
  | _, _ => throw "the loop is in no algorithm"
  unless decide (s.context = w.context) && s.agent == w.agent do throw "a round changes the execution contexts"
  unless decide (s.log = w.log) && decide (s.jobs = w.jobs) do throw "a round prints something, or leaves something for later"
  for r in Certify.differ s.store w.store do
    match s.store.cell? r, w.store.cell? r with
    | some c, some d =>
      if decide (c = d) then continue
      unless c.kind == d.kind && decide (c.elems.toList = d.elems.toList) && decide (c.suspended = d.suspended) && c.fields.length == d.fields.length do throw "a round changes a List"
      for ((f, v), (g, u)) in c.fields.zip d.fields do
        unless f == g do throw "a round changes which fields there are"
        if decide (v ≠ u) then out := out.push (.field r f, v, u)
      let (bs, bs') := (c.bindings.toList, d.bindings.toList)
      unless bs.length == bs'.length do throw "a round makes a variable"
      for ((x, v), (y, u)) in bs.zip bs' do
        unless decide (x = y) do throw "a round makes a variable"
        if decide (v ≠ u) then match v, u with
          | .direct v .., .direct u .. => out := out.push (.variable r x, v.val, u.val)
          | _, _ => throw "a round makes a variable"
      let (ps, ps') := (c.props.toList, d.props.toList)
      unless ps.length == ps'.length do throw "a round makes a property"
      for ((x, v), (y, u)) in ps.zip ps' do
        unless decide (x = y) do throw "a round makes a property"
        if decide (v ≠ u) then match x, v, u with
          | .str x, .data v .., .data u .. => out := out.push (.property r x, v.val, u.val)
          | _, _, _ => throw "a round changes a property that is no value"
    | _, _ => throw "a round has other cells"
  return out.toList

/-! ## What is known of the unknowns of a round -/

/-- A value that the rounds change, and what it is where the loop begins. -/
structure Turns where
  spot : Spot
  shape : Shape
  first : Val sorts

/-- A fact between the values of a round, each by its place among them, or a value from before the loop. -/
structure Relation where
  constant : Int := 0
  terms : List (Int × (Nat ⊕ Val sorts))
deriving DecidableEq

/-- It as a sum, when this is the value at each place. -/
def Relation.sum (r : Relation) (value : Nat → Val sorts) : Linear sorts := ⟨r.constant, r.terms.map fun (c, x) => (c, match x with | .inl i => value i | .inr v => v)⟩

def unknownAt (k : Nat) (ts : Array Turns) (i : Nat) : Val sorts := match ts[i]? with
  | some t => standsAt (k + i, t.shape)
  | none => .undefined

/-- The shape of a value without its bounds, as far as it can be one for an unknown. -/
def kindOf (p : EcmaEngine.Profile) (K : Knowledge sorts) (v : Val sorts) : Shape := match Certify.shapeNow (p := p) K v with
  | some s => s
  | none => if v.isLanguageValue then .any else .hidden

/-- One kind for both, with the bounds of the first one. -/
def bothKinds : Shape → Shape → Shape
  | .string n, .string _ => .string n
  | .whole a b, .whole _ _ => .whole a b
  | .integer a b, .integer _ _ => .integer a b
  | .number, .number | .number, .whole _ _ | .whole _ _, .number => .number
  | .hidden, _ | _, .hidden => .hidden
  | .integer _ _, _ | _, .integer _ _ => .hidden
  | _, _ => .any

/-- The next bounds that are tried, when the ones before don't hold. -/
def nextLeast (least : Option Int) : Option Int := match least with
  | some a => if a > 0 then some 0 else if a > -Certify.farthest then some (-Certify.farthest) else none
  | none => none
def nextMost (steps : List Int) (most : Option Int) : Option Int := match most with
  | some b => (steps.filter (b < ·)).head?
  | none => none

/-- The reasons for the bounds of a value, if it has a shape: for the lower one, and for the upper one. -/
def reasonsFor (p : EcmaEngine.Profile) (K : Knowledge sorts) (facts : List (Linear sorts)) (about : List (Val sorts)) (pairs : Compared) (v : Val sorts) (s : Shape) :
    Option (List (Nat × Why)) × Option (List (Nat × Why)) :=
  let why := Knowledge.why (M := Page.M p) K facts about pairs
  let least (l : Option Int) := match l with | some l => why ⟨-l, [(1, v)]⟩ | none => some []
  let most (m : Option Int) := match m with | some m => why ⟨m, [(-1, v)]⟩ | none => some []
  if Knowledge.takes (M := Page.M p) K v s then (some [], some []) else match s with
    | .integer l m | .whole l m => (least l, most m)
    | .string m => (some [], most (some (m : Int)))
    | _ => (none, none)

/-- The unknowns that a value is made of, or `none` when something is in it that no round can speak of. -/
partial def madeFrom (p : EcmaEngine.Profile) (K : Knowledge sorts) (v : Val sorts) : Option (List (Val sorts)) := match v with
  | .str _ | .bool _ | .math (.int _) => some []
  | .num _ => if (Knowledge.limits (M := Page.M p) K v).isSome then some [] else none
  | .sym _ | .real _ => match Knowledge.madeOf K v with
    | some (_, vs) => (vs.mapM (madeFrom p K)).map List.flatten
    | none => if (Knowledge.shapeOf (M := Page.M p) K v).isSome && decide (Knowledge.shapeOf (M := Page.M p) K v ≠ some .any) then some [v] else none
  | _ => none

/-- Old values of locals that nobody reads any more, for a state: each value of the language gets an unknown, and all else stays as it is. -/
def openOld (size : Nat) (at_ : Nat) : Val sorts → Except String (Val sorts × List (Val sorts))
  | .completion t v w => do
    let (v, vs) ← one at_ v
    let (w, ws) ← one (at_ + 1) w
    return (.completion t v w, vs ++ ws)
  | v => do
    let (v, vs) ← one at_ v
    return (v, vs ++ [.undefined])
where
  one (r : Nat) (v : Val sorts) : Except String (Val sorts × List (Val sorts)) :=
    if v.isLanguageValue then .ok (.sym r, [v]) else match v with
      | .absent | .enum _ | .alg _ | .node .. => .ok (v, [.undefined])
      | .record s | .list s => if (s : Nat) < size then .ok (v, [.undefined]) else .error "a local has a new cell in each round"
      | .math (.int _) | .text _ | .charSet _ => .ok (v, [.undefined])
      | _ => .error "a local has something in each round that can't be unknown"

end
/-- What is at a place of a state. -/
def Small.at (a : Small) : Spot → Val sorts
  | .local d i => match a.frames[d]? with | some (.alg _ _ L _) => local? L i | _ => .absent
  | .variable r x => match (a.store.cell? r).bind (·.bindings.get? x) with | some (.direct v ..) => v.val | _ => .absent
  | .field r f => ((a.store.cell? r).bind fun c => find? f c.fields).getD .absent
  | .property r x => match (a.store.cell? r).bind (·.props.get? (.str x)) with | some (.data v ..) => v.val | _ => .absent

/-- Whether a value is an unknown from before the loop. -/
def isOlder (k : Nat) (v : Val sorts) : Bool := match Certify.unknownNumber? v with
  | some r => firstUnknown ≤ r && r < k
  | none => false

/-- Each value of a list once. -/
def once (vs : List (Val sorts)) : List (Val sorts) := vs.foldl (fun us v => if us.any fun u => decide (u = v) then us else us ++ [v]) []

/-- The values that the questions and terms of a round are about, in their order, and for the questions alone when `all` is false. Where one of the answers can't be there
is no question. -/
def Way.uses (all : Bool) : Way → List (Val sorts)
  | .go _ rest => rest.uses all
  | .term t rest => (if all then t.args else []) ++ rest.uses all
  | .ask _ args yes no => match yes, no with
    | .never .., _ => (if all then args else []) ++ no.uses all
    | _, .never .. => (if all then args else []) ++ yes.uses all
    | _, _ => args ++ yes.uses all ++ no.uses all
  | _ => []

/-- The pairs for which a round asks whether one is less than the other one. -/
def Way.compares : Way → List (Val sorts × Val sorts)
  | .go _ rest | .term _ rest => rest.compares
  | .ask op args yes no => (match op, args with | .less, [v, w] => [(v, w)] | _, _ => []) ++ yes.compares ++ no.compares
  | _ => []

section
variable {p : EcmaEngine.Profile}

/-- How long texts can get that a loop makes, as so many times the longest text that somebody gives. -/
def longer : List Int := [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24]

/-- The same place with less said of its value: another least or another greatest one. -/
def Turns.looser (p : EcmaEngine.Profile) (steps : List Int) (isLower : Bool) (t : Turns) : Except String Turns := match t.shape, isLower with
  | .whole l m, true => .ok { t with shape := .whole (nextLeast l) m }
  | .integer l m, true => .ok { t with shape := .integer (nextLeast l) m }
  | .whole l m, false => .ok { t with shape := .whole l (nextMost steps m) }
  | .integer l m, false => .ok { t with shape := .integer l (nextMost steps m) }
  | .string n, _ => match nextMost (longer.map (· * (mostUnits (Page.M p) : Int))) (some (n : Int)) with
    | some n => .ok { t with shape := .string n.toNat }
    | none => .error "a text gets longer and longer, and nothing says how long it can get"
  | s, _ => .error s!"a value in a loop isn't {reprStr s} again"

/-- All values that reasons can speak of where a loop begins, when `k` is the next free number there, and these are what the changed places have. -/
def aboutFirst (p : EcmaEngine.Profile) (K : Knowledge sorts) (k : Nat) (firsts : List (Val sorts)) : List (Val sorts) :=
  once ((firsts.filter fun v => (Certify.unknownNumber? v).isSome && Knowledge.isSized (M := Page.M p) K v) ++ (sizedFrom K firstUnknown k).reverse)

/-- Facts that may be so at the beginning of each round, each as a list of some that are weaker and weaker. They are so where the loop begins. -/
def relationsOf (p : EcmaEngine.Profile) (K : Knowledge sorts) (k : Nat) (pairs : Compared) (ts : Array Turns) (older : List (Val sorts)) (asked : List Relation) : List (List Relation) :=
  let is := List.range ts.size
  let numbers := is.filter fun i => match ts[i]?.map (·.shape) with | some (.whole _ _) | some (.integer _ _) => true | _ => false
  let texts := is.filter fun i => match ts[i]?.map (·.shape) with | some (.string _) => true | _ => false
  -- values whose size is no sum of others
  let bases := older.filter fun v => Knowledge.isSized (M := Page.M p) K v && match (Knowledge.apart (M := Page.M p) K deep (.of v)).terms with
    | [(1, w)] => decide (v = w)
    | _ => false
  let pair (c : Int) (x y : Nat ⊕ Val sorts) : Relation := ⟨0, [(c, x), (-1, y)]⟩
  let all := (numbers.flatMap fun i => (numbers.filter (· ≠ i)).map fun j => [pair 1 (.inl i) (.inl j)]) ++ (numbers.flatMap fun i => bases.flatMap fun v => [[pair 1 (.inr v) (.inl i)], [pair 1 (.inl i) (.inr v)]]) ++
    (texts.flatMap fun h => numbers.map fun i => longer.map fun c => pair c (.inl i) (.inl h)) ++ asked.map ([·])
  let firsts := ts.toList.map (·.first)
  let about := aboutFirst p K k firsts
  all.filterMap fun rs => match rs.filter fun r => (Knowledge.why (M := Page.M p) K [] about pairs (r.sum fun i => firsts[i]?.getD .undefined)).isSome with
    | [] => none
    | rs => some rs

/-- What is said of a loop, when it comes back to where it was. -/
structure Settled where
  turns : Array Turns
  relations : List Relation
  way : Way
  older : List (Val sorts)

/-- The place that an unknown of a round stands for. -/
def placeOf? (k : Nat) (ts : Array Turns) (v : Val sorts) : Option Nat := (List.range ts.size).find? fun i => decide (unknownAt k ts i = v)

/-- A sum of sizes as a fact about places, if it is one of these and of values from before the loop. -/
def relationOf (k : Nat) (ts : Array Turns) (l : Linear sorts) : Option Relation := do
  let all : List (Int × Val sorts) := Linear.gathered (M := Page.M .v8) l.terms
  let terms ← all.mapM fun ((c, v) : Int × Val sorts) => (match placeOf? k ts v with
    | some i => some (c, .inl i)
    | none => if isOlder k v then some (c, .inr v) else none : Option (Int × (Nat ⊕ Val sorts)))
  return ⟨l.constant, terms⟩

/-- Runs one round again and again, with more that is unknown and less that is said, until it comes back to where it was. -/
partial def settle (P : Machine.Program) (t : Turning) (pairs : Compared) (K : Knowledge sorts) (k : Nat) (a : Small) (live : List Nat) (steps : List Int) (fuel : Nat) (ts : Array Turns) (rs : List (List Relation))
    (older : List (Val sorts)) (asked : List Relation) : Except String Settled := do
  if fuel = 0 then throw "what a loop does is not clear after many rounds"
  let K₁ := Knowledge.opening (M := Page.M p) K (numbered k (ts.toList.map (·.shape)))
  let s := a.placed (ts.toList.zipIdx.map fun (t, i) => (t.spot, standsAt (k + i, t.shape)))
  let facts := rs.filterMap fun r => r.head?.map (·.sum (unknownAt k ts))
  let way := ((explore (p := p) P t facts older k pairs K₁ (k + ts.size) s roundQuestions true).run roundMost).1
  if let some why := way.stuckAt then throw why
  let nexts := way.nexts
  if nexts.isEmpty then throw "no second round follows"
  -- places that the rounds change, too, and values that they read
  let mut ts' := ts
  for ⟨K', _, w, _⟩ in nexts do
    for (spot, _, u) in ← differences s w do
      if let .local 0 x := spot then if !live.contains x then continue
      if ts'.any fun t => decide (t.spot = spot) then continue
      let first := a.at spot
      ts' := ts'.push { spot, first, shape := bothKinds (kindOf p K first) (kindOf p K' u) }
  let used := (way.uses true ++ nexts.flatMap fun n => ts.toList.map fun t => n.state.at t.spot).filter (isOlder k)
  let older' := once (older ++ used ++ used.flatMap fun v => (madeFrom p K v).getD [])
  let asked' := (way.compares.flatMap fun (v, w) =>
    let d := Knowledge.apart (M := Page.M p) K₁ deep (Linear.minus (.of w) (.of v))
    let d' := Linear.times (-1) d
    [d, d', d.plus ⟨1, []⟩, d'.plus ⟨1, []⟩].filterMap (relationOf k ts)).foldl (fun rs r => if rs.contains r then rs else rs ++ [r]) asked
  if ts'.size > ts.size || older'.length > older.length || asked'.length > asked.length then
    return ← settle P t pairs K k a live steps (fuel - 1) ts' (relationsOf p K k pairs ts' older' asked') older' asked'
  -- what doesn't hold again is dropped
  let mut next := ts
  let mut left := rs
  let mut isSame := true
  for ⟨K', k', w, pairs⟩ in nexts do
    let about := older ++ sizedFrom K' k k'
    let values := ts.map fun t => w.at t.spot
    for i in [0:ts.size] do
      let some t := next[i]? | continue
      let some old := ts[i]? | continue
      if decide (bothKinds t.shape old.shape ≠ t.shape) then continue
      let v := values[i]?.getD .undefined
      let kind := bothKinds t.shape (kindOf p K' v)
      if decide (kind ≠ t.shape) then
        next := next.set! i { t with shape := kind }
        isSame := false
      else
        -- the next bounds that do
        let mut now := t
        for _ in [0:longer.length + 8] do
          let (least, most) := reasonsFor p K' facts about pairs v now.shape
          if least.isSome && most.isSome then break
          now ← now.looser p steps least.isNone
        if decide (now.shape ≠ t.shape) then
          next := next.set! i now
          isSame := false
    for i in [0:rs.length] do
      let some r := left[i]? | continue
      let r' := r.dropWhile fun now => (Knowledge.why (M := Page.M p) K' facts about pairs (now.sum fun i => values[i]?.getD .undefined)).isNone
      if r'.length < r.length then
        left := left.set i r'
        isSame := false
  if isSame then return { turns := ts, relations := rs.filterMap (·.head?), way, older }
  settle P t pairs K k a live steps (fuel - 1) next (left.filter (!·.isEmpty)) older asked

/-- The value of each old local, for a state, with an unknown in the place of each value of the language. Each has two of these at most, from `r` on. -/
def openAll (size r : Nat) (a : Small) (olds : List Nat) : Except String (List (Spot × Val sorts) × List (Val sorts)) := do
  let each ← olds.zipIdx.mapM fun (x, i) => return (x, ← openOld size (r + 2 * i) (a.at (.local 0 x)))
  return (each.map fun (x, v, _) => (.local 0 x, v), each.flatMap fun (_, _, vs) => vs)

/-- How a run comes to the beginning of a round: with these values for the unknowns, where `facts` are so. -/
def beginning (p : EcmaEngine.Profile) (K : Knowledge sorts) (facts : List (Linear sorts)) (pairs : Compared) (about values : List (Val sorts)) (shapes : List Shape) (relations : List Relation) (state : Nat)
    (isNext : Bool) (now : Nat → Val sorts) : Except String Begins := do
  let why := Knowledge.why (M := Page.M p) K facts about pairs
  let value (i : Nat) : Val sorts := values[i]?.getD .undefined
  let bounds ← (values.zip shapes).mapM fun (v, s) => match reasonsFor p K facts about pairs v s with
    | (some l, some m) => .ok (l, m)
    | _ => .error s!"{reprStr s} doesn't hold at the beginning of a round"
  let each ← relations.mapM fun r => match why (r.sum value) with
    | some ws => .ok ws
    | none => .error "a fact doesn't hold at the beginning of a round"
  let less ← match isNext, relations with
    | true, r :: _ => match why (((r.sum now).minus (r.sum value)).plus ⟨-1, []⟩) with
      | some ws => .ok ws
      | none => .error "nothing gets less in each round"
    | _, _ => .ok []
  return { state, values, about, bounds, facts := each, less }

/-- The loop that a run is at the beginning of, when `a` is the run there, `k` the next free number, and `pairs` was compared before. -/
def loopAt (P : Machine.Program) (t : Turning) (pairs : Compared) (K : Knowledge sorts) (k : Nat) (a : Small) : Except String Loop := do
  let .alg f pc L _ :: _ := a.frames | throw "the loop is in no algorithm"
  let some (.proc q) := P.def? f | throw "the loop is in no algorithm"
  let live := liveAt q.code pc
  let most : Int := mostUnits (Page.M p)
  let found ← settle (p := p) P t pairs K k a live [most, 2 * most, 2147483647, Certify.farthest] 80 #[] [] [] []
  let ts := found.turns
  let nexts := found.way.nexts
  -- what gets less: one of the facts, or how far a number is above its least value
  let facts := found.relations.map (·.sum (unknownAt k ts))
  let above : List Relation := (List.range ts.size).filterMap fun i => match (ts[i]?.map fun t => t.shape : Option Shape) with
    | some (.whole (some l) _) | some (.integer (some l) _) => some { constant := -l, terms := [(1, .inl i)] }
    | _ => none
  let isLess (r : Relation) : Bool := nexts.all fun ⟨K', k', w, pairs⟩ => (Knowledge.why (M := Page.M p) K' facts (found.older ++ sizedFrom K' k k') pairs
    (((r.sum (unknownAt k ts)).minus (r.sum fun i => match ts[i]? with | some t => w.at t.spot | none => .undefined)).plus ⟨-1, []⟩)).isSome
  let some measure := (found.relations ++ above).find? isLess | throw "nothing gets less in each round"
  -- what follows from the other facts is none of its own
  let K₀ := Knowledge.opening (M := Page.M p) K (numbered k (ts.toList.map (·.shape)))
  let about := found.older ++ sizedFrom K₀ k (k + ts.size)
  let sum := fun (r : Relation) => r.sum (unknownAt k ts)
  let needed := (found.relations.filter (· ≠ measure)).reverse.foldl (fun (rs, seen) r =>
    let others := rs.filter (· ≠ r)
    if (Knowledge.why (M := Page.M p) K₀ ((measure :: others).map sum) about pairs (sum r)).isSome then (others, seen) else (rs, seen)) ((found.relations.filter (· ≠ measure)), ())
  let relations := measure :: needed.1
  -- which values the rounds can speak of: those that are made of such values again
  let isPlace (v : Val sorts) : Option Nat := placeOf? k ts v
  let plain (i : Nat) : Bool := match (ts[i]?.map fun t => t.shape : Option Shape) with | some .any | some .hidden | none => false | _ => true
  let mut reads := (List.range ts.size).filter plain
  for _ in [0:ts.size] do
    let now := reads
    reads := now.filter fun i => nexts.all fun n => match ts[i]?.bind fun t => madeFrom p n.known (n.state.at t.spot) with
      | some vs => vs.all fun v => isOlder k v || (isPlace v).any now.contains
      | none => false
  let asked ← (found.way.uses false).mapM fun v => match nexts.findSome? fun n => madeFrom p n.known v with
    | some vs => .ok vs
    | none => .error "a round asks for something that no operation gives"
  let given := nexts.flatMap fun n => reads.flatMap fun i => (ts[i]?.bind fun t => madeFrom p n.known (n.state.at t.spot)).getD []
  let inOrder := once (asked.flatten ++ given)
  let order := (inOrder.filterMap isPlace).filter reads.contains
  let order := order ++ reads.filter (!order.contains ·)
  let others := (List.range ts.size).filter (!order.contains ·)
  let fixed := inOrder.filter (isOlder k)
  let final := (order ++ others).filterMap (ts[·]?)
  let moved (i : Nat) : Nat := ((order ++ others).idxOf? i).getD 0
  let relations := relations.map fun r => { r with terms := r.terms.map fun (c, x) => (c, match x with | .inl i => .inl (moved i) | .inr v => .inr v) }
  -- the states in which a round can begin
  let olds := (List.range L.size).filter (!live.contains ·)
  let shapes := final.map (·.shape) ++ List.replicate (2 * olds.length) .any
  let K₁ := Knowledge.opening (M := Page.M p) K (numbered k shapes)
  let now := unknownAt k final.toArray
  let facts := relations.map (·.sum now)
  let places := final.zipIdx.map fun (t, i) => (t.spot, standsAt (k + i, t.shape))
  let size := a.store.size
  let firsts := final.map (·.first)
  let (begin₀, old₀) ← openAll size (k + final.length) a olds
  let first ← beginning p K [] pairs (aboutFirst p K k firsts) (firsts ++ old₀) shapes relations 0 false now
  let mut states : Array (List (Spot × Val sorts)) := #[begin₀]
  let mut rounds : Array RoundTree := #[]
  for _ in [0:12] do
    let some state := states[rounds.size]? | break
    let way := ((explore (p := p) P t facts found.older k pairs K₁ (k + shapes.length) (a.placed (places ++ state)) roundQuestions true).run roundMost).1
    let (tree, states') ← (treeOf size olds shapes final relations facts found.older now way).run states
    states := states'
    rounds := rounds.push tree
  if rounds.size < states.size then throw "a round begins in too many states"
  return { shapes, reads := order.length, fixed, states := states.toList.map (places ++ ·), facts, first, rounds := rounds.toList }
where
  /-- What a round does, with the reasons for all that has to hold where the next one begins. -/
  treeOf (size : Nat) (olds : List Nat) (shapes : List Shape) (final : List Turns) (relations : List Relation) (facts : List (Linear sorts)) (older : List (Val sorts)) (now : Nat → Val sorts) :
      Way → StateT (Array (List (Spot × Val sorts))) (Except String) RoundTree
    | .go n rest => return .go n (← treeOf size olds shapes final relations facts older now rest)
    | .term made rest => return .term made (← treeOf size olds shapes final relations facts older now rest)
    | .ask op args yes no => return .ask op args (← treeOf size olds shapes final relations facts older now yes) (← treeOf size olds shapes final relations facts older now no)
    | .never about why => return .never about why
    | .left => return .left
    | .stuck why => throw why
    | .again ⟨K', k', w, pairs⟩ => do
      let (state, old) ← openAll size (k + final.length) w olds
      let states ← get
      let i ← match states.toList.findIdx? fun s => decide (s = state) with
        | some i => pure i
        | none => do set (states.push state); pure states.size
      return .again (← beginning p K' facts pairs (older ++ sizedFrom K' k k') (final.map (fun t => w.at t.spot) ++ old) shapes relations i true now)

end

end Facts.Answers
