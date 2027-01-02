import Facts.Data
import Facts.OneRound

/-!
# What a piece of a run does for all data

A `Piece` is a place where a part of a run begins, such as the call of a function: some activations, some contexts, and a few cells behind those of the loaded program (the ground). What is in
them and differs from call to call are unknowns. For each form that these can have there is a `Plan`, which says what the run does: which operations it computes, which questions decide how it
goes on, which pieces it calls, and what it leaves. So the plans of some pieces are a small program over data, and `run` is what that program gives, with a number of steps, and with room for so
many execution contexts (spec 031 DEC-3, DEC-4).

A piece can change cells that it begins with, when it says so, and how they are at the end. So a variable of a closure is something that it gets, and something that it leaves. It can return an object that
it has made, and hand one to another piece.

Of some values it knows nothing at all, and only passes them on. Such a value can be a **thing**: an Array of any length, for example, to which something is pushed. None of its cells is in the store with
unknowns. Beside it stands what is in it, as data, and a step that looks into it, or changes it, is a piece of which a theorem says what it does.

`check` runs the machine once for each form, with unknowns, and compares it with the plan. `pieces_right` is the theorem: when the check says yes and the small program gives something for some
data, then every real run of such a piece comes to its end and leaves values that stand for that, whatever else is in the store and below the piece, and every other cell that was there is as it was.
Whoever made the plans is not trusted.
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

/-- The numbers of the unknowns begin here: no store has as many cells. -/
def unknownsFrom : Nat := 2 ^ 42

/-- Those of values that are only passed on begin here. -/
def opaqueFrom : Nat := 2 ^ 41

/-! ## The small program -/

/-- A value of a run with unknowns, taken apart as far as the run has made it itself. An object that it has made is at `r`, and the List of its private elements at `l`. -/
inductive Made where
  | val (v : Lang)
  | object (r l : Nat) (ps : List (Text × Made))
  | list (r l : Nat) (es : List Made)
deriving Inhabited

/-- Where a piece is called, and with what. -/
structure Call where
  /-- after how many steps -/
  steps : Nat
  /-- which piece -/
  piece : Nat
  /-- what it gets -/
  args : List Made
  /-- how many contexts are below those that it begins with -/
  depth : Nat
  /-- where its own cells are -/
  cells : List Nat
  /-- what these hide from it -/
  hidden : List (Val sorts) := []
  /-- the values that it only passes on -/
  passes : List Lang := []
  /-- the things that it gets, by their numbers here -/
  things : List Nat := []

mutual
/-- What a piece does, from some place on. An unknown has the number that it has in the run with unknowns. -/
inductive Plan where
  /-- The piece comes to its end and leaves these things: first the value that it returns, and then what is in the cells that it may change. -/
  | give (outs : List Made)
  /-- The run goes on for so many steps. Nothing is known after them that wasn't before. -/
  | go (steps : Nat) (rest : Plan)
  /-- The next unknown is the value of an operation. -/
  | term (t : Term sorts) (rest : Plan)
  /-- It depends on the answer to a question how it goes on. -/
  | ask (op : Op) (args : List (Val sorts)) (yes no : Plan)
  /-- A piece is called. How it goes on depends on the form of what that leaves. -/
  | call (c : Call) (rest : Plans)
  /-- Nothing is said of what happens here. -/
  | nothing
/-- A plan for each form that some things can have. The first one that fits counts. -/
inductive Plans where
  | none
  | case (fs : List Form) (plan : Plan) (more : Plans)
end

instance : Inhabited Plan := ⟨.nothing⟩
instance : Inhabited Plans := ⟨.none⟩

/-- What a value of the run with unknowns is, when the unknowns are these data. -/
def dataOf (env : List Data) : Val sorts → Option Data
  | .sym r => if unknownsFrom ≤ r then env[r - unknownsFrom]? else some (.val (.sym r))
  | .real x => match marked x with
    | some r => if unknownsFrom ≤ r then env[r - unknownsFrom]? else none
    | none => none
  | v => some (.val v)

/-- The same of some values. -/
def allData (env : List Data) : List (Val sorts) → Option (List Data)
  | [] => some []
  | v :: vs => match dataOf env v, allData env vs with
    | some d, some ds => some (d :: ds)
    | _, _ => none

mutual
/-- The same of a value that is taken apart. -/
def Made.data (env : List Data) : Made → Option Data
  | .val v => dataOf env v.val
  | .object _ _ ps => match partsData env ps with
    | some ds => some (.object ds)
    | none => none
  | .list _ _ es => match madeData env es with
    | some ds => if ds.length ≤ mostLength then some (.list ds) else none
    | none => none
def partsData (env : List Data) : List (Text × Made) → Option (List (Text × Data))
  | [] => some []
  | (s, x) :: ps => match x.data env, partsData env ps with
    | some d, some ds => some ((s, d) :: ds)
    | _, _ => none
def madeData (env : List Data) : List Made → Option (List Data)
  | [] => some []
  | x :: xs => match x.data env, madeData env xs with
    | some d, some ds => some (d :: ds)
    | _, _ => none
end

/-- Some data as the arguments of an operation, when none of them has parts. -/
def asFree : List Data → Option (List (Val sorts))
  | [] => some []
  | .val v :: ds => match isFree v, asFree ds with
    | true, some vs => some (v :: vs)
    | _, _ => none
  | .object _ :: _ | .list _ :: _ | .content _ :: _ => none

/-- What an operation gives, when its arguments are these data. -/
noncomputable def valueOf (p : Profile) (answers : Answers) (env : List Data) (op : Op) (args : List (Val sorts)) : Option (Val sorts) :=
  match allData env args with
  | some ds => match asFree ds with
    | some vs => match op.value (M := withAnswers p answers) vs with
      | some w => if isFree w then some w else none
      | none => none
    | none => none
  | none => none

/-- Something whose cells aren't in the store with unknowns, at some place of a run. -/
structure Thing where
  /-- its value: this one of those that are only passed on -/
  value : Nat
  /-- which kind of thing it is -/
  kind : Nat
  /-- the unknown that is what is in it -/
  content : Val sorts

/-- A place where a part of a run begins. Its `vars` unknowns have the numbers from `unknownsFrom` on. -/
structure Piece where
  frames : List (Frame sorts)
  context : List Ref
  /-- cells of the loaded program that aren't as they were when it was loaded, each with its address -/
  state : List (Nat × Cell) := []
  /-- its own cells, which come after those of the ground -/
  cells : List Cell
  vars : Nat
  /-- how many values it only passes on -/
  passes : Nat := 0
  /-- the things that it gets, where what is in each is one of its unknowns -/
  things : List Thing := []
  /-- The cells that it may change, and how they are at the end. Their unknowns are the things that it leaves behind the value that it returns, and have the numbers from `unknownsFrom` on. -/
  changes : List (Nat × Cell) := []
  /-- The things that it may change, by their numbers, and which of the things that it leaves is what is in them at the end. -/
  leaves : List (Nat × Nat) := []
  /-- When the value that it returns is a new thing, its kind. Then the first thing that it leaves is what is in that. -/
  makes : Option Nat := none
  /-- how many of the contexts that it begins with are gone at the end -/
  pops : Nat := 0
  /-- how many contexts it has at most, with those that it begins with, and without those of the pieces that it calls -/
  height : Nat
  /-- how many things it leaves -/
  outs : Nat := 1
  /-- the forms that the unknowns can have, with what happens then -/
  cases : Plans

/-- The addresses of the cells that it may change. -/
def Piece.mine (q : Piece) : List Nat := q.changes.map (·.1)

section
variable (p : Profile) (answers : Answers)

mutual
/-- What a plan gives, when the unknowns are these data. `call` says it of the pieces that it calls: with which room, and for which data. Where the check says yes, every term has a value. What
stands here in the place of one that has none doesn't matter. -/
noncomputable def Plan.run (call : Nat → Nat → List Data → Option (List Data)) (room : Nat) : Plan → List Data → Option (List Data)
  | .give outs, env => madeData env outs
  | .go _ rest, env => rest.run call room env
  | .term t rest, env => rest.run call room (env ++ [match valueOf p answers env t.op t.args with | some w => .val w | none => .object []])
  | .ask op args yes no, env => match valueOf p answers env op args with
    | some (.bool true) => yes.run call room env
    | some (.bool false) => no.run call room env
    | _ => none
  | .call c rest, env => match madeData env c.args with
    | some ds => match call c.piece (room - c.depth) ds with
      | some rs => rest.run call room env rs
      | none => none
    | none => none
  | .nothing, _ => none
/-- The same for the plan whose forms fit to some things. What is at the unknown places of the forms are the next unknowns. -/
noncomputable def Plans.run (call : Nat → Nat → List Data → Option (List Data)) (room : Nat) : Plans → (env things : List Data) → Option (List Data)
  | .none, _, _ => none
  | .case fs plan more, env, ds => match allParts fs ds with
    | some parts => plan.run call room (env ++ parts)
    | none => more.run call room env ds
end

/-- What a piece leaves for some data, in `fuel` calls inside each other, and with room for so many contexts: first the value that it returns, and then what is in the cells that it may change. It
gives nothing where no case fits, where there is no room, and where nothing is said of what happens. `known` says it of pieces whose plans aren't here, such as a function of a page that a library
calls: what these give is a hypothesis, or a theorem from elsewhere. -/
noncomputable def run (known : (i : Nat) → (room : Nat) → List Data → Option (List Data)) (ps : List Piece) : (fuel : Nat) → (i : Nat) → (room : Nat) → List Data → Option (List Data)
  | 0, _, _, _ => none
  | fuel + 1, i, room, ds => match known i room ds with
    | some r => some r
    | none => match ps[i]? with
      | some q => match Nat.ble q.height room with
        | true => q.cases.run p answers (run known ps fuel) room [] ds
        | false => none
      | none => none

/-- Nothing is known from elsewhere. -/
def nothingKnown : (i : Nat) → (room : Nat) → List Data → Option (List Data) := fun _ _ _ => none

end

/-! ## Places -/

/-- A run with unknowns at some place. The next unknown gets the number `next`. When the run has come to its end already, `over` is what it has returned. -/
structure Sit where
  frames : List (Frame sorts)
  context : List Ref
  store : Store
  K : Knowledge sorts
  next : Nat
  passes : Nat := 0
  things : List Thing := []
  over : Option (Val sorts) := none

/-- A kind of things that aren't in the store with unknowns, since nobody knows how large they are: an Array to which something is pushed, for example. -/
structure Kind where
  /-- Whether a value of a real store is such a thing: which cells it's made of, and what is in it. -/
  holds : (B : Filling sorts) → (O : Protos) → (Φ : Heap) → (cell : Nat → Option Cell) → (v : Val sorts) → (cells : List Nat) → (ds : List Data) → Prop
  /-- No other cell makes a difference, and neither does more data. -/
  same : ∀ {B : Filling sorts} {O : Protos} {Φ Φ' : Heap} {cell cell' : Nat → Option Cell} {v : Val sorts} {cells : List Nat} {ds : List Data}, (∀ t c, Φ t = some c → Φ' t = some c) →
    (∀ t ∈ cells, cell' t = cell t) → holds B O Φ cell v cells ds → holds B O Φ' cell' v cells ds

/-- What the pieces have in common: the program, what the loaded program has in the store, the agent, where the prototypes are, for how many steps the run may go on, and which kinds of things there are. -/
structure World (p : Profile) (answers : Answers) where
  P : Machine.Program
  ss : List (Summary (withAnswers p answers))
  ground : Ground
  agent : Ref
  protos : Protos
  budget : Nat
  /-- the kinds of things, which the pieces name by their numbers -/
  kinds : List Kind := []

/-- Values in the place of the first unknowns. -/
def given (vs : List Lang) : Filling sorts where
  addr r := r
  addr_inj h := .inl h
  unknown r := atFrom unknownsFrom vs r

/-- A cell with values in the place of its unknowns. -/
def cellWith (F : Filling sorts) (c : Cell) : Cell where
  kind := c.kind
  fields := F.fields c.fields
  last := (c.elems.toList.map F.val).toArray
  props := .of (.few (c.props.toList.map fun p => (F.key p.1, F.property p.2)))
  bindings := .of (.few (c.bindings.toList.map fun p => (p.1, F.binding p.2)))
  suspended := c.suspended.map F.frame

/-- The same of some cells with addresses. -/
def cellsWith (F : Filling sorts) (cs : List (Nat × Cell)) : List (Nat × Cell) := cs.map fun c => (F.addr c.1, cellWith F c.2)

/-- Whether two cells have the same in them. -/
def sameCell (c d : Cell) : Bool :=
  Nat.beq c.kind d.kind && decide (c.fields = d.fields) && decide (c.elems.toList = d.elems.toList) && decide (c.props.toList = d.props.toList) && decide (c.bindings.toList = d.bindings.toList) &&
    decide (c.suspended = d.suspended)

/-- A store with other cells at some addresses. -/
def put (σ : Store) : List (Nat × Cell) → Store
  | [] => σ
  | (r, c) :: cs => (put σ cs).change (fun _ => c) r

/-- Values in the places of the unknowns, and of the values that are only passed on. -/
def valueAt (vs passes : List Lang) (r : Nat) : Option Lang := if unknownsFrom ≤ r then vs[r - unknownsFrom]? else if opaqueFrom ≤ r then passes[r - opaqueFrom]? else none

/-- What is known of them: the shapes of the unknowns, and nothing of the others but that they are values of the language. -/
def shapeAt (shapes : List Shape) (passes : Nat) (r : Nat) : Option Shape :=
  if unknownsFrom ≤ r then shapes[r - unknownsFrom]? else if opaqueFrom ≤ r ∧ r - opaqueFrom < passes then some .any else none

/-- What is known where a piece begins: the shapes of its unknowns. Cells stay as they are, but for those of `mine`. Those from `n` on are the cells of data, and some of these can be one in the real
store. -/
def knownAt (shapes : List Shape) (passes : Nat) (mine : List Nat) (n size : Nat) : Knowledge sorts where
  shape r := shapeAt shapes passes r
  make _ _ := none
  shared := some fun r => Nat.ble n r && Nat.blt r size
  stays := some fun r => Nat.blt r size && !mine.contains r

instance (p : Profile) (answers : Answers) : DecidableEq (Value (withAnswers p answers)) := inferInstanceAs (DecidableEq (Val sorts))

section
variable {p : Profile} {answers : Answers} (W : World p answers)

/-- The store where a piece begins. -/
def storeOf (q : Piece) : Store := grown (put W.ground.store q.state) q.cells

/-- Where a piece begins, whatever its unknowns are. -/
def Piece.sit (q : Piece) : Sit where
  frames := q.frames
  context := q.context
  store := storeOf W q
  K := knownAt (List.replicate q.vars .any) q.passes q.mine (storeOf W q).size (storeOf W q).size
  next := unknownsFrom + q.vars
  passes := q.passes
  things := q.things

/-- Where it begins when they have these forms. -/
def Piece.sitWith (q : Piece) (fs : List Form) : Sit :=
  let n := W.ground.store.size + q.cells.length
  let bs := buildEach W.protos n unknownsFrom fs
  let F := given (bs.map (·.val))
  let store := grown (grown (put W.ground.store (cellsWith F q.state)) (q.cells.map (cellWith F))) (bs.flatMap (·.cells))
  let shapes := bs.flatMap (·.shapes)
  { frames := q.frames.map F.frame, context := q.context, store, K := knownAt shapes q.passes q.mine n store.size, next := unknownsFrom + shapes.length, passes := q.passes
    things := q.things.map fun t => { t with content := F.val t.content } }

/-- As something that can run. -/
def Sit.conf (s : Sit) (agent : Ref) : Config (withAnswers p answers) nobody := ⟨s.frames, s.context, agent, s.store, (), 0⟩

/-- Whether no address leads out of a place, when none leads out of an earlier store. -/
def Sit.whole (s : Sit) (agent : Ref) (seen : Store) : Bool :=
  withinSince s.K seen s.store && s.frames.all (s.K.withinFrame s.store.size) && s.context.all (fun r => Nat.blt r s.store.size) && Nat.blt agent s.store.size && Nat.ble s.store.size opaqueFrom &&
    Nat.ble s.passes opaqueFrom

/-- Whether a value is an unknown of which something is known, or has only addresses of the ground in it. -/
def says (K : Knowledge sorts) (m : Nat) : Val sorts → Bool
  | .sym r => if unknownsFrom ≤ r then (K.shape r).isSome else Nat.blt r m
  | .real x => match marked x with
    | some r => Nat.ble unknownsFrom r && (K.marks r).isKnown
    | none => false
  | v => (Knowledge.nothing (S := sorts)).within m v

/-! ### What the run has made -/

/-- The value itself. -/
def Made.value : Made → Lang
  | .val v => v
  | .object r _ _ | .list r _ _ => ⟨.obj r, rfl⟩

mutual
/-- The addresses of the cells that it is made of. -/
def Made.cells : Made → List Nat
  | .val _ => []
  | .object r l ps => r :: l :: partsCells ps
  | .list r l es => r :: l :: madeCells es
def partsCells : List (Text × Made) → List Nat
  | [] => []
  | (_, x) :: ps => x.cells ++ partsCells ps
def madeCells : List Made → List Nat
  | [] => []
  | x :: xs => x.cells ++ madeCells xs
end

/-- Whether the store has such a cell at an address. -/
def hasCell (σ : Store) (r : Nat) (c : Cell) : Bool := match σ.cell? r with
  | some d => sameCell c d
  | none => false

mutual
/-- Whether the cells are there, have exactly that in them, and come after the first `n` ones, and whether its other values are unknowns or of the ground. -/
def Made.isThere (K : Knowledge sorts) (σ : Store) (n : Nat) : Made → Bool
  | .val v => says K W.ground.store.size v.val
  | .object r l ps => Nat.ble n r && Nat.ble n l && hasCell σ r (objectCell (objectFields W.protos.object l) (named (ps.map fun p => (p.1, p.2.value)))) && hasCell σ l listCell.cell && partsThere K σ n ps
  | .list r l es => Nat.ble n r && Nat.ble n l && hasCell σ r (objectCell (arrayFields W.protos.array l) (elements (es.map Made.value))) && hasCell σ l listCell.cell && madeThere K σ n es
def partsThere (K : Knowledge sorts) (σ : Store) (n : Nat) : List (Text × Made) → Bool
  | [] => true
  | (_, x) :: ps => x.isThere K σ n && partsThere K σ n ps
def madeThere (K : Knowledge sorts) (σ : Store) (n : Nat) : List Made → Bool
  | [] => true
  | x :: xs => x.isThere K σ n && madeThere K σ n xs
end

/-! ## The check -/

/-- Where the run comes to from a place. With `steps` it is the place after so many steps, and without them the end of the piece. -/
def Sit.go (height : Nat) (steps : Option Nat) (s : Sit) : Option (Halted p answers) :=
  match s.over with
  | some v => some (.over v s.context s.store)
  | none => inside s.K W.ss W.P (fun c => match steps with | some n => Nat.beq c.steps n | none => false) height W.budget s.store (s.conf W.agent)

/-- The cells that a piece begins with, where the caller has them: each at an address of its own behind the ground. -/
def areApart (m size : Nat) (cells : List Nat) : Bool := cells.all (fun r => Nat.ble m r && Nat.blt r size) && decide cells.Nodup && Nat.ble m size

theorem areApart_fresh {m size : Nat} {cells : List Nat} (h : areApart m size cells = true) : Fresh (.same : Filling sorts) m m size cells := by
  simp only [areApart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨h.2, fun _ hr => hr, h.1.1, h.1.2, fun _ => rfl⟩

/-- From the place where a piece begins to the one of its caller: where its cells are, what its unknowns are and the values that it only passes on, and what its cells hide. -/
def enters {m size : Nat} {cells : List Nat} (h : areApart m size cells = true) (args passes : List Lang) (hidden : List (Val sorts)) : Filling sorts where
  addr r := moreAddr (fun r => r) m size cells r
  addr_inj e := .inl ((areApart_fresh h).inj e)
  unknown r := valueAt args passes r
  marks r := hidden[r]?.bind thing?

/-- Whether the cells of a piece are those of the caller there. -/
def cellsFit (q : Piece) (F : Filling sorts) (cells : List Nat) (σ : Store) : Bool :=
  changed W.ground.store σ (fun r => Nat.ble W.ground.store.size r || q.state.any fun s => Nat.beq s.1 r) && Nat.beq cells.length q.cells.length &&
    ((List.range q.cells.length).all fun j => match q.cells[j]?, cells[j]? with
      | some c, some r => atFits F (W.ground.store.size + j) (some c) (σ.cell? r)
      | _, _ => false) &&
    q.state.all fun s => Nat.blt s.1 W.ground.store.size && atFits F s.1 ((storeOf W q).cell? s.1) (σ.cell? s.1)

/-- Whether a piece may change the thing with the number `i`: one that it has made, or that it says it changes. -/
def Piece.mayChange (q : Piece) (i : Nat) : Bool := Nat.ble q.things.length i || q.leaves.any fun l => Nat.beq l.1 i

/-- Whether the thing `t`, which a piece gets, is the thing `t'` of its caller, and is given what is in that. -/
def sameThing (c : Call) (t t' : Thing) : Bool :=
  (match c.passes[t.value]? with | some v => decide (v.val = .sym (opaqueFrom + t'.value)) | none => false) && Nat.beq t.kind t'.kind &&
    match t.content with
    | .sym r => Nat.ble unknownsFrom r && match c.args[r - unknownsFrom]? with | some (.val v) => decide (v.val = t'.content) | _ => false
    | _ => false

/-- Whether the things of the piece `e` are different ones of its caller `q`, and whether that one may change those that the piece changes. -/
def thingsFit (q e : Piece) (c : Call) (things : List Thing) : Bool :=
  Nat.beq c.things.length e.things.length && decide c.things.Nodup && (List.range e.things.length).all fun i => match e.things[i]?, c.things[i]? with
    | some t, some j => match things[j]? with
      | some t' => sameThing c t t' && (!(e.leaves.any fun l => Nat.beq l.1 i) || q.mayChange j)
      | none => false
    | _, _ => false

/-- Whether the piece `e` begins at a place of its caller `q`, and what is below it there. The caller may change the cells that the piece changes, and doesn't hand out the piece's own cells as data. -/
def beginsAt (q e : Piece) (c : Call) (s : Sit) : Option (Filling sorts × List (Frame sorts)) :=
  if h : areApart W.ground.store.size s.store.size c.cells = true then
    let F := enters h (c.args.map Made.value) c.passes c.hidden
    let own : List (Frame sorts) := s.frames.take e.frames.length
    let want : List (Frame sorts) := onto (M := withAnswers p answers) (returnsTo (M := withAnswers p answers) own 0) [] (e.frames.map F.frame)
    let gone := madeCells c.args
    match decide (own = want) && decide (s.context.take e.context.length = e.context.map F.addr) &&
      Nat.beq (s.context.length) (e.context.length + c.depth) && Nat.beq c.args.length e.vars && cellsFit W e F c.cells s.store && c.cells.all (fun r => !s.K.shares r && !gone.contains r) &&
      e.mine.all (fun r => !s.K.fixes (F.addr r)) && Nat.beq c.passes.length e.passes && c.passes.all (fun v => s.K.within s.store.size v.val) && thingsFit q e c s.things with
    | true => some (F, s.frames.drop e.frames.length)
    | false => none
  else none

/-- Which thing of the piece, if it changes it, is the thing `j` of the caller, and which value says what is in it at the end. -/
def changedAs (e : Piece) (c : Call) (j : Nat) : Option (Nat × Nat) := e.leaves.find? fun l => match c.things[l.1]? with | some k => Nat.beq k j | none => false

/-- A thing of the caller after a call, when the piece has left these values. -/
def changedThing (e : Piece) (c : Call) (bs : List Built) (j : Nat) (t : Thing) : Thing :=
  match changedAs e c j with
  | some l => match bs[l.2]? with
    | some b => { t with content := b.val.val }
    | none => t
  | none => t

/-- What a piece returns, in a normal completion, when what it has left has these forms: the first one, or a new thing. -/
def Sit.value (s : Sit) (e : Piece) (fs : List Form) : Val sorts :=
  .completion n%"normal" (match e.makes with
    | some _ => .sym (opaqueFrom + s.passes)
    | none => match buildEach W.protos s.store.size s.next fs with | b :: _ => b.val.val | [] => .undefined) (.enum n%"empty")

/-- The place behind a call, when what the piece has left has these forms. Its value is in the local `d` of the activation below, in a normal completion. When none is below, the piece that called has
come to its end, too. `S` says where the cells of the piece are. What it was given is data from now on. -/
def Sit.back (s : Sit) (e : Piece) (S : Filling sorts) (c : Call) (d : Nat) (rest : List (Frame sorts)) (fs : List Form) : Sit :=
  let bs := buildEach W.protos s.store.size s.next fs
  let value := s.value W e fs
  let T : Filling sorts := { addr := S.addr, shared := S.shared, addr_inj := S.addr_inj, unknown := fun r => if unknownsFrom ≤ r then ((bs.drop 1).map (·.val))[r - unknownsFrom]? else S.unknown r, marks := S.marks }
  let store := grown (put s.store (cellsWith T e.changes)) (bs.flatMap (·.cells))
  let shapes := bs.flatMap (·.shapes)
  let gone := madeCells c.args
  let isNew := fun (r : Nat) => Nat.ble s.store.size r && Nat.blt r store.size
  let more := match e.makes with | some _ => 1 | none => 0
  { frames := match rest with | .alg a pc L dst :: fs => .alg a pc (setLocal L d value) dst :: fs | fs => fs
    context := s.context.drop e.pops
    store
    K := { s.K with
      shape := fun r => match atFrom s.next shapes r with | some s => some s | none => match atFrom (opaqueFrom + s.passes) (List.replicate more Shape.any) r with | some s => some s | none => s.K.shape r
      shared := some fun r => s.K.shares r || gone.contains r || isNew r
      stays := some fun r => s.K.fixes r || isNew r }
    next := s.next + shapes.length
    passes := s.passes + more
    things := s.things.mapIdx (changedThing e c bs) ++ (match e.makes with | some kind => [{ value := s.passes, kind, content := match bs with | b :: _ => b.val.val | [] => .undefined }] | none => [])
    over := match rest with | [] => some value | _ => none }

/-- Whether the activations below a call make no difference to it, whatever the unknowns are. -/
def isQuiet (P : Machine.Program) (fs : List (Frame sorts)) : Bool :=
  quiet (M := withAnswers p answers) P fs && fs.all fun f => match aliasOf (M := withAnswers p answers) P n%"catchEnv" f with | .real _ => false | _ => true

/-- Whether what is below a call is an activation that gets its value, or nothing at all. -/
def isCaller : List (Frame sorts) → Bool
  | [] | .alg _ _ _ _ :: _ => true
  | _ => false

/-- Whether none of these is the key of a property of the cell at an address. -/
def isNoKey (σ : Store) (gone : List Nat) (r : Nat) : Bool := match σ.cell? r with
  | some c => c.props.toList.all fun p => match p.1 with | .sym t => !gone.contains t | .str _ => true
  | none => true

/-- The same for all cells that came after the ground, and for some others. -/
def areNoKeys (m : Nat) (σ : Store) (others : List (Nat × Cell)) (gone : List Nat) : Bool :=
  gone.isEmpty || (others.all (fun c => isNoKey σ gone c.1) && (List.range (σ.size - m)).all fun k => isNoKey σ gone (m + k))

mutual
/-- Whether the run with unknowns does what a plan says, from a place of the piece `q` on. The piece has `n` cells with those of the ground, and then come those of what it gets. -/
def check (ps : List Piece) (q : Piece) (n : Nat) : Plan → Sit → Bool
  | .nothing, _ => true
  | .go steps rest, s => match s.go W q.height (some steps) with
    | some (.sees c) =>
      let s₁ : Sit := { s with frames := c.frames, context := c.context, store := c.store }
      s₁.whole W.agent s.store && check ps q n rest s₁
    | _ => false
  | .term t rest, s => s.over.isNone && Term.fits (M := withAnswers p answers) s.K t && Nat.beq t.ref s.next && t.args.all (says s.K W.ground.store.size) &&
      check ps q n rest { s with K := Knowledge.also (M := withAnswers p answers) s.K t, next := s.next + 1 }
  | .ask op args yes no, s => (match Knowledge.shapesOf (M := withAnswers p answers) s.K args with | some ss => op.asks ss | none => false) && args.all (says s.K W.ground.store.size) &&
      check ps q n yes { s with K := Knowledge.assume (M := withAnswers p answers) s.K op args true } && check ps q n no { s with K := Knowledge.assume (M := withAnswers p answers) s.K op args false }
  | .give outs, s => match s.go W q.height none with
    | some (.over u cx σ) => (match outs with | out :: _ => decide (u = .completion n%"normal" out.value.val (.enum n%"empty")) | [] => false) && decide (cx = q.context.drop q.pops) &&
        Nat.beq outs.length q.outs && madeThere W s.K σ n outs && (q.changes.all fun c => hasCell σ c.1 (cellWith (given ((outs.drop 1).map Made.value)) c.2)) &&
          q.leaves.all fun l => match q.things[l.1]?, s.things[l.1]?, outs[l.2]? with
            | some t, some t', some (.val v) => Nat.beq t.value t'.value && Nat.beq t.kind t'.kind && decide (v.val = t'.content)
            | _, _, _ => false
    | _ => false
  | .call c rest, s => match s.go W q.height (some c.steps), ps[c.piece]? with
    | some (.sees x), some e =>
      let s₁ : Sit := { s with frames := x.frames, context := x.context, store := x.store }
      let gone := madeCells c.args
      s₁.whole W.agent s.store && Nat.ble x.context.length q.height && madeThere W s.K x.store n c.args && areNoKeys W.ground.store.size x.store e.state gone && c.hidden.all (s.K.within x.store.size) &&
        match beginsAt W q e c s₁ with
        | some (S, below) => isQuiet (p := p) (answers := answers) W.P below && isCaller below &&
            checkCases ps q n e.outs (Sit.back W s₁ e S c (returnsTo (M := withAnswers p answers) (x.frames.take e.frames.length) 0) below) x.store rest
        | none => false
    | _, _ => false
/-- The same for each form of `k` things, when the run is at `at_` then. -/
def checkCases (ps : List Piece) (q : Piece) (n k : Nat) (at_ : List Form → Sit) (seen : Store) : Plans → Bool
  | .none => true
  | .case fs plan more => Nat.beq fs.length k && allClosed W.ground.store.size fs && (at_ fs).whole W.agent seen && check ps q n plan (at_ fs) && checkCases ps q n k at_ seen more
end

/-- The same for each form of what the piece gets. -/
def checkForms (ps : List Piece) (q : Piece) : Plans → Bool
  | .none => true
  | .case fs plan more => Nat.beq fs.length q.vars && allClosed W.ground.store.size fs && (q.sitWith W fs).whole W.agent W.ground.store && check W ps q (storeOf W q).size plan (q.sitWith W fs) &&
      checkForms ps q more

/-- Whether there is no plan. -/
def Plans.isNone : Plans → Bool
  | .none => true
  | .case _ _ _ => false

/-- Whether the run with unknowns does what the plans of a piece say, for each form of its unknowns. Only a piece without plans can return a new thing: what that does is known from elsewhere. -/
def checkPiece (ps : List Piece) (q : Piece) : Bool :=
  W.protos.isIn W.ground.store.size && Nat.blt W.agent W.ground.store.size && (q.sit W).whole W.agent W.ground.store && Nat.ble q.pops q.context.length && decide (q.mine.Nodup) &&
    (q.changes.all fun c => Nat.blt c.1 (storeOf W q).size && ((storeOf W q).cell? c.1).isSome &&
      withinCell { knownAt (List.replicate (q.outs - 1) .any) q.passes [] 0 0 with shared := none } (storeOf W q).size c.2) && q.things.all (fun t => Nat.blt t.value q.passes) &&
    (q.makes.isNone || q.cases.isNone) && checkForms W ps q q.cases

end

end Facts.Pieces
