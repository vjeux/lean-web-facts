import Facts.Data
import Facts.OneRound

/-!
# What a piece of a run does for all data

A `Piece` is a place where a part of a run begins, such as the call of a function: some activations, some contexts, and a few cells behind those of the loaded program (the ground). What is in
them and differs from call to call are unknowns. For each form that these can have there is a `Plan`, which says what the run does: which operations it computes, which questions decide how it
goes on, which pieces it calls, and what it leaves. So the plans of some pieces are a small program over data, and `run` is what that program gives, with a number of steps, and with room for so
many execution contexts (spec 031 DEC-3, DEC-4).

A piece can change cells that it begins with, when it says so, and how they are at the end. So an Array that is pushed to, or a variable of a closure, is something that it gets, and something that
it leaves. It can return an object that it has made, and hand one to another piece.

`check` runs the machine once for each form, with unknowns, and compares it with the plan. `pieces_right` is the theorem: when the check says yes and the small program gives something for some
data, then every real run of such a piece comes to its end and leaves values that stand for that, whatever else is in the store and below the piece, and every other cell that was there is as it was.
Whoever made the plans is not trusted.
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

/-- The numbers of the unknowns begin here: no store has as many cells. -/
def unknownsFrom : Nat := 2 ^ 42

/-! ## The small program -/

/-- A value of a run with unknowns, taken apart as far as the run has made it itself. An object that it has made is at `r`, and the List of its private elements at `l`. -/
inductive Made where
  | val (v : Lang)
  | object (r l : Nat) (ps : List (Text × Made))
  | list (r l : Nat) (es : List Made)
deriving Inhabited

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
  /-- After so many steps a piece is called with these things. Then `depth` contexts are below those that the piece begins with, and its own cells are those at `cells`. What these hide from it is
  `hidden`. How it goes on depends on the form of what the piece leaves. -/
  | call (steps : Nat) (i : Nat) (args : List Made) (depth : Nat) (cells : List Nat) (hidden : List (Val sorts)) (rest : Plans)
  /-- Nothing is said of what happens here. -/
  | nothing
/-- A plan for each form that some things can have. The first one that fits counts. -/
inductive Plans where
  | none
  | case (fs : List Form) (plan : Plan) (more : Plans)
end

instance : Inhabited Plan := ⟨.nothing⟩
instance : Inhabited Plans := ⟨.none⟩

/-- Whether a value has no address in it, so that it is the same wherever the cells are. -/
def isFree {S : Sorts} : Val S → Bool
  | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .math _ => true
  | _ => false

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
  | .object _ :: _ | .list _ :: _ => none

/-- What an operation gives, when its arguments are these data. -/
noncomputable def valueOf (p : Profile) (answers : Answers) (env : List Data) (op : Op) (args : List (Val sorts)) : Option (Val sorts) :=
  match allData env args with
  | some ds => match asFree ds with
    | some vs => match op.value (M := withAnswers p answers) vs with
      | some w => if isFree w then some w else none
      | none => none
    | none => none
  | none => none

/-- A place where a part of a run begins. Its `vars` unknowns have the numbers from `unknownsFrom` on. -/
structure Piece where
  frames : List (Frame sorts)
  context : List Ref
  /-- cells of the loaded program that aren't as they were when it was loaded, each with its address -/
  state : List (Nat × Cell) := []
  /-- its own cells, which come after those of the ground -/
  cells : List Cell
  vars : Nat
  /-- The cells that it may change, and how they are at the end. Their unknowns are the things that it leaves behind the value that it returns, and have the numbers from `unknownsFrom` on. -/
  changes : List (Nat × Cell) := []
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
  | .call _ i args depth _ _ rest, env => match madeData env args with
    | some ds => match call i (room - depth) ds with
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
  over : Option (Val sorts) := none

/-- What the pieces have in common: the program, what the loaded program has in the store, the agent, where the prototypes are, and for how many steps the run may go on. -/
structure World (p : Profile) (answers : Answers) where
  P : Machine.Program
  ss : List (Summary (withAnswers p answers))
  ground : Ground
  agent : Ref
  protos : Protos
  budget : Nat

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

/-- What is known where a piece begins: the shapes of its unknowns. Cells stay as they are, but for those of `mine`. Those from `n` on are the cells of data, and some of these can be one in the real
store. -/
def knownAt (shapes : List Shape) (mine : List Nat) (n size : Nat) : Knowledge sorts where
  shape r := atFrom unknownsFrom shapes r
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
  K := knownAt (List.replicate q.vars .any) q.mine (storeOf W q).size (storeOf W q).size
  next := unknownsFrom + q.vars

/-- Where it begins when they have these forms. -/
def Piece.sitWith (q : Piece) (fs : List Form) : Sit :=
  let n := W.ground.store.size + q.cells.length
  let bs := buildEach W.protos n unknownsFrom fs
  let F := given (bs.map (·.val))
  let store := grown (grown (put W.ground.store (cellsWith F q.state)) (q.cells.map (cellWith F))) (bs.flatMap (·.cells))
  let shapes := bs.flatMap (·.shapes)
  { frames := q.frames.map F.frame, context := q.context, store, K := knownAt shapes q.mine n store.size, next := unknownsFrom + shapes.length }

/-- As something that can run. -/
def Sit.conf (s : Sit) (agent : Ref) : Config (withAnswers p answers) nobody := ⟨s.frames, s.context, agent, s.store, (), 0⟩

/-- Whether no address leads out of a place, when none leads out of an earlier store. -/
def Sit.whole (s : Sit) (agent : Ref) (seen : Store) : Bool :=
  withinSince s.K seen s.store && s.frames.all (s.K.withinFrame s.store.size) && s.context.all (fun r => Nat.blt r s.store.size) && Nat.blt agent s.store.size && Nat.ble s.store.size unknownsFrom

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

/-- From the place where a piece begins to the one of its caller: where its cells are, what its unknowns are, and what its cells hide. -/
def enters {m size : Nat} {cells : List Nat} (h : areApart m size cells = true) (args : List Lang) (hidden : List (Val sorts)) : Filling sorts where
  addr r := moreAddr (fun r => r) m size cells r
  addr_inj e := .inl ((areApart_fresh h).inj e)
  unknown r := atFrom unknownsFrom args r
  marks r := hidden[r]?.bind thing?

/-- Whether the cells of a piece are those of the caller there. -/
def cellsFit (q : Piece) (F : Filling sorts) (cells : List Nat) (σ : Store) : Bool :=
  changed W.ground.store σ (fun r => Nat.ble W.ground.store.size r || q.state.any fun s => Nat.beq s.1 r) && Nat.beq cells.length q.cells.length &&
    ((List.range q.cells.length).all fun j => match q.cells[j]?, cells[j]? with
      | some c, some r => atFits F (W.ground.store.size + j) (some c) (σ.cell? r)
      | _, _ => false) &&
    q.state.all fun s => Nat.blt s.1 W.ground.store.size && atFits F s.1 ((storeOf W q).cell? s.1) (σ.cell? s.1)

/-- Whether a piece begins at a place of its caller, and what is below it there: with these arguments, when `depth` contexts are below those of the piece. The caller may change the cells that the piece
changes, and doesn't hand out the piece's own cells as data. -/
def beginsAt (q : Piece) (args : List Lang) (depth : Nat) (cells : List Nat) (hidden : List (Val sorts)) (gone : List Nat) (s : Sit) : Option (Filling sorts × List (Frame sorts)) :=
  if h : areApart W.ground.store.size s.store.size cells = true then
    let F := enters h args hidden
    let own : List (Frame sorts) := s.frames.take q.frames.length
    let want : List (Frame sorts) := onto (M := withAnswers p answers) (returnsTo (M := withAnswers p answers) own 0) [] (q.frames.map F.frame)
    match decide (own = want) && decide (s.context.take q.context.length = q.context.map F.addr) &&
      Nat.beq (s.context.length) (q.context.length + depth) && Nat.beq args.length q.vars && cellsFit W q F cells s.store && cells.all (fun r => !s.K.shares r && !gone.contains r) &&
      q.mine.all (fun r => !s.K.fixes (F.addr r)) with
    | true => some (F, s.frames.drop q.frames.length)
    | false => none
  else none

/-- The place behind a call, when what the piece has left has these forms. Its value is in the local `d` of the activation below, in a normal completion. When none is below, the piece that called has
come to its end, too. `S` says where the cells of the piece are, and `gone` which cells are data from now on. -/
def Sit.back (s : Sit) (e : Piece) (S : Filling sorts) (gone : List Nat) (d : Nat) (rest : List (Frame sorts)) (fs : List Form) : Sit :=
  let bs := buildEach W.protos s.store.size s.next fs
  let value : Val sorts := .completion n%"normal" (match bs with | b :: _ => b.val.val | [] => .undefined) (.enum n%"empty")
  let T : Filling sorts := { addr := S.addr, shared := S.shared, addr_inj := S.addr_inj, unknown := fun r => atFrom unknownsFrom ((bs.drop 1).map (·.val)) r, marks := S.marks }
  let store := grown (put s.store (cellsWith T e.changes)) (bs.flatMap (·.cells))
  let shapes := bs.flatMap (·.shapes)
  let isNew := fun (r : Nat) => Nat.ble s.store.size r && Nat.blt r store.size
  { frames := match rest with | .alg a pc L dst :: fs => .alg a pc (setLocal L d value) dst :: fs | fs => fs
    context := s.context.drop e.pops
    store
    K := { s.K with
      shape := fun r => match atFrom s.next shapes r with | some s => some s | none => s.K.shape r
      shared := some fun r => s.K.shares r || gone.contains r || isNew r
      stays := some fun r => s.K.fixes r || isNew r }
    next := s.next + shapes.length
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
        Nat.beq outs.length q.outs && madeThere W s.K σ n outs && q.changes.all fun c => hasCell σ c.1 (cellWith (given ((outs.drop 1).map Made.value)) c.2)
    | _ => false
  | .call steps i args depth cells hidden rest, s => match s.go W q.height (some steps), ps[i]? with
    | some (.sees c), some e =>
      let s₁ : Sit := { s with frames := c.frames, context := c.context, store := c.store }
      let gone := madeCells args
      s₁.whole W.agent s.store && Nat.ble c.context.length q.height && madeThere W s.K c.store n args && areNoKeys W.ground.store.size c.store e.state gone && hidden.all (s.K.within c.store.size) &&
        match beginsAt W e (args.map Made.value) depth cells hidden gone s₁ with
        | some (S, below) => isQuiet (p := p) (answers := answers) W.P below && isCaller below &&
            checkCases ps q n e.outs (Sit.back W s₁ e S gone (returnsTo (M := withAnswers p answers) (c.frames.take e.frames.length) 0) below) c.store rest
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

/-- Whether the run with unknowns does what the plans of a piece say, for each form of its unknowns. -/
def checkPiece (ps : List Piece) (q : Piece) : Bool :=
  W.protos.isIn W.ground.store.size && Nat.blt W.agent W.ground.store.size && (q.sit W).whole W.agent W.ground.store && Nat.ble q.pops q.context.length && decide (q.mine.Nodup) &&
    (q.changes.all fun c => Nat.blt c.1 (storeOf W q).size && ((storeOf W q).cell? c.1).isSome &&
      withinCell { knownAt (List.replicate (q.outs - 1) .any) [] 0 0 with shared := none } (storeOf W q).size c.2) && checkForms W ps q q.cases

end

end Facts.Pieces
