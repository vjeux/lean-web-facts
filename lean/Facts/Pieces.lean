import Facts.Data
import Facts.OneRound

/-!
# What a piece of a run does for all data

A `Piece` is a place where a part of a run begins, such as the call of a function: some activations, a context, and a few cells behind those of the loaded program (the ground). What it gets
are unknowns. For each form that they can have there is a `Plan`, which says what the run does: which operations it computes, which questions decide how it goes on, which pieces it calls,
and what it gives back. So the plans of some pieces are a small program over data, and `run` is what that program gives, with a number of steps, and with room for so many execution contexts
(spec 031 DEC-3, DEC-4).

`check` runs the machine once for each form, with unknowns, and compares it with the plan. `pieces_right` is the theorem: when the check says yes and the small program gives a result for some
data, then every real run of such a piece comes to its end and gives a value that stands for this result, whatever else is in the store and below the piece, and all that was there is as it was.
Whoever made the plans is not trusted.
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

/-- The numbers of the unknowns begin here: no store has as many cells. -/
def unknownsFrom : Nat := 2 ^ 42

/-! ## The small program -/

/-- What a piece does, from some place on. An unknown has the number that it has in the run with unknowns. -/
inductive Plan where
  /-- The piece comes to its end with this value. -/
  | give (v : Val sorts)
  /-- The next unknown is the value of an operation. -/
  | term (t : Term sorts) (rest : Plan)
  /-- It depends on the answer to a question how it goes on. -/
  | ask (op : Op) (args : List (Val sorts)) (yes no : Plan)
  /-- A piece is called with these values, and the next unknown is what it gives back. Then `depth` contexts are below the one that the piece begins with, and the cells that it begins with are
  those at `cells`. What these hide from it is `hidden`. -/
  | call (i : Nat) (args : List Lang) (depth : Nat) (cells : List Nat) (hidden : List (Val sorts)) (rest : Plan)
  /-- Nothing is said of what happens here. -/
  | nothing
deriving Inhabited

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

/-- Some data as the arguments of an operation, when none of them is an object. -/
def asFree : List Data → Option (List (Val sorts))
  | [] => some []
  | .val v :: ds => match isFree v, asFree ds with
    | true, some vs => some (v :: vs)
    | _, _ => none
  | .object _ :: _ => none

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
  /-- its own cells, which come after those of the ground -/
  cells : List Cell
  vars : Nat
  /-- how many contexts it has at most, with those that it begins with, and without those of the pieces that it calls -/
  height : Nat
  /-- what is known of the value that it gives back -/
  gives : Shape
  /-- the forms that the unknowns can have, with what happens then -/
  cases : List (List Form × Plan)

/-- What is at the unknown places of some forms, when each thing has its form. -/
def allParts : List Form → List Data → Option (List Data)
  | [], [] => some []
  | f :: fs, d :: ds => match f.parts d, allParts fs ds with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | _, _ => none

/-- The first case whose forms fit. -/
def firstOf : List (List Form × Plan) → List Data → Option (List Data × Plan)
  | [], _ => none
  | (fs, plan) :: cases_, ds => match allParts fs ds with
    | some parts => some (parts, plan)
    | none => firstOf cases_ ds

section
variable (p : Profile) (answers : Answers)

/-- What a plan gives, when the unknowns are these data. `call` says it of the pieces that it calls: with which room, and for which data. Where the check says yes, every term has a value. What
stands here in the place of one that has none doesn't matter. -/
noncomputable def Plan.run (call : Nat → Nat → List Data → Option Data) (room : Nat) : Plan → List Data → Option Data
  | .give v, env => dataOf env v
  | .term t rest, env => rest.run call room (env ++ [match valueOf p answers env t.op t.args with | some w => .val w | none => .object []])
  | .ask op args yes no, env => match valueOf p answers env op args with
    | some (.bool true) => yes.run call room env
    | some (.bool false) => no.run call room env
    | _ => none
  | .call i args depth _ _ rest, env => match allData env (args.map (·.val)) with
    | some ds => match call i (room - depth) ds with
      | some d => rest.run call room (env ++ [d])
      | none => none
    | none => none
  | .nothing, _ => none

/-- What a piece gives for some data, in `fuel` calls inside each other, and with room for so many contexts. It gives nothing where no case fits, where there is no room, and where nothing is
said of what happens. `known` says it of pieces whose plans aren't here, such as a function of a page that a library calls: what these give is a hypothesis, or a theorem from elsewhere. -/
noncomputable def run (known : (i : Nat) → (room : Nat) → List Data → Option Data) (ps : List Piece) : (fuel : Nat) → (i : Nat) → (room : Nat) → List Data → Option Data
  | 0, _, _, _ => none
  | fuel + 1, i, room, ds => match known i room ds with
    | some r => some r
    | none => match ps[i]? with
      | some q => match Nat.ble q.height room, firstOf q.cases ds with
        | true, some (env, plan) => plan.run p answers (run known ps fuel) room env
        | _, _ => none
      | none => none

/-- Nothing is known from elsewhere. -/
def nothingKnown : (i : Nat) → (room : Nat) → List Data → Option Data := fun _ _ _ => none

end

/-! ## The check -/

/-- A run with unknowns at some place. The next unknown gets the number `next`. -/
structure Sit where
  frames : List (Frame sorts)
  context : List Ref
  store : Store
  K : Knowledge sorts
  next : Nat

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

/-- What stands for some forms, one after the other. -/
def buildEach (O : Protos) (n k : Nat) : List Form → List Built
  | [] => []
  | f :: fs => let b := f.build O n k; b :: buildEach O (n + b.cells.length) (k + b.shapes.length) fs

/-- What is known where a piece begins: the shapes of its unknowns. All cells stay as they are. Those from `n` on are the cells of data, and some of these can be one in the real store. -/
def knownAt (shapes : List Shape) (n size : Nat) : Knowledge sorts where
  shape r := atFrom unknownsFrom shapes r
  make _ _ := none
  shared := some fun r => Nat.ble n r && Nat.blt r size
  stays := some fun r => Nat.blt r size

instance (p : Profile) (answers : Answers) : DecidableEq (Value (withAnswers p answers)) := inferInstanceAs (DecidableEq (Val sorts))

section
variable {p : Profile} {answers : Answers} (W : World p answers)

/-- The store where a piece begins. -/
def storeOf (q : Piece) : Store := grown W.ground.store q.cells

/-- Where a piece begins, whatever its unknowns are. -/
def Piece.sit (q : Piece) : Sit where
  frames := q.frames
  context := q.context
  store := storeOf W q
  K := knownAt (List.replicate q.vars .any) (storeOf W q).size (storeOf W q).size
  next := unknownsFrom + q.vars

/-- Where it begins when they have these forms. -/
def Piece.sitWith (q : Piece) (fs : List Form) : Sit :=
  let n := W.ground.store.size + q.cells.length
  let bs := buildEach W.protos n unknownsFrom fs
  let F := given (bs.map (·.val))
  let store := grown (grown W.ground.store (q.cells.map (cellWith F))) (bs.flatMap (·.cells))
  let shapes := bs.flatMap (·.shapes)
  { frames := q.frames.map F.frame, context := q.context, store, K := knownAt shapes n store.size, next := unknownsFrom + shapes.length }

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

/-- Whether a value has a shape, whatever the unknowns are. -/
def isShaped (K : Knowledge sorts) (s : Shape) (v : Val sorts) : Bool :=
  match Knowledge.shapeOf (M := withAnswers p answers) K v with
  | some s' => s'.le s
  | none => match s with
    | .any => v.isLanguageValue
    | _ => false

/-- The steps where a piece of the list is called: the next step is the first one of the activations with which one begins. -/
def isCall (ps : List Piece) (c : Config (withAnswers p answers) nobody) : Bool :=
  ps.any fun q => match q.frames, c.frames with
    | .alg a pc L _ :: _, .alg b qc L' _ :: _ => Nat.beq a b && Nat.beq pc qc && (match L[0]?, L'[0]? with | some v, some w => decide (v = w) | _, _ => false)
    | _, _ => false

/-- Where the run comes to from a place. The first place of a piece is the beginning of it, and no call. -/
def Sit.go (ps : List Piece) (height : Nat) (isFirst : Bool) (s : Sit) : Option (Halted p answers) :=
  inside s.K W.ss W.P (fun c => !(isFirst && Nat.beq c.steps 0) && isCall ps c) height W.budget s.store (s.conf W.agent)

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
  changed W.ground.store σ (fun r => Nat.ble W.ground.store.size r) && Nat.beq cells.length q.cells.length &&
    (List.range q.cells.length).all fun j => match q.cells[j]?, cells[j]? with
      | some c, some r => atFits F (W.ground.store.size + j) (some c) (σ.cell? r)
      | _, _ => false

/-- Whether a piece begins at a place of its caller, and what is below it there: with these arguments, when `depth` contexts are below the ones of the piece. -/
def beginsAt (q : Piece) (args : List Lang) (depth : Nat) (cells : List Nat) (hidden : List (Val sorts)) (s : Sit) : Option (List (Frame sorts)) :=
  if h : areApart W.ground.store.size s.store.size cells = true then
    let F := enters h args hidden
    let own : List (Frame sorts) := s.frames.take q.frames.length
    let want : List (Frame sorts) := onto (M := withAnswers p answers) (returnsTo (M := withAnswers p answers) own 0) [] (q.frames.map F.frame)
    match decide (own = want) && decide (s.context.take q.context.length = q.context.map F.addr) &&
      Nat.beq (s.context.length) (q.context.length + depth) && Nat.beq args.length q.vars && cellsFit W q F cells s.store && cells.all (fun r => !s.K.shares r) with
    | true => some (s.frames.drop q.frames.length)
    | false => none
  else none

/-- The place behind a call: its value is a new unknown, in a normal completion. -/
def Sit.back (s : Sit) (shape : Shape) (a : AlgId) (pc : Nat) (L : Array (Val sorts)) (dst d : Nat) (fs : List (Frame sorts)) : Sit :=
  { s with
    frames := .alg a pc (setLocal L d (.completion n%"normal" (.sym s.next) (.enum n%"empty"))) dst :: fs
    K := { s.K with shape := fun r => if (r : Nat) = s.next then some shape else s.K.shape r }
    next := s.next + 1 }

/-- Whether the activations below a call make no difference to it, whatever the unknowns are. -/
def isQuiet (P : Machine.Program) (fs : List (Frame sorts)) : Bool :=
  quiet (M := withAnswers p answers) P fs && fs.all fun f => match aliasOf (M := withAnswers p answers) P n%"catchEnv" f with | .real _ => false | _ => true

/-- Whether the run with unknowns does what a plan says, from a place of the piece `q` on. -/
def check (ps : List Piece) (q : Piece) : Plan → (isFirst : Bool) → Sit → Bool
  | .nothing, _, _ => true
  | .term t rest, b, s => Term.fits (M := withAnswers p answers) s.K t && Nat.beq t.ref s.next && t.args.all (says s.K W.ground.store.size) &&
      check ps q rest b { s with K := Knowledge.also (M := withAnswers p answers) s.K t, next := s.next + 1 }
  | .ask op args yes no, b, s => (match Knowledge.shapesOf (M := withAnswers p answers) s.K args with | some ss => op.asks ss | none => false) && args.all (says s.K W.ground.store.size) &&
      check ps q yes b { s with K := Knowledge.assume (M := withAnswers p answers) s.K op args true } && check ps q no b { s with K := Knowledge.assume (M := withAnswers p answers) s.K op args false }
  | .give v, b, s => match s.go W ps q.height b with
    | some (.over u cx _) => decide (u = .completion n%"normal" v (.enum n%"empty")) && decide (cx = q.context) && isShaped (p := p) (answers := answers) s.K q.gives v && says s.K W.ground.store.size v
    | _ => false
  | .call i args depth cells hidden rest, b, s => match s.go W ps q.height b, ps[i]? with
    | some (.sees c), some e =>
      let s₁ : Sit := { s with frames := c.frames, context := c.context, store := c.store }
      s₁.whole W.agent s.store && Nat.ble c.context.length q.height && args.all (fun v => says s.K W.ground.store.size v.val) && match beginsAt W e args depth cells hidden s₁ with
      | some (.alg a pc L dst :: fs) =>
        let s₂ := Sit.back s₁ e.gives a pc L dst (returnsTo (M := withAnswers p answers) (c.frames.take e.frames.length) 0) fs
        isQuiet (p := p) (answers := answers) W.P (.alg a pc L dst :: fs) && s₂.whole W.agent s₁.store && check ps q rest false s₂
      | _ => false
    | _, _ => false

/-- Whether the run with unknowns does what the plans of a piece say, for each form of its unknowns. -/
def checkPiece (ps : List Piece) (q : Piece) : Bool :=
  !q.gives.isMarked && Nat.blt W.protos.object W.ground.store.size && Nat.blt W.agent W.ground.store.size && (q.sit W).whole W.agent W.ground.store &&
    q.cases.all fun (fs, plan) => Nat.beq fs.length q.vars && fs.all (·.isClosed W.ground.store.size) && (q.sitWith W fs).whole W.agent W.ground.store && check W ps q plan true (q.sitWith W fs)

end

end Facts.Pieces
