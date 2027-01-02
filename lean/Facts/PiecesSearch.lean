import Facts.Lacking
import Facts.Pieces

/-!
# Looking for the plans of some pieces

Makes the pieces and the plans that `check` looks at, for functions that call each other. Nothing here is trusted. A run with unknowns is followed, and where a step has to know more, the
plan gets a term or a question there. A call of one of the functions is a piece of its own: what the function gets are unknowns, and so is what the context of its caller has that isn't of the
loaded program.
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

section
variable {p : Profile} {answers : Answers}

/-! ## Calls -/

/-- Where the call of a function begins, without what is different in each call. -/
structure Entry where
  frames : List (Frame sorts)
  context : List Ref
  cells : List Cell
  vars : Nat

/-- What is different. -/
structure Given where
  args : List (Val sorts)
  depth : Nat
  cells : List Nat
  hidden : List (Val sorts)

/-- Some fields of a cell, where each value that isn't of the loaded program has a mark in its place, with these values. -/
def masked (m : Nat) : List (Name × Val sorts) → (k : Nat) → List (Name × Val sorts) × List (Val sorts)
  | [], _ => ([], [])
  | (x, v) :: fs, k => match (Knowledge.nothing (S := sorts)).within m v with
    | true => let (gs, vs) := masked m fs k; ((x, v) :: gs, vs)
    | false => let (gs, vs) := masked m fs (k + 1); ((x, mark k) :: gs, v :: vs)

/-- The call of a function with a List of arguments, when a run has come to the first step of it. -/
def entryOf (m : Nat) (c : Config (withAnswers p answers) nobody) : Option (Entry × Given) :=
  match c.frames, c.context with
  | .alg a 0 L _ :: _, top :: others => match L.toList with
    | f :: this :: .list l :: rest => match c.store.cell? top, c.store.cell? l with
      | some e, some d =>
        let (own, cells, at_, hidden) : List Cell × List Nat × Ref × List (Val sorts) := match Nat.blt top m with
          | true => ([], [], top, [])
          | false => let (fs, vs) := masked m e.fields 0; ([{ e with fields := fs }], [top], m, vs)
        let args := d.elems.toList
        some ({ frames := [.alg a 0 (f :: this :: .list (m + own.length) :: rest).toArray 0]
                context := [at_]
                cells := own ++ [{ listCell.cell with last := (args.zipIdx.map fun (_, i) => Val.sym (unknownsFrom + i)).toArray }]
                vars := args.length },
              { args
                depth := others.length
                cells := cells ++ [l]
                hidden })
      | _, _ => none
    | _ => none
  | _, _ => none

/-- Whether it's the same place. -/
def Entry.isSame (e e' : Entry) : Bool :=
  decide (e.frames = e'.frames) && decide (e.context = e'.context) && decide (e.vars = e'.vars) && decide (e.cells.length = e'.cells.length) &&
    (e.cells.zip e'.cells).all fun (c, d) => Nat.beq c.kind d.kind && decide (c.fields = d.fields) && decide (c.elems.toList = d.elems.toList)

/-! ## What a run has made -/

/-- The values of some properties, when each can be read and changed by everybody. -/
def plainValues : List (Key sorts × Property sorts) → Option (List (Key sorts × Lang))
  | [] => some []
  | (k, .data v true true true) :: ps => (plainValues ps).map ((k, v) :: ·)
  | _ => none

/-- A value, taken apart as far as the run has made it. Objects that came before the first `n` cells are left alone. -/
def takeApart (O : Protos) (σ : Store) (n : Nat) : (fuel : Nat) → Lang → Made
  | 0, v => .val v
  | fuel + 1, v => match v.val with
    | .obj r => match Nat.ble n r, σ.cell? r with
      | true, some c =>
        let l := match c.fields.find? fun f => Nat.beq f.1 n%"PrivateElements" with | some (_, .list l) => l | _ => 0
        let ps := c.props.toList
        match decide (c.fields = objectFields O.object l), decide (c.fields = arrayFields O.array l) with
        | true, _ => match plainValues ps with
          | some vs => match vs.mapM fun (k, w) => match k with | .str s => some (s, takeApart O σ n fuel w) | .sym _ => none with
            | some ps => .object r l ps
            | none => .val v
          | none => .val v
        | _, true => .list r l ((ps.drop 1).filterMap fun (_, p) => match p with | .data w _ _ _ => some (takeApart O σ n fuel w) | _ => none)
        | _, _ => .val v
      | _, _ => .val v
    | _ => .val v

/-- The same of a value of any kind. -/
def takeValue (O : Protos) (σ : Store) (n : Nat) (v : Val sorts) : Option Made := if h : v.isLanguageValue = true then some (takeApart O σ n 1000 ⟨v, h⟩) else none

/-! ## Where a run comes to -/

inductive Place (p : Profile) (answers : Answers) where
  | halts (h : Halted p answers)
  /-- The next step has to know what this is. -/
  | lacks (op : Op) (args : List (Val sorts)) (c : Config (withAnswers p answers) nobody)
  | stops (why : Stop) (c : Config (withAnswers p answers) nobody)
  | leaves (c : Config (withAnswers p answers) nobody)
  | long

/-- The run of `inside`, which says what is lacking where that one stops. -/
def placeOf (K : Knowledge sorts) (ss : List (Summary (withAnswers p answers))) (P : Machine.Program) (wants : Config (withAnswers p answers) nobody → Bool) (height : Nat) :
    (budget : Nat) → Config (withAnswers p answers) nobody → Place p answers
  | 0, _ => .long
  | n + 1, c => match wants c with
    | true => .halts (.sees c)
    | false => match isInside P height c with
      | false => .leaves c
      | true => match K.call ss P c with
        | some c => placeOf K ss P wants height n c
        | none => match Knowledge.lacksToCall (M := withAnswers p answers) K ss P c with
          | some (op, args) => .lacks op args c
          | none => match K.step P nobody c with
            | .next c => placeOf K ss P wants height n c
            | .done v c => .halts (.over v c.context c.store)
            | .needs c _ => .leaves c
            | .stop why d => match Knowledge.lacksToStep (M := withAnswers p answers) K P d with
              | some (op, args) => .lacks op args c
              | none => .stops why d

/-! ## The search -/

/-- A function that is a piece: where it is, the forms of what it gets, the forms of what it returns, and how many contexts it has at most. -/
structure Hint where
  function : Ref
  forms : List (List Form)
  results : List Form := [.any]
  height : Nat

/-- What the search knows: the places where the pieces begin, each with the hint for its function. -/
abbrev Found := List (Entry × Hint)

variable (W : World p answers) (hints : List Hint)

def hintOf (c : Config (withAnswers p answers) nobody) : Option Hint := match c.frames with
  | .alg a 0 L _ :: _ => match Nat.beq a n%"ECMAScript function object.[[Call]]", (L[0]? : Option (Val sorts)) with
    | true, some (.obj f) => hints.find? fun h => Nat.beq h.function f
    | _, _ => none
  | _ => none

/-- Says something of a place that the search can't pass, when there is room for `height` contexts. -/
def Place.say (height : Nat) : Place p answers → String
  | .halts (.sees _) => "a call"
  | .halts (.over ..) => "the end"
  | .lacks op _ c => s!"what {reprStr op} gives, {whereIs c}"
  | .stops why c => s!"{reprStr why}, {whereIs c}"
  | .leaves c => if height < c.context.length then s!"more than {height} execution contexts, {whereIs c}" else s!"it asks for what is outside, {whereIs c}"
  | .long => "too many steps"
where
  whereIs (c : Config (withAnswers p answers) nobody) : String := String.intercalate " < " ((c.frames.take 6).map fun
    | .alg a pc _ _ => s!"{Name.toString a} {pc}"
    | .resumed .. => "resumed")

/-- The same for an `Except`. -/
def Place.fail {α : Type} (x : Place p answers) (height : Nat) : Except String α := .error (x.say height)

def Entry.piece (e : Entry) (h : Hint) (cases_ : Plans) : Piece :=
  { frames := e.frames, context := e.context, cells := e.cells, vars := e.vars, height := h.height, cases := cases_ }

mutual
/-- The plan of the piece `q` from some place on, with at most `n` terms, questions and calls on the way, and the pieces that were found until then. The piece has `first` cells with those of the
ground. -/
def planFrom (q : Piece) (first : Nat) : (n : Nat) → (isFirst : Bool) → Sit → Found → Except String (Plan × Found)
  | 0, _, _, _ => .error "too many terms and questions"
  | n + 1, isFirst, s, found =>
  let over := fun (v : Val sorts) (σ : Store) => match v with
    | .completion t v _ => match Nat.beq t n%"normal", takeValue W.protos σ first v with
      | true, some x => .ok (.give [x], found)
      | _, _ => .ok (.nothing, found)
    | _ => .error "the end of something else"
  match s.over with
  | some v => over v s.store
  | none =>
  let wants := fun (c : Config (withAnswers p answers) nobody) => !(isFirst && Nat.beq c.steps 0) && (hintOf hints c).isSome
  match placeOf s.K W.ss W.P wants q.height W.budget (s.conf W.agent) with
  | .lacks op args c =>
    -- first the run goes there
    let isFirst := isFirst && Nat.beq c.steps 0
    let s : Sit := { s with frames := c.frames, context := c.context, store := c.store }
    let go := fun (plan : Plan) => match Nat.beq c.steps 0 with | true => plan | false => .go c.steps plan
    match Knowledge.shapesOf (M := withAnswers p answers) s.K args with
    | none => .error s!"what {reprStr op} gives for values of which nothing is known, {Place.say.whereIs c}"
    | some ss => match op.asks ss with
      | true => do
        let (yes, found) ← planFrom q first n isFirst { s with K := Knowledge.assume (M := withAnswers p answers) s.K op args true } found
        let (no, found) ← planFrom q first n isFirst { s with K := Knowledge.assume (M := withAnswers p answers) s.K op args false } found
        return (go (.ask op args yes no), found)
      | false => match Knowledge.shapeOfTerm (M := withAnswers p answers) s.K op args with
        | none => .error s!"no shape for what {reprStr op} gives, {Place.say.whereIs c}"
        | some shape => do
          let t : Term sorts := { ref := s.next, op, args, shape }
          let (rest, found) ← planFrom q first n isFirst { s with K := Knowledge.also (M := withAnswers p answers) s.K t, next := s.next + 1 } found
          return (go (.term t rest), found)
  | .halts (.over v _ σ) => over v σ
  | .halts (.sees c) => match hintOf hints c, entryOf W.ground.store.size c with
    | some hint, some (e, g) => do
      let (i, found) := match found.findIdx? fun x => x.1.isSame e with
        | some i => (i, found)
        | none => (found.length, found ++ [(e, hint)])
      let s : Sit := { s with frames := c.frames, context := c.context, store := c.store }
      let some args := g.args.mapM (takeValue W.protos c.store first) | .error "an argument that isn't a value"
      let call : Call := { steps := c.steps, piece := i, args, depth := g.depth, cells := g.cells, hidden := g.hidden }
      let callee := e.piece hint .none
      let some (S, below) := beginsAt W q callee call s | .error s!"a call that isn't where its piece begins, {Place.say.whereIs c}"
      let (rest, found) ← plansFrom q first n (fun fs => s.back W callee S call (returnsTo (M := withAnswers p answers) (c.frames.take e.frames.length) 0) below fs) (hint.results.map ([·])) found
      return (.call call rest, found)
    | _, _ => .error "a call of another kind"
  | other => other.fail q.height
/-- The same for each of some forms. -/
def plansFrom (q : Piece) (first : Nat) : (n : Nat) → (List Form → Sit) → List (List Form) → Found → Except String (Plans × Found)
  | 0, _, _, _ => .error "too many terms and questions"
  | _ + 1, _, [], found => .ok (.none, found)
  | n + 1, at_, fs :: more, found => do
    let (plan, found) ← planFrom q first n false (at_ fs) found
    let (rest, found) ← plansFrom q first n at_ more found
    return (.case fs plan rest, found)
end

/-- The plans of a piece, one for each form. -/
def casesFrom (e : Entry) (hint : Hint) : List (List Form) → Found → Except String (Plans × Found)
  | [], found => .ok (.none, found)
  | fs :: more, found => do
    let q := e.piece hint .none
    let (plan, found) ← planFrom W hints q (storeOf W q).size 10000 true (q.sitWith W fs) found
    let (cases_, found) ← casesFrom e hint more found
    return (.case fs plan cases_, found)

/-- The pieces, one after the other, until no new one is found. -/
def piecesFrom : (n : Nat) → List Piece → Found → Except String (List Piece)
  | 0, _, _ => .error "too many pieces"
  | n + 1, done, found => match found[done.length]? with
    | none => .ok done
    | some (e, hint) => do
      let (cases_, found) ← casesFrom W hints e hint hint.forms found
      piecesFrom n (done ++ [e.piece hint cases_]) found

/-- The pieces that a call begins with, when a run is at the first step of it. -/
def search (c : Config (withAnswers p answers) nobody) : Except String (List Piece) :=
  match hintOf hints c, entryOf W.ground.store.size c with
  | some hint, some (e, _) => piecesFrom W hints 1000 [] [(e, hint)]
  | _, _ => .error "no call"

end

end Facts.Pieces
