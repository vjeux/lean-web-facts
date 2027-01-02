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
  args : List Lang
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
              { args := args.filterMap fun v => if h : v.isLanguageValue = true then some ⟨v, h⟩ else none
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

/-! ## Where a run comes to -/

inductive Place (p : Profile) (answers : Answers) where
  | halts (h : Halted p answers)
  | lacks (op : Op) (args : List (Val sorts))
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
          | some (op, args) => .lacks op args
          | none => match K.step P nobody c with
            | .next c => placeOf K ss P wants height n c
            | .done v c => .halts (.over v c.context c.store)
            | .needs c _ => .leaves c
            | .stop why d => match Knowledge.lacksToStep (M := withAnswers p answers) K P d with
              | some (op, args) => .lacks op args
              | none => .stops why d

/-! ## The search -/

/-- A function that is a piece: where it is, the forms of what it gets, how many contexts it has at most, and what is known of what it returns. -/
structure Hint where
  function : Ref
  forms : List (List Form)
  height : Nat
  gives : Shape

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
  | .lacks op _ => s!"what {reprStr op} gives"
  | .stops why c => s!"{reprStr why}, {whereIs c}"
  | .leaves c => if height < c.context.length then s!"more than {height} execution contexts, {whereIs c}" else s!"it asks for what is outside, {whereIs c}"
  | .long => "too many steps"
where
  whereIs (c : Config (withAnswers p answers) nobody) : String := String.intercalate " < " ((c.frames.take 6).map fun
    | .alg a pc _ _ => s!"{Name.toString a} {pc}"
    | .resumed .. => "resumed")

/-- The plan from some place on, with at most `n` terms, questions and calls on the way, and the pieces that were found until then. -/
def planFrom (height : Nat) : (n : Nat) → (isFirst : Bool) → Sit → Found → Except String (Plan × Found)
  | 0, _, _, _ => .error "too many terms and questions"
  | n + 1, isFirst, s, found =>
  let wants := fun (c : Config (withAnswers p answers) nobody) => !(isFirst && Nat.beq c.steps 0) && (hintOf hints c).isSome
  match placeOf s.K W.ss W.P wants height W.budget (s.conf W.agent) with
  | .lacks op args => match Knowledge.shapesOf (M := withAnswers p answers) s.K args with
    | none => .error s!"what {reprStr op} gives for values of which nothing is known"
    | some ss => match op.asks ss with
      | true => do
        let (yes, found) ← planFrom height n isFirst { s with K := Knowledge.assume (M := withAnswers p answers) s.K op args true } found
        let (no, found) ← planFrom height n isFirst { s with K := Knowledge.assume (M := withAnswers p answers) s.K op args false } found
        return (.ask op args yes no, found)
      | false => match Knowledge.shapeOfTerm (M := withAnswers p answers) s.K op args with
        | none => .error s!"no shape for what {reprStr op} gives"
        | some shape => do
          let t : Term sorts := { ref := s.next, op, args, shape }
          let (rest, found) ← planFrom height n isFirst { s with K := Knowledge.also (M := withAnswers p answers) s.K t, next := s.next + 1 } found
          return (.term t rest, found)
  | .halts (.over (.completion t v _) _ _) => match Nat.beq t n%"normal" with
    | true => return (.give v, found)
    | false => return (.nothing, found)
  | .halts (.sees c) => match hintOf hints c, entryOf W.ground.store.size c with
    | some hint, some (e, g) => match c.frames.drop e.frames.length with
      | .alg a pc L dst :: fs => do
        let (i, found) := match found.findIdx? fun x => x.1.isSame e with
          | some i => (i, found)
          | none => (found.length, found ++ [(e, hint)])
        let s := Sit.back { s with frames := c.frames, context := c.context, store := c.store } hint.gives a pc L dst (returnsTo (M := withAnswers p answers) (c.frames.take e.frames.length) 0) fs
        let (rest, found) ← planFrom height n false s found
        return (.call i g.args g.depth g.cells g.hidden rest, found)
      | _ => .error "a call without a caller"
    | _, _ => .error "a call of another kind"
  | other => .error (other.say height)

def Entry.piece (e : Entry) (h : Hint) (cases_ : List (List Form × Plan)) : Piece :=
  { frames := e.frames, context := e.context, cells := e.cells, vars := e.vars, height := h.height, gives := h.gives, cases := cases_ }

/-- The plans of a piece, one for each form. -/
def casesFrom (e : Entry) (hint : Hint) : List (List Form) → Found → Except String (List (List Form × Plan) × Found)
  | [], found => .ok ([], found)
  | fs :: more, found => do
    let (plan, found) ← planFrom W hints hint.height 10000 true ((e.piece hint []).sitWith W fs) found
    let (cases_, found) ← casesFrom e hint more found
    return ((fs, plan) :: cases_, found)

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
