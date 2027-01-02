import Facts.Lacking
import Facts.Pages.AnswerCheck
import Facts.Pages.AnswerRounds
import Facts.Reasons
import Facts.Pages.Certify

/-!
# Looking for a plan, or for an answer that breaks the page

Makes the plans that `check` looks at, and the examples. Nothing here is trusted: a plan is checked, and an example is run without unknowns before anybody sees it (spec
027 FR6).

The search begins with an answer of which nothing is said. Where a step has to know something of it, its form is taken apart, and the run begins again behind `JSON.parse`
for each of the new forms, the smallest ones first. A run that comes to an error that nobody catches is an example: its form says what the answer has to be. Of two
scripts the first one runs to its end, and then the second one, and an example is a case in which the two show something else. Where only a term or a yes or no was
lacking, the run goes on from there with that, and not from the beginning.
-/

namespace Facts.Answers

open Ecma Ecma.Machine EcmaEngine Facts.Json

/-! ## Where the parts of an answer are -/

/-- The cells and the unknowns that stand for a form, each with the path to its part. -/
structure Parts where
  cells : List (Nat × Path) := []
  unknowns : List (Nat × Path) := []
deriving Inhabited

partial def partsOf (B : Base) (n k : Nat) (path : Path) : Answer → Parts
  | .any | .number | .string => { unknowns := [(k, path)] }
  | .null | .bool _ => {}
  | .list | .longer => { cells := [(n, path)], unknowns := [(k, path)] }
  | .array es => inside (es.map some) n k
  | .object fs => inside (fs.map (·.2)) n k
where
  inside (es : List (Option Answer)) (n k : Nat) : Parts := Id.run do
    let mut parts : Parts := { cells := [(n, path)] }
    let mut at_ := n + 2
    let mut free := k
    for (e, i) in es.zipIdx do
      if let some e := e then
        let s := Json.small B at_ free e
        let p := partsOf B at_ free (path ++ [i]) e
        parts := { cells := parts.cells ++ p.cells, unknowns := parts.unknowns ++ p.unknowns }
        at_ := at_ + s.cells.length
        free := free + s.shapes.length
    return parts

partial def partAt : Answer → Path → Option Answer
  | f, [] => some f
  | .array es, i :: path => es[i]?.bind (partAt · path)
  | .object fs, i :: path => fs[i]?.bind fun f => f.2.bind (partAt · path)
  | _, _ => none

/-- How many parts of a form something is said of. -/
partial def sizeOf : Answer → Nat
  | .any => 0
  | .array es => es.foldl (fun n e => n + sizeOf e) 1
  | .object fs => fs.foldl (fun n f => n + (f.2.map sizeOf).getD 0) 1
  | _ => 1

/-! ## What a step has to know -/

/-- A form that an answer got on the way. -/
structure Read where
  text : Ref
  form : Option Answer
  parts : Parts := {}
  /-- of the script that came to its end already: its values are in no store that is there -/
  over : Bool := false

partial def expsIn : Exp → List Exp
  | e => e :: match e with
    | .list es | .record _ _ es | .prim _ es | .childNodes es | .byValue _ es => es.flatMap expsIn
    | .field e _ | .elements e | .asCompletion e | .earlyErrors e => expsIn e
    | .index a b | .same _ a b | .parse a b => expsIn a ++ expsIn b
    | _ => []

partial def expsOfTest : Test → List Exp
  | .is a b | .contains a b | .compare _ a b | .compareByValue _ a b | .containsByValue a b => expsIn a ++ expsIn b
  | .isOneOf a bs | .isByValue a bs => (a :: bs).flatMap expsIn
  | .isA e _ | .isPresent e | .hasField e _ | .hasSlot e _ | .hasInternalMethod e _ | .isInstanceOf e _ | .isAByValue e _ => expsIn e
  | .not c => expsOfTest c
  | .and cs | .or cs => cs.flatMap expsOfTest
  | .implies c d => expsOfTest c ++ expsOfTest d
  | .pred _ es => es.flatMap expsIn

def expsOf : Instr → List Exp
  | .eval _ e | .ret e | .returnIfAbrupt _ e | .mustBeNormal _ e => expsIn e
  | .setField r _ e => expsIn r ++ expsIn e
  | .setElem l i e => expsIn l ++ expsIn i ++ expsIn e
  | .act _ es | .call _ _ es => es.flatMap expsIn
  | .branch c _ | .assert c | .nextSuch _ _ c _ => expsOfTest c
  | .first _ _ xs c _ | .search _ _ _ xs c => expsIn xs ++ expsOfTest c
  | .resume _ a b => expsIn a ++ expsIn b
  | .suspend _ a b c => expsIn a ++ expsIn b ++ expsIn c
  | _ => []

/-- What the search gives for a case. -/
inductive Need where
  /-- Something has to be known of an answer that was read: which one, and the question. -/
  | of (read : Nat) (path : Path) (q : Json.Question)
  | term (op : Op) (args : List (Val sorts))
  | nothing (why : String)
deriving Inhabited

section
variable {p : EcmaEngine.Profile}

abbrev Running (p : EcmaEngine.Profile) (K : Knowledge sorts) := Config (Page.M p) (unknownHost (Page.M p) K)

/-- The values that the next step looks at, and those in the elements of a List among them. -/
def valuesAt (P : Machine.Program) (K : Knowledge sorts) (c : Running p K) : List (Val sorts) :=
  match c with
  | ⟨.alg f pc L _ :: fs, cx, ag, σ, _, _⟩ => match fetch P f pc with
    | some ⟨_, i⟩ =>
      let E : Env (Page.M p) := ⟨P, fs, cx, ag⟩
      let vs := (expsOf i).filterMap fun e => match Knowledge.eval (M := Page.M p) K E L e σ with | .ok v _ => some v | _ => none
      let bound := match i with | .nextSuch x .. | .first x .. | .search _ _ x _ _ => [local? L x] | _ => []
      (vs ++ bound).flatMap fun v => v :: match v with
        | .list r => ((Page.M p).elems σ r).take 8
        | .prop o k => [.obj o, k]
        | _ => []
    | none => []
  | _ => []

/-- What of an answer would have to be known for the next step: what kind of value a part is, or whether an object has a name. -/
def needOfAnswer (reads : List Read) (vs : List (Val sorts)) : Option Need := Id.run do
  let names := vs.filterMap fun | .str s => some s | _ => none
  for (read, i) in reads.zipIdx do
    let some form := read.form | continue
    if read.over then continue
    for v in vs do
      if let .sym r := v then
        if let some (_, path) := read.parts.unknowns.find? fun u => u.1 == (r : Nat) then
          if let some .any := partAt form path then return some (.of i path .kind)
  for (read, i) in reads.zipIdx do
    let some form := read.form | continue
    if read.over then continue
    for v in vs do
      if let .obj r := v then
        if let some (_, path) := read.parts.cells.find? fun u => u.1 == (r : Nat) then
          match partAt form path with
          | some (.object fs) =>
            if let some s := names.find? fun s => !says fs s then return some (.of i path (.name s))
            if names.isEmpty then return some (.nothing "it asks for all names of an object of the answer")
          | some .list => if names.isEmpty || names.any ofElements then return some (.of i path .size)
          | some .longer => if names.isEmpty || names.any ofElements then return some (.nothing s!"an Array of the answer has more than {mostElements} elements")
          | _ => pure ()
  return none

/-- Where a run comes to in the search: as in the check, or to a step that has to know more. -/
inductive Place (C : Type) where
  | halts (h : Halt C)
  /-- what is lacking, and where the run is, with how many steps are left of the budget -/
  | needs (n : Need) (c : Option (C × Nat))
  /-- the next round of a loop, when something was asked in the one before: the number of the loop, and as above -/
  | round (loop : Nat) (c : C) (left : Nat)
deriving Inhabited

/-! ### The loops that a run is in -/

/-- What the steps of the program have to do with loops: the first step of each round, with the one that goes back to it, and that one. -/
structure Turnings where
  /-- whether one of them is at this place in some algorithm -/
  places : Array Bool := #[]
  /-- of a first step the last one, and nothing of a last one -/
  steps : Std.HashMap (Nat × UInt64) (List (AlgId × Option Nat)) := {}

def turningsIn (P : Machine.Program) : Turnings := Id.run do
  let mut t : Turnings := {}
  for (_, ds) in P.defs.toList do
    for (id, d) in ds do
      -- a loop over a List has as many rounds as that has elements, so nobody has to say anything of it
      let isOverList (pc : Nat) : Bool := match d with
        | .proc q => match (q.code[pc]?.map fun l => l.instr : Option Instr) with
          | some (.next ..) | some (.nextSuch ..) => true
          | _ => false
        | _ => false
      for (head, last) in (Certify.loopsIn P id).filter fun l => !isOverList l.1 do
        for (pc, x) in [(head, some last), (last, none)] do
          while t.places.size ≤ pc do t := { t with places := t.places.push false }
          let key := (pc, id.toUInt64)
          t := { places := t.places.set! pc true, steps := t.steps.insert key ((id, x) :: t.steps.getD key []) }
  return t

/-- What a step has to do with loops: nothing, or it goes back to the first step of one, or it is that step. -/
inductive Turn where
  | none
  | back
  | first (last : Nat)

@[inline] def Turnings.turn (t : Turnings) {S : Sorts} (fs : List (Frame S)) : Turn := match fs with
  | .alg id pc _ _ :: _ => if t.places.getD pc false then
      match (t.steps.getD (pc, id.toUInt64) []).find? fun e => Nat.beq e.1 id with
      | some (_, some last) => .first last
      | some (_, none) => .back
      | none => .none
    else .none
  | _ => .none

/-- A loop that the run is in. -/
structure Open (A : Type) where
  number : Nat
  turning : Turning
  /-- the run at the beginning of the first round, and how many steps were left of the budget -/
  start : A
  left : Nat
  /-- whether there was a question since the last round began -/
  asked : Bool := false
  /-- whether the search goes through its rounds one by one, whatever happens -/
  isPlain : Bool := false
  /-- of a loop of which nothing can be said, how many rounds there were with a question -/
  rounds : Nat := 0

/-- Whether a loop is around the first step of another one. -/
def Turning.isAround (t u : Turning) : Bool := t.depth < u.depth || (t.depth == u.depth && Nat.beq t.alg u.alg && t.pc < u.pc && u.pc ≤ t.last)

/-- What an operation lacks: it is a term or a question, unless it is about a part of an answer of which nothing is known. -/
def needOf (reads : List Read) (op : Op) (args : List (Val sorts)) : Need := (needOfAnswer reads args).getD (.term op args)

/-- Where a run comes to, for any model and any host. They are arguments of this function, so what they can do is made once for a run, and not for every step. It's the
run of the check (`Knowledge.stretch`), and says what is lacking where that one only stops. `opens` are the loops that it is in, the innermost one first, and `next` is
the number of the next one. They come back with the answer. `isBack` says that the last step went back to the first one of a loop, and `isFirst` that no step was taken
yet. -/
def placeOf {M : Model} {H : HostOps M} {α A : Type} (K : Knowledge M.toSorts) (ss : List (Summary M)) (P : Machine.Program) (t : Turnings) (save : Config M H → A) (wants : Config M H → Bool)
    (sees waits ends : Config M H → α) (lacks : Op → List (Value M) → Config M H → Nat → α) (stops : Stop → Config M H → Config M H → Nat → α) (round : Nat → Config M H → Nat → α) (long : α) :
    (budget : Nat) → (opens : List (Open A)) → (next : Nat) → (isBack isFirst : Bool) → Config M H → α × List (Open A) × Nat
  | 0, opens, next, _, _, _ => (long, opens, next)
  | budget + 1, opens, next, isBack, isFirst, c =>
    let (opens, next, stopsAt, isBack) := match t.turn c.frames with
      | .none => (opens, next, none, false)
      | .back => (opens, next, none, true)
      | .first last => if isFirst then (opens, next, none, false) else
          let turning : Turning := ⟨(match c.frames with | .alg id .. :: _ => id | _ => 0), (match c.frames with | .alg _ pc .. :: _ => pc | _ => 0), last, c.frames.length⟩
          if isBack then match opens.dropWhile fun o => !decide (o.turning = turning) with
            | [] => (opens, next, none, false)
            | o :: os => (o :: os, next, if o.asked && !o.isPlain then some o.number else none, false)
          else ({ number := next, turning, start := save c, left := budget + 1 } :: opens.filter (·.turning.isAround turning), next + 1, none, false)
    match stopsAt with
    | some n => (round n c (budget + 1), opens, next)
    | none => match wants c with
      | true => (sees c, opens, next)
      | false => match K.call ss P c with
        | some c => placeOf K ss P t save wants sees waits ends lacks stops round long budget opens next isBack false c
        | none => match K.lacksToCall ss P c with
          | some (op, args) => (lacks op args c (budget + 1), opens, next)
          | none => match K.step P H c with
            | .next c => placeOf K ss P t save wants sees waits ends lacks stops round long budget opens next isBack false c
            | .needs c _ => (waits c, opens, next)
            | .done _ c => (ends c, opens, next)
            | .stop why d => (stops why c d (budget + 1), opens, next)

def goFrom (P : Machine.Program) (t : Turnings) (K : Knowledge sorts) (reads : List Read) (budget : Nat) (opens : List (Open Small)) (next : Nat) (c : Running p K) :
    Place (Running p K) × List (Open Small) × Nat :=
  placeOf (M := Page.M p) K Summary.all P t ofConf (wantsPlan P) (.halts ∘ .sees) (.halts ∘ .waits) (.halts ∘ .ends) (fun op args c left => .needs (needOf reads op args) (some (c, left)))
    (fun why c d left => match needOfAnswer reads (valuesAt P K d) with
      | some n => .needs n none
      | none => match Knowledge.lacksToStep (M := Page.M p) K P d with
        | some (op, args) => .needs (needOf reads op args) (some (c, left))
        | none => .needs (.nothing s!"{Certify.describe why} {Certify.whereIs d.frames}") none)
    .round (.needs (.nothing "it takes too many steps") none) budget opens next false true c

/-! ## Examples -/

/-- What an answer is in an example. -/
inductive Reply where
  /-- It is never read as JSON. Then it is a text like a String in an answer. -/
  | any
  | notJson
  | json (f : Answer)
deriving Inhabited

/-- What an example is made of: what each answer is, and the Strings that the runs have asked about on the way, as their code units. -/
structure Example where
  replies : List Reply
  probes : List (List Nat) := []
deriving Inhabited

/-- Of a text that was read twice the second form says more. -/
def replies (texts : List Ref) (reads : List Read) (probes : List (List Nat)) : Example where
  probes
  replies := texts.map fun t => match reads.reverse.find? fun r => (r.text : Nat) == t with
    | some { form := some f, .. } => .json f
    | some { form := none, .. } => .notJson
    | none => .any

/-- Code units at the borders of a set of characters: the first and the last one of each interval, and their neighbours. -/
def unitsOfSet (A : Chars) : List Nat := ((A.take 64).flatMap fun p => [p, p - 1, p + 1]).filter fun u => 32 ≤ u ∧ u < 127

/-- The code units that a question is about: whether a code unit of a String is this one, or less than this one. Then this one and its neighbours are of interest. -/
def unitsAsked (K : Knowledge sorts) (args : List (Val sorts)) : List Nat :=
  let ofUnit (v : Val sorts) : Bool := match K.madeOf v with
    | some (.unit, _) => true
    | some (_, vs) => vs.any fun w => match K.madeOf w with | some (.unit, _) => true | _ => false
    | none => false
  if !args.any ofUnit then [] else
    args.flatMap fun v => match integerOf (M := EcmaEngine.model .v8) v with
      | some n => [n, n - 1, n + 1].filterMap fun n => if 32 ≤ n ∧ n < 127 then some n.toNat else none
      | none => []

/-- The Strings that a question is about: whether an unknown String is this one, or has such a code unit in it. -/
def textsAsked (K : Knowledge sorts) (args : List (Val sorts)) : List (List Nat) :=
  args.filterMap (fun | .str s => some s.units | _ => none) ++ (unitsAsked K args).map ([·])

/-- A String of an example as it is, and not as JSON has it. All of its code units are ones that JSON writes as they are, or behind a backslash. -/
def unquoted (s : String) : String := String.ofList (go (s.toList.drop 1).dropLast)
where
  go : List Char → List Char
    | '\\' :: c :: cs => c :: go cs
    | c :: cs => c :: go cs
    | [] => []

/-- A text in quotes, as JSON has it. -/
def quoted (s : Text) : String :=
  let digits := "0123456789abcdef".toList
  let unit (u : Nat) : String :=
    if u = 34 then "\\\"" else if u = 92 then "\\\\" else if 32 ≤ u ∧ u < 127 then (Char.ofNat u).toString
    else "\\u" ++ String.ofList ([12, 8, 4, 0].map fun n => digits.getD (u / 2 ^ n % 16) '0')
  "\"" ++ String.join (s.units.map unit) ++ "\""

/-- The smallest text that has a form, with these Numbers and Strings for its unknowns. -/
partial def textOf : Answer → StateM (List String × List String) String
  | .any | .null => return "null"
  | .bool b => return toString b
  | .number => modifyGet fun (ns, ss) => (ns.headD "0", (ns.drop 1, ss))
  | .string => modifyGet fun (ns, ss) => (ss.headD "\"\"", (ns, ss.drop 1))
  | .list => return "[]"
  | .longer => return s!"[{",".intercalate (List.replicate (mostElements + 1) "null")}]"
  | .array es => return s!"[{",".intercalate (← es.mapM textOf)}]"
  | .object fs => do
    let parts ← fs.reverse.filterMapM fun (s, f) => match f with
      | some f => return some s!"{quoted s}:{← textOf f}"
      | none => return none
    return s!"\{{",".intercalate parts}}"

/-- A form as a text in which nothing is left out. -/
partial def shapeText : Answer → String
  | .any => "?"
  | .null => "null"
  | .bool b => toString b
  | .number => "number"
  | .string => "string"
  | .list => "list"
  | .longer => "longer"
  | .array es => s!"[{",".intercalate (es.map shapeText)}]"
  | .object fs => s!"\{{",".intercalate (fs.map fun (s, f) => s!"{quoted s}:{(f.map shapeText).getD "-"}")}}"

partial def unknownsIn : Answer → Nat × Nat
  | .number => (1, 0)
  | .string => (0, 1)
  | .array es => es.foldl (fun n e => let m := unknownsIn e; (n.1 + m.1, n.2 + m.2)) (0, 0)
  | .object fs => fs.foldl (fun n f => match f.2 with | some f => let m := unknownsIn f; (n.1 + m.1, n.2 + m.2) | none => n) (0, 0)
  | _ => (0, 0)

/-- All lists of this length with these values, up to some number of them. -/
def choices (values : List String) : Nat → List (List String)
  | 0 => [[]]
  | n + 1 => ((choices values n).flatMap fun vs => values.map (· :: vs)).take 400

/-- What an example can be as texts, the simplest ones first. A String may be one that was asked about, or have a code unit in it that was. -/
def textsOf (e : Example) : List (List String) :=
  let count := e.replies.foldl (fun n r => match r with | .json f => let m := unknownsIn f; (n.1 + m.1, n.2 + m.2) | .any => (n.1, n.2 + 1) | .notJson => n) (0, 0)
  let probes := e.probes.eraseDups
  let others := (probes.filter (·.length == 1)).map fun us => quoted (Text.ofUnits ([97] ++ us ++ [98]))
  let strings := ["\"\"", "\"a\""] ++ probes.map (fun us => quoted (Text.ofUnits us)) ++ others ++ ["\"1\"", "\"2020-01-01\"", "\" \""]
  let tries := (choices ["0", "1", "-1", "0.5", "1000000", "-0"] count.1).flatMap fun ns => (choices strings count.2).map fun ss => (ns, ss)
  let text : Reply → StateM (List String × List String) String
    | .any => return unquoted (← textOf .string)
    | .notJson => return "{"
    | .json f => textOf f
  (tries.take 400).map fun s => ((e.replies.mapM text).run s).1

/-- The errors that nobody catches when the page gets these answers, in a run without unknowns. -/
def errorsWith (P : Machine.Program) (budget : Nat) (src : Source) (answers : List String) : List String :=
  let S := page p P
  let r := Machine.run budget S.P S.H (S.start src) (answers.map sends)
  (shown (S.observe (last r))).log.filterMap fun | .error _ _ m => some m | _ => none

/-- The integers and the texts that something is known of, by their numbers. -/
def sizedValues (K : Knowledge sorts) (k : Nat) : List (Val sorts) :=
  (List.range (k - firstUnknown)).flatMap fun i =>
    let r := firstUnknown + i
    (if (K.marks r).isKnown then [mark r] else []) ++ match K.shape r with
      | some (.string _) | some (.whole _ _) => [.sym r]
      | _ => []

/-! ## The search -/

/-- What the search needs all the time. -/
structure Setting (p : EcmaEngine.Profile) where
  P : Machine.Program
  budget : Nat
  /-- how many forms of one answer it looks at -/
  most : Nat
  /-- how many rounds it looks at of a loop of which nothing can be said, and after how many cases it looks at no more of them -/
  rounds : Nat := 1
  cases : Nat := 2000
  /-- where the second script begins, if there is one -/
  second : Option Small := none
  turnings : Turnings := turningsIn P

/-- What comes of a case. -/
structure Found where
  plan : Option Plan := none
  /-- answers that lead to an error, or with which the two scripts show something else -/
  examples : List Example := []
  /-- cases about which nothing is known, and why -/
  unclear : List (Example × String) := []
  /-- how many forms of an answer it didn't look at -/
  left : Nat := 0
  /-- how many runs came to an end -/
  cases : Nat := 0
  /-- whether a loop goes round more often than the search has looked at -/
  isCut : Bool := false
deriving Inhabited

def Found.and (a b : Found) : Found :=
  { plan := none, examples := a.examples ++ b.examples, unclear := a.unclear ++ b.unclear, left := a.left + b.left, cases := a.cases + b.cases, isCut := a.isCut || b.isCut }

/-- Why the search has to go back. -/
inductive Back where
  /-- Something has to be known of an earlier answer: which one that was, and the question. -/
  | answer (read : Nat) (path : Path) (q : Json.Question)
  /-- It isn't known how many rounds a loop has, so something has to be said of all of them. -/
  | loop (number : Nat)

/-- What comes of a case, or why the search has to go back. -/
abbrev Outcome := Except Back Found

instance : Inhabited Outcome := ⟨.ok {}⟩

/-- What the search remembers of loops and comparisons on its way. -/
structure Trail where
  opens : List (Open Small) := []
  next : Nat := 0
  /-- the values that were compared, the last ones first -/
  pairs : Compared := []
  /-- loops of which nothing can be said: where they are in the program, and the node of the script's text -/
  plain : List (AlgId × Nat × Nat) := []
  /-- how many cases the search has looked at before -/
  cases : Nat := 0

/-- The values that have to do with these ones, by facts and comparisons, and the comparisons among them. With a few values it's all of them. -/
def relevant (p : EcmaEngine.Profile) (K : Knowledge sorts) (k : Nat) (facts : List (Linear sorts)) (pairs : Compared) (args : List (Val sorts)) : List (Val sorts) × Compared := Id.run do
  let all := sizedValues K k
  if all.length ≤ 24 then return (all, pairs)
  let rec within (n : Nat) (v : Val sorts) : List (Val sorts) := v :: match n, Knowledge.madeOf K v with
    | n + 1, some (_, vs) => vs.flatMap (within n)
    | _, _ => []
  let with_ := within 6
  let mut vs := once (args.flatMap with_)
  for _ in [0:3] do
    let has (us : List (Val sorts)) : Bool := us.any fun u => vs.any fun v => decide (u = v)
    let more := (facts.flatMap fun f => let us := f.terms.flatMap fun t => with_ t.2; if has us then us else []) ++ pairs.flatMap fun (v, w) => let us := with_ v ++ with_ w; if has us then us else []
    vs := once (vs ++ more)
  let near := vs.filter fun v => (Certify.unknownNumber? v).isSome && Knowledge.isSized (M := Page.M p) K v
  return (near, pairs.filter fun (v, w) => (near.any fun u => decide (u = v)) || near.any fun u => decide (u = w))

mutual
/-- What comes of a page from here on. Where something was lacking, the run goes on from there when it's known, and not from the beginning: with a large library that's
most of the time. -/
partial def find (S : Setting p) (course : Course) (reads : List Read) (K : Knowledge sorts) (k : Nat) (a : Small) (questions : Nat) (probes : List (List Nat)) (trail : Trail) : Outcome :=
  let (place, opens, next) := goFrom S.P S.turnings K reads S.budget trail.opens trail.next (a.conf (p := p) K k)
  let trail' := { trail with opens, next }
  let found := findAt S course reads K k a questions probes trail' place
  match found with
  | .error (.loop n) => match opens.dropWhile fun o => o.number != n with
    | o :: outer => if o.number < trail.next then found else
      let steps := S.budget - o.left
      let behindIt (r : Found) : Found := if steps = 0 then r else { r with plan := r.plan.map (.go steps) }
      let plain (_ : Unit) : Outcome :=
        let trail := { trail' with opens := { o with asked := false } :: outer, plain := (o.turning.alg, o.turning.pc, Certify.nodeOf o.start.frames) :: trail.plain }
        (find S course reads K k o.start questions probes trail).map behindIt
      match loopAt (p := p) S.P o.turning trail.pairs K k o.start with
      | .error _ => plain ()
      | .ok l => match l.behind p S.P o.start K k course.facts with
        | none => plain ()
        | some bs => do
          let mut all : Found := {}
          let mut plans : List (Option Plan) := []
          for b in bs do
            let r ← find S (course.behind b) reads b.known b.next b.state questions probes { trail' with opens := outer, cases := trail'.cases + all.cases }
            all := all.and r
            plans := plans ++ [r.plan]
          return behindIt { all with plan := (plans.mapM id).map (Plan.loop l) }
    | [] => found
  | _ => found

/-- The same from where the run has come to. -/
partial def findAt (S : Setting p) (course : Course) (reads : List Read) (K : Knowledge sorts) (k : Nat) (a : Small) (questions : Nat) (probes : List (List Nat)) (trail : Trail)
    (place : Place (Running p K)) : Outcome :=
  let texts := course.texts
  let unclear (why : String) : Outcome := .ok { unclear := [(replies texts reads probes, why)], cases := 1 }
  let breaks : Outcome := .ok { examples := [replies texts reads probes], cases := 1 }
  -- with a term for the value of an operation, or for both answers to a question
  let lacking (op : Op) (args : List (Val sorts)) (a : Small) : Outcome := match Knowledge.shapesOf (M := Page.M p) K args with
    | none => unclear "something is unknown that nothing is known of"
    | some shapes =>
      if questions = 0 then unclear "there are too many questions" else
      if op.asks shapes then do
        let probes := probes ++ textsAsked K args
        let pairs := match args with
          | [v, w] => (v, w) :: trail.pairs
          | _ => trail.pairs
        let (vs, near) := relevant p K k course.facts pairs args
        let trail := { trail with pairs, opens := trail.opens.map ({ · with asked := true }) }
        let oneCase (b : Bool) (trail : Trail) : Outcome :=
          let K := Knowledge.assume (M := Page.M p) K op args b
          match Knowledge.whyNever (M := Page.M p) K course.facts vs near with
          | some why => .ok { plan := some (.never vs why) }
          | none => match course.loops.findIdx? fun (round, values) => staysIn p K values round with
            | some i => .ok { plan := some (.stays i) }
            | none => find S course reads K k a (questions - 1) probes trail
        let yes ← oneCase true trail
        let no ← oneCase false { trail with cases := trail.cases + yes.cases }
        return { yes.and no with plan := match yes.plan, no.plan with | some y, some n => some (.ask op args y n) | _, _ => none }
      else match op.shape shapes with
        | none => unclear s!"nothing is known of {repr op}"
        | some shape => do
          let t : Term sorts := ⟨k, op, args, shape⟩
          unless t.fits (M := Page.M p) K do return ← unclear s!"no term fits for {repr op}"
          let probes := match op with
            | .first A => probes ++ (unitsOfSet A).map ([·])
            | _ => probes
          let rest ← find S course reads (Knowledge.also (M := Page.M p) K t) (k + 1) a (questions - 1) probes trail
          return { rest with plan := rest.plan.map (.term t) }
  match place with
  | .round n c left =>
    let b := ofConf c
    let goOn (change : Open Small → Open Small) : Outcome := do
      let rest ← find S course reads K k b questions probes { trail with opens := trail.opens.map fun o => if o.number == n then change o else o }
      return { rest with plan := rest.plan.map (.go (S.budget - left)) }
    match trail.opens.find? (·.number == n) with
    | none => goOn id
    | some o =>
      if trail.plain.contains (o.turning.alg, o.turning.pc, Certify.nodeOf b.frames) then
        if o.rounds ≥ S.rounds || trail.cases ≥ S.cases then
          .ok { unclear := [(replies texts reads probes, "nothing can be said of a loop, and nobody looked at all of its rounds")], cases := 1, isCut := true }
        else goOn fun o => { o with asked := false, rounds := o.rounds + 1 }
      else
      -- whether it is a question if the loop goes on
      let way := ((explore (p := p) S.P o.turning course.facts [] k trail.pairs K k b roundQuestions true).run 400).1
      if way.stuckAt.isSome then goOn ({ · with isPlain := true }) else
      if way.leaves && !way.nexts.isEmpty then .error (.loop n) else goOn ({ · with asked := false })
  | .needs (.of i path q) _ => .error (.answer i path q)
  | .needs (.nothing why) _ => unclear why
  | .needs (.term op args) here => match here with
    | some (c, left) => do
      -- the steps until there are taken before anybody knows more
      let rest ← lacking op args (ofConf c)
      return { rest with plan := rest.plan.map (.go (S.budget - left)) }
    | none => lacking op args a
  | .halts (.ends c) =>
    let b := ofConf c
    match course.last, S.second with
    | some last, _ => if course.got == texts.length && decide (b.log = last) then .ok { plan := some .ends, cases := 1 } else breaks
    | none, none => if b.isQuiet then .ok { plan := some .ends, cases := 1 } else breaks
    | none, some a₂ =>
      if !lasting p K b.log then unclear "the first script prints something that nothing is known of" else do
      let rest ← find S { course with got := 0, last := some b.log } (reads.map ({ · with over := true })) (ofUnknowns K) k a₂ questions probes { trail with opens := [] }
      return { rest with plan := rest.plan.map .next }
  | .halts (.waits c) =>
    let b := ofConf c
    match course.last with
    | none =>
      if S.second.isNone && !b.isQuiet then breaks else
      if !lasting p K b.log then unclear "the first script prints something that nothing is known of" else
      let K' := withText p K b.store.size k
      match answered (p := p) S.P K' k b with
      | some a' => do
        let rest ← find S { course with texts := texts ++ [k], got := course.got + 1, seen := course.seen ++ [b.log] } reads K' (k + 1) a' questions probes trail
        return { rest with plan := rest.plan.map .answer }
      | none => unclear "it waits for something else"
    | some _ => match texts[course.got]? with
      | none => breaks
      | some r =>
        if course.seen[course.got]? != some b.log then breaks else
        match answered (p := p) S.P K r b with
        | some a' => do
          let rest ← find S { course with got := course.got + 1 } reads K k a' questions probes trail
          return { rest with plan := rest.plan.map .answer }
        | none => unclear "it waits for something else"
  | .halts (.sees c) =>
    let b := ofConf c
    if !callsParse S.P c then match lookOf p K b with
      | .ok l => do
        let rest ← find S course reads (l.knows K k b) k (l.after b) questions probes trail
        return { rest with plan := rest.plan.map .look }
      | .error (some (op, args)) => lacking op args b
      | .error none => unclear "a regular expression that is no single set of characters looks through a text that nobody knows"
    else match callOf p S.P K b with
    | none => unclear "the text that it reads is too long, or the page has other prototypes"
    | some call =>
      let n := b.store.size
      let before := course.before call.text
      let K₁ := K.more n k (errorCells call.error n) []
      let error := if !mayFail before then .ok { plan := some .ends } else
        find S { course with readings := { text := call.text, form := none } :: course.readings } (reads ++ [{ text := call.text, form := none }]) K₁ k
          (call.after b (.throw (.obj n)) (errorCells call.error n)) questions probes trail
      match error, formOf before with
      | .error q, _ => .error q
      | .ok error, some f => parse S course reads K k b call questions probes trail error f
      | .ok error, none => .ok { error with plan := error.plan.map fun e => .parse [] e [] }

/-- The forms of an answer, one after the other, the smallest ones first. -/
partial def parse (S : Setting p) (course : Course) (reads : List Read) (K : Knowledge sorts) (k : Nat) (b : Small) (call : Call) (questions : Nat) (probes : List (List Nat)) (trail : Trail) (error : Found)
    (begins : Answer) : Outcome := do
  let texts := course.texts
  let n := b.store.size
  let known := knownOf (course.before call.text)
  let run (f : Answer) (cases : Nat) : Outcome :=
    let trail := { trail with cases }
    let B := call.base known k f
    let s := Json.small B (n + 1) k f
    find S { course with readings := readAs call.text known k f :: course.readings } (reads ++ [{ text := call.text, form := some f, parts := partsOf B (n + 1) k [] f }])
      (K.more n k (valueCells B n k f) s.shapes) (k + s.shapes.length) (call.after b (.normal (.record n)) (valueCells B n k f)) questions probes trail
  let mut asked : List Json.Asked := []
  let mut forms : List Answer := [begins]
  let mut found : List (Option Found) := [none]
  let mut looked := 0
  repeat
    let open_ := (forms.zip found).filterMap fun (f, r) => match r with | none => some f | some _ => none
    if open_.isEmpty || looked ≥ S.most then break
    -- the smallest forms that are left, side by side
    let least := (open_.map sizeOf).foldl min 1000000
    let now := (open_.filter fun f => sizeOf f == least).take 32
    looked := looked + now.length
    let before := trail.cases + found.foldl (fun n r => n + (r.map (·.cases)).getD 0) 0
    let outcomes := (now.map fun f => (f, Task.spawn fun _ => run f before)).map fun (f, t) => (f, t.get)
    for (f, outcome) in outcomes do
      let here := shapeText f
      let some i := (forms.zip found).findIdx? fun (g, r) => r.isNone && shapeText g == here | continue
      match outcome with
      | .ok r => found := found.set i (some r)
      | .error (.loop n) => return ← .error (.loop n)
      | .error (.answer j path q) =>
        if j < reads.length then return ← .error (.answer j path q)
        let parts := f.ask q path
        if parts.length ≤ 1 then
          found := found.set i (some { unclear := [(replies texts (reads ++ [{ text := call.text, form := some f }]) probes, "a question without an answer")], cases := 1 })
        else
          asked := asked ++ [⟨i, path, q⟩]
          forms := forms.eraseIdx i ++ parts
          found := found.eraseIdx i ++ parts.map fun _ => none
  let results := (forms.zip found).map fun (_, r) => r.getD { left := 1 }
  let all := results.foldl Found.and error
  let plans := results.mapM (·.plan)
  return { all with plan := match error.plan, plans with | some e, some each => some (.parse asked e each) | _, _ => none }
end

/-- What one search finds for a page that asks for its first answer there. -/
def searchOnce (S : Setting p) (a : Small) : Except String Found :=
  match find S {} [] nothingYet firstUnknown a 200 [] {} with
  | .ok r => .ok r
  | .error _ => .error "a question about an answer that was never read"

/-- How many rounds the search looks at in the end, of a loop of which nothing can be said. -/
def mostRounds : Nat := 9

/-- What the search finds for a page, and which of its examples `confirm` says something of. It goes in rounds, and each one looks at more forms of every answer: a page
with two answers has as many cases as there are pairs of forms. It ends with a plan, or when nothing is left to look at. When it is clear that there is no plan, the next
round is twice as large, and one with some hundred cases is enough for the examples. Else it is four times as large, since all of them have to be looked at.

Of a loop of which nothing can be said it looks at a few rounds first. When an example comes of that, this is the answer. Else it looks at more of them. -/
partial def searchWith {β : Type} (S : Setting p) (confirm : Example → Option β) (a : Small) (most : Nat := 16) : Except String (Found × List β) := do
  let found ← searchOnce (p := p) { S with most } a
  let isClean := found.examples.isEmpty && found.unclear.isEmpty
  let isLast := found.plan.isSome || found.left = 0 || most ≥ S.most || found.cases ≥ (if isClean then 20000 else 400)
  if !isLast && !found.isCut then return ← searchWith S confirm a (if isClean then 4 * most else 2 * most)
  let real := ((found.examples.take 128).map fun e => Task.spawn fun _ => confirm e).filterMap Task.get
  if found.isCut && real.isEmpty && S.rounds < mostRounds then return ← searchWith { S with rounds := 3 * S.rounds } confirm a most
  return (found, real)

/-- The same when nobody asks for examples. -/
def searchFrom (S : Setting p) (a : Small) : Except String Found := (searchWith (β := Unit) S (fun _ => none) a).map (·.1)

/-- The same for a page from its beginning. -/
def search (S : Setting p) (src : Source) : Except String Found :=
  match startOf (p := p) S.P S.budget src with
  | none => .error "the page never asks for an answer"
  | some a => searchFrom S a

end

end Facts.Answers
