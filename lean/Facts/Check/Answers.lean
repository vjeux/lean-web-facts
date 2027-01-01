import Facts.Check.Engines
import Facts.Pages.AnswerSearch

/-!
# Can an answer break this page?

`facts-check answers <page.js>` says one of three things of a page that gets its answers from `answer()`: that no answer leads to an error that nobody catches, which
answer does, or that it doesn't know. A promise that is rejected without a handler is such an error. The first one is checked (`never_throws`), and each answer that it
shows was run as it is on lean-web's machine before (spec 027 FR6).
-/

namespace Facts.Answers

open Ecma Ecma.Machine EcmaEngine

/-! ## Where an error comes from -/

/-- An error that nobody caught, as one line that says what and where. -/
structure Blame where
  line : Nat
  says : String
deriving BEq, Inhabited

section
variable {p : EcmaEngine.Profile}

/-- The part of the script that an activation is about, if it is one of the script. -/
def nodeOf (P : Machine.Program) (σ : EcmaEngine.Store) (src : List Nat) : Frame sorts → Option ParseNode
  | .alg f _ L _ => match P.def? f with
    | some (.proc q) => match q.node.map (local? L) with
      | some (.node t n) => match σ.field t n%"Text" with
        | .text s => if s.units == src then some n else none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def rangeOf : ParseNode → Nat × Nat
  | .node _ _ _ _ a b _ _ => (a, b)
  | .term a b => (a, b)
  | .absent => (0, 0)

/-- A part of the script on one line. -/
def excerpt (src : List Nat) (n : ParseNode) : String :=
  let (a, b) := rangeOf n
  let words := (((Source.toText ((src.take b).drop a)).map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter (· ≠ "")
  let s := " ".intercalate words
  if s.length ≤ 70 then s else (s.take 67).toString ++ "..."

/-- What an activation of GetValue reads when it fails: a name of *undefined* or of *null*. -/
def readsNothing (σ : EcmaEngine.Store) : Frame sorts → Option String
  | .alg f _ L _ => match Nat.beq f n%"GetValue", local? L 0 with
    | true, .record r =>
      let name := match σ.field r n%"ReferencedName" with | .str s => some (quoted s) | _ => none
      match name, σ.field r n%"Base" with
      | some s, .undefined => some s!"reads {s} of undefined"
      | some s, .null => some s!"reads {s} of null"
      | _, _ => none
    | _, _ => none
  | _ => none

/-- Where a callback was given to a promise, when an activation is a job that calls it. -/
def callbackOf (σ : EcmaEngine.Store) (made : List (Nat × Blame)) : Frame sorts → Option Blame
  | .alg _ _ L _ => L.toList.findSome? fun
    | .record r => match σ.field r n%"Handler" with
      | .record h => (made.find? fun m => m.1 == (h : Nat)).map (·.2)
      | _ => none
    | _ => none
  | _ => none

/-- What happens where the run is, in the words of the script. A callback that is no function of the script, such as `JSON.parse` in `.then(JSON.parse)`, is called from
no place in it, so this says where it was given to the promise. -/
def whereNow (P : Machine.Program) (src : List Nat) (σ : EcmaEngine.Store) (made : List (Nat × Blame)) (fs : List (Frame sorts)) : Blame :=
  match fs.findSome? (nodeOf P σ src) with
  | some n => { line := ((src.take (rangeOf n).1).filter (· == 10)).length + 1, says := ((fs.take 3).findSome? (readsNothing σ)).getD (excerpt src n) }
  | none => (fs.findSome? (callbackOf σ made)).getD { line := 0, says := "before the script" }

/-- The name of an error, as its class has it. -/
def nameOf (message : String) : String := (((message.splitOn "named \"").getD 1 "").splitOn "\"").headD ""

/-- Whether a cell is an error, or a callback that is given to a promise. -/
def isNoted (σ : EcmaEngine.Store) (r : Nat) : Bool := !(σ.field r n%"ErrorData").isAbsent || σ.kind r == some n%"JobCallback Record"

/-- The value that a page reports next, when a run has just come to that: one that nothing caught, or that of a promise which was rejected without a handler. -/
def reportedNow : List (Frame sorts) → Option (Val sorts)
  | .alg f 0 L _ :: fs => match Nat.beq f n%"Page.Report", Nat.beq f n%"Page.Tell", fs with
    | true, _, _ => some (local? L 0)
    | false, true, .alg g _ _ _ :: _ => if Nat.beq g n%"Page.NotifyAboutRejectedPromises" then some (local? L 0) else none
    | _, _, _ => none
  | _ => none

/-- A run without unknowns, with where each error was made. At its end it gives the errors that nobody caught. -/
partial def blames (P : Machine.Program) (src : List Nat) (c : Config (Page.M p) (hostOps (Page.M p))) (choices : List Host.Choice) (made : List (Nat × Blame)) (thrown : Blame)
    (reported : List Blame) : List Blame :=
  let next (c' : Config (Page.M p) (hostOps (Page.M p))) (choices : List Host.Choice) : List Blame :=
    let σ : EcmaEngine.Store := c'.store
    let made := if σ.size > (c.store : EcmaEngine.Store).size && isNoted σ (σ.size - 1) then (σ.size - 1, whereNow P src σ made c.frames) :: made else made
    let thrown := match c.frames with | .alg f _ _ _ :: _ => if f == n%"Evaluation@ThrowStatement.1" then whereNow P src c.store made c.frames else thrown | _ => thrown
    let reported := match reportedNow c'.frames with
      | some (.obj r) => reported ++ [((made.find? fun m => m.1 == (r : Nat)).map (·.2)).getD thrown]
      | some _ => reported ++ [thrown]
      | none => reported
    blames P src c' choices made thrown reported
  match step P (hostOps (Page.M p)) c with
  | .next c' => next c' choices
  | .needs _ f => match choices with
    | ch :: rest => match f ch with
      | some c' => next c' rest
      | none => reported
    | [] => reported
  | _ => reported

/-! ## The verdict -/

/-- An answer that breaks the page, and the error that it leads to. -/
structure Shown where
  texts : List String
  error : String
  blame : Blame
  /-- how many parts of it are something else than an object, null, or missing: these are less likely to come from a server -/
  odd : Nat
  /-- how many of the texts are no JSON -/
  broken : Nat
  size : Nat
deriving Inhabited

/-- What the tool says of a page in one engine. -/
inductive Verdict where
  /-- No answer breaks it. `cases` is how many runs that took. -/
  | never (cases : Nat)
  | breaks (examples : List Shown)
  | unknown (why : List String)
deriving Inhabited

/-- How many forms of one answer are looked at. -/
def mostForms : Nat := 512

partial def oddIn : Json.Answer → Nat
  | .any | .null => 0
  | .object fs => fs.foldl (fun n f => n + (f.2.map oddIn).getD 0) 0
  | .array es => es.foldl (fun n e => n + oddIn e) 1
  | _ => 1

def Reply.odd : Reply → Nat
  | .json f => oddIn f
  | _ => 0

def Reply.broken : Reply → Nat
  | .notJson => 1
  | _ => 0

def Reply.size : Reply → Nat
  | .json f => sizeOf f
  | _ => 0

/-- An example with texts that really lead to an error. -/
def confirm (S : Setting p) (src : Source) (e : Example) : Option Shown :=
  (textsOf e).findSome? fun texts => match errorsWith (p := p) S.P S.budget src texts with
    | [] => none
    | error :: _ =>
      let blame := (blames (p := p) S.P src ((page p S.P).start src) (texts.map sends) [] { line := 0, says := "" } []).headD { line := 0, says := "" }
      some { texts, error := nameOf error, blame, odd := e.replies.foldl (fun n r => n + r.odd) 0, broken := e.replies.foldl (fun n r => n + r.broken) 0,
             size := e.replies.foldl (fun n r => n + r.size) 0 }

/-- What can be said in one engine. -/
def verdict (budget : Nat) (src : Source) (p : EcmaEngine.Profile) : Verdict :=
  let S : Setting p := { P := (program p).plain, budget, most := mostForms }
  let start := startOf (p := p) S.P budget src
  match (match start with | some a => searchFrom S a | none => .error "the page never asks for an answer") with
  | .error why => .unknown [why]
  | .ok found =>
    let examples := ((found.examples.take 128).map fun e => Task.spawn fun _ => confirm S src e).filterMap Task.get
    if !examples.isEmpty then .breaks examples else
    match found.plan with
    | some plan => match checkFrom (p := p) S.P budget start plan with
      | true => .never found.cases
      | false => .unknown ["a plan was found, and the check says no to it"]
    | none => .unknown ((found.unclear.map fun (e, why) => s!"{why}, for example with {" and then ".intercalate (((textsOf e).headD []).map fun t => if t.isEmpty then "any text" else t)}") ++
        (if found.examples.isEmpty then [] else [s!"{found.examples.length} cases look as if they break the page, and no text was found that does"]) ++
        (if found.left = 0 then [] else [s!"after {found.cases} cases {found.left} forms of an answer are left that nobody looked at"]))

end

/-! ## What the tool says -/

/-- The hypothesis of each theorem, for somebody who reads what the tool says. -/
def takenForGranted : String :=
  "Taken for granted, and not proved yet: JSON.parse of any text either throws a SyntaxError, or returns null, a boolean, a number, a string, or a new array or object of such " ++
    "values, and the text alone says which."

def Shown.before (a b : Shown) : Bool :=
  let text (s : Shown) := s.texts.foldl (fun n t => n + t.length) 0
  if a.odd ≠ b.odd then a.odd < b.odd else if a.size ≠ b.size then a.size < b.size else text a ≤ text b

/-- The examples, one group for each place of the script where an error comes from, and in each the ones first that a server is most likely to send. Where several answers
lead there, those come first that are all JSON. -/
def grouped (examples : List Shown) : List (List Shown) :=
  let sorted := examples.mergeSort Shown.before
  let places := (sorted.map fun e => (e.blame, e.error)).eraseDups
  places.map fun at_ => (sorted.filter fun e => (e.blame, e.error) == at_).mergeSort fun a b => a.broken ≤ b.broken

/-- How many examples are shown for each place. -/
def mostShown : Nat := 3

def showing (texts : List String) : String := " and then ".intercalate (texts.map fun t => if t.isEmpty then "(any text)" else t)

def describe : Verdict → List String
  | .never cases => [s!"no answer leads to an error that nobody catches", s!"  {cases} cases, for texts with a length of up to {mostText}", s!"  {takenForGranted}"]
  | .breaks examples => "some answers lead to an error that nobody catches" :: (grouped examples).flatMap fun group =>
      let first := group.headD default
      let texts := (group.map (·.texts)).eraseDups
      s!"  line {first.blame.line}, {first.error}: {first.blame.says}" :: (texts.take mostShown).map (fun t => s!"    {showing t}") ++
        (if texts.length > mostShown then [s!"    and {texts.length - mostShown} more like these"] else [])
  | .unknown why => "it isn't known whether an answer can lead to an error that nobody catches" :: (why.eraseDups.take 8).map (s!"  {·}")

/-- Whether the answer is yes, no, or none. -/
def Verdict.word : Verdict → String
  | .never _ => "never"
  | .breaks _ => "breaks"
  | .unknown _ => "unknown"

/-- `facts-check answers`: the same question for each page, in the engine of each browser. It ends with 1 when some answer breaks a page, or when it doesn't know. In a
test the name of a file says what the tool has to say. -/
def answers (budget : Nat) (files : List String) (isTest : Bool) : IO UInt32 := do
  let mut bad := 0
  for path in files do
    let src := Source.ofString (← IO.FS.readFile path)
    let said ← (Engines.engines.map fun (name, p) => (name, Task.spawn fun _ => verdict budget src p)).mapM fun (name, t) => return (name, ← IO.wait t)
    let words := said.map fun (_, v) => v.word
    let wanted := (((path.splitOn "/").getLastD path).splitOn "-").headD ""
    let isRight := if isTest then words.all (· == wanted) else words.all (· == "never")
    unless isRight do bad := bad + 1
    let mark := if isTest && !isRight then "WRONG: " else ""
    let texts := said.map fun (name, v) => (name, describe v)
    match (texts.map (·.2)).eraseDups with
    | [lines] => IO.println s!"{mark}{path}: {"\n".intercalate (if isTest then lines.take 1 else lines)}"
    | _ => for (name, lines) in texts do IO.println s!"{mark}{path}, {name}: {"\n".intercalate (if isTest then lines.take 1 else lines)}"
    (← IO.getStdout).flush
  return if bad == 0 then 0 else 1

end Facts.Answers
