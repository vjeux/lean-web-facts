import Facts.Check.Answers

/-!
# Do two scripts show the same, whatever the answers are?

`facts-check same --page answers <before.js> <after.js>…` asks for each other script whether it shows the same as the first one, whatever texts both get from `answer()`.
A yes is checked (`same_for_every_answer`). A no comes with answers for which they show something else, and both scripts were run with these on lean-web's machine before
(spec 027 FR8).
-/

namespace Facts.Answers

open Ecma Ecma.Machine EcmaEngine

/-! ## What a script does with some texts -/

/-- What a script does with these answers: what it has shown, and whether it asks for one more then. -/
structure Did where
  log : List Entry
  asks : Bool
deriving DecidableEq

section
variable {p : EcmaEngine.Profile}

/-- Without unknowns, and nothing where the model gives up. -/
def didWith (P : Machine.Program) (budget : Nat) (src : Source) (answers : List String) : Option Did :=
  let S := page p P
  let did (c : Config (Page.M p) (hostOps (Page.M p))) (asks : Bool) : Did := ⟨(shown (S.observe c)).log, asks⟩
  match Machine.run budget S.P S.H (S.start src) (answers.map sends) with
  | .done _ c _ => some (did c false)
  | .needsChoice c => some (did c true)
  | .stop .. | .outOfSteps .. => none

/-- How many characters two texts begin with that are the same. -/
def alike : List Char → List Char → Nat
  | a :: as, b :: bs => if a = b then alike as bs + 1 else 0
  | _, _ => 0

/-- A part of a text, from a little before this character on. -/
def around (i : Nat) (s : String) : String :=
  let cs := s.toList
  let start := if i ≤ 60 then 0 else i - 40
  s!"{if start = 0 then "" else "…"}{String.ofList ((cs.drop start).take 100)}{if start + 100 < cs.length then "…" else ""}"

/-- What two scripts do from the entry with this number on, in words. Of two long lines one sees where they differ. -/
def differAt (a b : Did) (i : Nat) : String × String :=
  let line (d : Did) : Option String := d.log[i]?.bind lineOf
  let at_ := match line a, line b with | some s, some t => alike s.toList t.toList | _, _ => 0
  let says (d : Did) : String := match d.log[i]? with
    | some (.error _ _ told) => s!"has an error that nobody catches, {nameOf told}"
    | some e => s!"prints {around at_ ((lineOf e).getD "something")}"
    | none => if d.asks then "asks for the next answer" else "has come to its end"
  (says a, says b)

/-- Answers with which two scripts show something else, and what each of them does where the difference begins. -/
structure Apart where
  texts : List String
  first : String
  other : String
  odd : Nat
  size : Nat
deriving Inhabited

/-- Where the two scripts do something else with some of these answers: the first ones of them, up to the one at which the difference is seen. -/
def apartWith (P : Machine.Program) (budget : Nat) (src out : Source) (texts : List String) : Option (List String × String × String) :=
  (List.range (texts.length + 1)).findSome? fun n =>
    let now := texts.take n
    match didWith (p := p) P budget src now, didWith (p := p) P budget out now with
    | some a, some b => if a = b then none else
      let at_ := ((List.range (max a.log.length b.log.length)).find? fun i => a.log[i]? != b.log[i]?).getD (max a.log.length b.log.length)
      some (now, differAt a b at_)
    | _, _ => none

/-- An example with texts that really show a difference. -/
def confirmApart (S : Setting p) (src out : Source) (e : Example) : Option Apart :=
  (textsOf e).findSome? fun texts => (apartWith (p := p) S.P S.budget src out texts).map fun (texts, first, other) =>
    { texts, first, other, odd := e.replies.foldl (fun n r => n + r.odd + r.broken) 0, size := e.replies.foldl (fun n r => n + r.size) 0 }

/-- What the tool says of two scripts in one engine. -/
inductive Likeness where
  /-- They show the same for every answer. `cases` is how many runs of both that took. -/
  | same (cases : Nat)
  | apart (examples : List Apart)
  | unknown (why : List String)
deriving Inhabited

/-- Where both scripts ask for their first answer. -/
def bothStarts (P : Machine.Program) (budget : Nat) (src out : Source) : Option Small × Option Small :=
  let second := Task.spawn fun _ => startOf (p := p) P budget out
  (startOf (p := p) P budget src, second.get)

def likeness (budget : Nat) (src out : Source) (p : EcmaEngine.Profile) : Likeness :=
  let P := (program p).plain
  -- Until its first answer each script runs once, and both at the same time. The search and the check go on from there.
  let starts := bothStarts (p := p) P budget src out
  match starts with
  | (_, none) => .unknown ["the second script never asks for an answer"]
  | (none, _) => .unknown ["the page never asks for an answer"]
  | (some a, some a₂) =>
    let S : Setting p := { P, budget, most := mostForms, second := some a₂ }
    match searchFrom S a with
    | .error why => .unknown [why]
    | .ok found =>
      let examples := ((found.examples.take 128).map fun e => Task.spawn fun _ => confirmApart S src out e).filterMap Task.get
      if !examples.isEmpty then .apart examples else
      match found.plan with
      | some plan => match checkTwoFrom (p := p) P budget (some a) (some a₂) plan with
        | true => .same found.cases
        | false => .unknown ["a plan was found, and the check says no to it"]
      | none =>
        let with_ (e : Example) := " and then ".intercalate (((textsOf e).headD []).map fun t => if t.isEmpty then "any text" else t)
        .unknown ((found.unclear.map fun (e, why) => s!"{why}, for example with {with_ e}") ++
          (match found.examples with
            | [] => []
            | e :: _ => [s!"in {found.examples.length} cases they compute what they show in another way, and no text was found that shows a difference, for example for {with_ e}"]) ++
          (if found.left = 0 then [] else [s!"after {found.cases} cases {found.left} forms of an answer are left that nobody looked at"]))

/-- A yes of the tool is one of the check. -/
theorem likeness_same {budget : Nat} {src out : Source} {n : Nat} (h : likeness budget src out p = .same n) : ∃ plan, checkTwo (p := p) (program p).plain budget src out plan = true := by
  unfold likeness at h
  simp only at h
  split at h
  · cases h
  · cases h
  next a a₂ both =>
  have one : startOf (p := p) (program p).plain budget src = some a := congrArg Prod.fst both
  have two : startOf (p := p) (program p).plain budget out = some a₂ := congrArg Prod.snd both
  repeat' split at h
  all_goals first | (cases h; done) | skip
  next yes => exact ⟨_, by unfold checkTwo; rw [one, two]; exact yes⟩

end

/-! ## What the tool says -/

def Apart.before (a b : Apart) : Bool :=
  let text (s : Apart) := s.texts.foldl (fun n t => n + t.length) 0
  if a.odd ≠ b.odd then a.odd < b.odd else if a.size ≠ b.size then a.size < b.size else text a ≤ text b

/-- Each difference once, with the answers that show it, and those first that a server is most likely to send. -/
def Likeness.describe : Likeness → List String
  | .same cases => ["the same for every answer", s!"  {cases} cases, for texts with a length of up to {mostText}", s!"  {takenForGranted}"]
  | .apart examples =>
    let sorted := examples.mergeSort Apart.before
    let differences := (sorted.map fun e => (e.first, e.other)).eraseDups
    "something else with some answers" :: ((differences.take mostShown).flatMap fun (first, other) =>
      let texts := ((sorted.filter fun e => (e.first, e.other) == (first, other)).map (·.texts)).eraseDups
      ["  the first script " ++ first, "  this one " ++ other] ++ (texts.take mostShown).map (fun t => s!"    {if t.isEmpty then "before the first answer" else showing t}") ++
        (if texts.length > mostShown then [s!"    and {texts.length - mostShown} more like these"] else [])) ++
      (if differences.length > mostShown then [s!"  and {differences.length - mostShown} more differences"] else [])
  | .unknown why => "it isn't known whether they show the same for every answer" :: (why.eraseDups.take 8).map (s!"  {·}")

/-- The answer for two scripts in each engine, and what the tool says. -/
def compareWith (budget : Nat) (src out : Source) : IO (Bool × String) := do
  let said ← (Engines.engines.map fun (name, p) => (name, Task.spawn fun _ => likeness budget src out p)).mapM fun (name, t) => return (name, ← IO.wait t)
  let isSame := said.all fun | (_, .same _) => true | _ => false
  let texts := said.map fun (name, l) => (name, l.describe)
  let says := match (texts.map (·.2)).eraseDups with
    | [lines] => lines
    | _ => texts.flatMap fun (name, lines) => match lines with
      | first :: rest => s!"in {name} {first}" :: rest
      | [] => []
  return (isSame, "\n".intercalate says)

end Facts.Answers
