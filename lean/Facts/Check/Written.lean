import Facts.Check.Answers
import Facts.Pages.Writes

/-!
# What does this page write for a text?

`facts-check written <page.js>` says of a page that gets one text from `answer()` what it writes for it, whatever the text is: a tree of questions about the text, with pieces of a text at its ends
(spec 027 FR9). `written_prints` is the theorem for what the tool says.
-/

namespace Facts.Writes

open Ecma Ecma.Machine EcmaEngine Facts.Answers

section
variable {p : EcmaEngine.Profile}

/-- What can be said in one engine, or why nothing can. -/
def found (budget : Nat) (src : Source) (p : EcmaEngine.Profile) : Except String Written :=
  let P := (program p).plain
  let start := startOf (p := p) P budget src
  match start with
  | none => .error "the page never asks for a text"
  | some a =>
    let S : Setting p := { P, budget, most := mostForms }
    match searchFrom S a with
    | .error why => .error why
    | .ok f => match f.plan with
      | none => .error ("; ".intercalate ((f.unclear.map (·.2)).eraseDups ++ (if f.examples.isEmpty then [] else ["some text leads to an error that nobody catches"]) ++ (if f.left = 0 then [] else ["there are too many cases"])))
      | some plan => match writes (p := p) P budget start plan with
        | some (.writes w) => .ok w
        | some .never => .error "the page never comes to an end"
        | none => .error "the page asks the text something else than whether it is this or that one, or it reads it as JSON"

/-- What it says is right for that engine. -/
theorem found_writes {budget : Nat} {src : Source} {w : Written} (h : found budget src p = .ok w) :
    ∃ plan, writes (p := p) (program p).plain budget (startOf (p := p) (program p).plain budget src) plan = some (.writes w) := by
  unfold found at h
  simp only at h
  split at h
  · cases h
  next a ha =>
  split at h
  · cases h
  next f hf =>
  split at h
  · cases h
  next plan hp =>
  split at h
  · next w' hw => cases h; exact ⟨plan, hw⟩
  · cases h
  · cases h

end

/-- What the engines of all browsers say, if it's the same. They are asked at the same time. -/
def inEach (budget : Nat) (src : Source) : Except String Written :=
  let asked := Page.browsers.map fun p => Task.spawn fun _ => found budget src p
  match asked.map Task.get with
  | .ok w :: rest => match rest.find? fun r => match r with | .ok w' => decide (w' ≠ w) | .error _ => true with
    | none => .ok w
    | some (.error why) => .error why
    | some (.ok _) => .error "the engines don't write the same"
  | .error why :: _ => .error why
  | [] => .error "no engine"

/-- spec 027 FR9: what the tool says is what the page writes, for every text, in the engine of each browser. -/
theorem written_prints {budget : Nat} {src : Source} {w : Written} (h : inEach budget src = .ok w) : Prints src w.of := by
  unfold inEach at h
  simp only at h
  split at h
  case h_2 => cases h
  case h_3 => cases h
  next w₀ rest hall =>
  split at h
  case h_2 => cases h
  case h_3 => cases h
  next none =>
  cases h
  have all : ∀ p ∈ Page.browsers, found budget src p = .ok w := by
    intro p hp
    have mem : found budget src p ∈ (Page.browsers.map fun p => Task.spawn fun _ => found budget src p).map Task.get := by
      rw [List.map_map]; exact List.mem_map.2 ⟨p, hp, rfl⟩
    rw [hall] at mem
    rcases List.mem_cons.1 mem with e | hm
    · exact e
    · have := List.find?_eq_none.1 none _ hm
      cases hf : found budget src p with
      | error why => rw [hf] at this; exact absurd rfl this
      | ok w' => rw [hf] at this; rw [Decidable.byContradiction fun ne => this (decide_eq_true ne)]
  have plans (p : EcmaEngine.Profile) (hp : p ∈ Page.browsers) := found_writes (all p hp)
  have choose : ∃ plan : EcmaEngine.Profile → Plan, ∀ p ∈ Page.browsers, writes (p := p) (program p).plain budget (startOf (p := p) (program p).plain budget src) (plan p) = some (.writes w) := by
    refine ⟨fun p => if h : p ∈ Page.browsers then (plans p h).choose else .ends, fun p hp => ?_⟩
    show writes (p := p) _ budget _ (if h : p ∈ Page.browsers then (plans p h).choose else .ends) = _
    rw [dite_eq_left hp]; exact (plans p hp).choose_spec
  obtain ⟨plan, hp⟩ := choose
  exact prints hp

/-! ## What the tool says -/

def Piece.says : Piece → String
  | .always s => s.quote
  | .text => "the text"
  | .escaped => "the text, escaped"

/-- The tree, one line for each question and each end. -/
def Written.says (before : String) : Written → List String
  | .text ps => [before ++ if ps.isEmpty then "nothing" else " ++ ".intercalate (ps.map Piece.says)]
  | .is s yes no => match yes, no with
    | .text _, _ => s!"{before}if the text is {s.quote}: {"".intercalate (yes.says "")}" :: no.says before
    | _, _ => s!"{before}if the text is {s.quote}:" :: yes.says (before ++ "  ") ++ no.says before

/-- `facts-check written`: what each page writes. It ends with 1 when that isn't known for one of them. -/
def written (budget : Nat) (files : List String) : IO UInt32 := do
  let mut bad := 0
  for path in files do
    let src := Source.ofString (← IO.FS.readFile path)
    match ← IO.lazyPure fun _ => inEach budget src with
    | .ok w => IO.println s!"{path} writes, for every text:\n{"\n".intercalate (w.says "  ")}"
    | .error why => bad := bad + 1; IO.println s!"{path}: it isn't known what it writes for every text: {why}"
    (← IO.getStdout).flush
  return if bad == 0 then 0 else 1

end Facts.Writes
