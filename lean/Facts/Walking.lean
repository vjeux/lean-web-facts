import Ecma.Machine.Walk
import Facts.Loaded

/-!
# A run in the kernel, with the walks over a syntax tree in one go

Most of the steps that read a script are walks: `Contains` and `AllPrivateIdentifiersValid` go over a whole tree and find nothing, again and again. Compiled code takes them in one go
(`Ecma.Machine.runWalking`), and lean-web has the proof that this is the same run, step for step (`run_eq`). Here that is used by the kernel, which would take the steps one by one. React's
`react-jsx-runtime.production.js` takes it 14 seconds to read, in place of 54.

`run_part` cuts a long run into parts, each of which is a theorem of its own. `found_walks` is for a function of a loaded script: put `rw [found_walks]` in front of `kernel_computes`.
-/

namespace Facts

open Ecma Ecma.Machine

section
variable {M : Model} {P : Machine.Program} {H : HostOps M}

/-- `run`, for the kernel. -/
theorem run_walks (n : Nat) (c : Config M H) (cs : List H.Choice) : run n P H c cs = runWalking n P H c cs := by rw [run_eq]

/-- Where a run goes on that has used up its steps. -/
theorem run_more : ∀ {n m : Nat} {c c' : Config M H} {cs cs' : List H.Choice}, run n P H c cs = .outOfSteps c' cs' → run (n + m) P H c cs = run m P H c' cs'
  | 0, m, c, c', cs, cs', h => by cases h; rw [Nat.zero_add]
  | n + 1, m, c, c', cs, cs', h => by
    rw [Nat.add_right_comm, show run (n + m + 1) P H c cs = _ by unfold run; rfl]
    unfold run at h
    revert h
    cases step P H c with
    | next d => exact fun h => run_more h
    | needs d f => cases cs with
      | nil => intro h; cases h
      | cons x cs =>
        simp only
        cases f x with
        | none => intro h; cases h
        | some d => exact fun h => run_more h
    | done | stop => intro h; cases h

/-- A run without choices has none left either. -/
theorem run_none : ∀ {n : Nat} {c c' : Config M H} {cs' : List H.Choice}, run n P H c [] = .outOfSteps c' cs' → cs' = []
  | 0, _, _, _, h => by cases h; rfl
  | n + 1, c, c', cs', h => by
    unfold run at h
    revert h
    cases step P H c with
    | next d => exact fun h => run_none h
    | needs | done | stop => intro h; cases h

/-- spec 031 DEC-3: one part of a long run. What is left to do after it goes on from `c'`. So the kernel can look at each part alone, and at several at the same time. -/
theorem run_part {n m : Nat} {c c' : Config M H} {cs cs' : List H.Choice} (h : runWalking n P H c cs = .outOfSteps c' cs') : run (n + m) P H c cs = run m P H c' cs' :=
  run_more ((run_walks n c cs).trans h)

end

/-! ## A loaded script -/

namespace Pieces.Loaded

open EcmaEngine Facts.Exact

/-- `perform`, for the kernel. -/
def performWalks (P : Machine.Program) (a : AlgId) (args : List (Value Js)) (c : Config Js host) : Option (Value Js × Config Js host) :=
  match activate P a args c.store with
  | .ok (f, σ) => match runWalking enough P host { c with frames := [f], store := σ } [] with
    | .done (.completion t v _) c _ => match Nat.beq t n%"normal" with
      | true => some (v, c)
      | false => none
    | .done v c _ => some (v, c)
    | _ => none
  | .error _ => none

theorem perform_walks : perform = performWalks := by funext P a args c; unfold perform performWalks; rw [run_eq]; rfl

/-- `load`, for the kernel. -/
def loadWalks (P : Machine.Program) (script name : String) : Option (Ref × Config Js host) :=
  match realm P with
  | some c => match performWalks P n%"ParseScript" [.text (str script), realmOf c, .undefined] c with
    | some (script, c) => match performWalks P n%"ScriptEvaluation" [script] c with
      | some (_, c) => match performWalks P n%"Get" [fieldOf c (realmOf c) n%"GlobalObject", .str (str name)] c with
        | some (.obj f, c) => some (f, c)
        | _ => none
      | none => none
    | none => none
  | none => none

theorem load_walks : load = loadWalks := by funext P script name; unfold load loadWalks; rw [perform_walks]; rfl

/-- `found`, for the kernel. -/
def foundWalks (P : Machine.Program) (script name : String) (told : List Told) (n : Nat) : Option (List Part) :=
  match loadWalks P script name with
  | some (f, c) => match Ground.of c.store, prototypes c with
    | some G, some O => match pieces P G O f c told n with
      | .ok ps => match ps.all (checkPiece (world P G O c) ps) && Nat.blt f G.store.size && c.context.all (fun r => Nat.blt r G.store.size) with
        | true => small ps
        | false => none
      | .error _ => none
    | _, _ => none
  | none => none

theorem found_walks : found = foundWalks := by funext P script name told n; unfold found foundWalks; rw [load_walks]; rfl

end Pieces.Loaded

end Facts
