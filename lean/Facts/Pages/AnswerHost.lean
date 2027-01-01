import Facts.Pages.AnswerPage
import Facts.Pages.ClickHost
import Facts.Pages.Jobs

/-!
# The host of the page that gets an answer, with unknowns

The text of an answer is an unknown String. The host of a run with unknowns keeps what is known of each entry of the log: an error with what it says, or a line, with its
text where that doesn't depend on an answer. It has the promise jobs of the page (`Jobs`). `host_goes` says that the real host does the same with the texts in their place
(spec 025 FR2, spec 027 FR6).
-/

namespace Facts.Answers

open Ecma Ecma.Machine Host.Test
open Facts.Click (describe_sound)

/-- What is known of an entry of the log. -/
inductive Noted (S : Sorts) where
  | error (name message : String)
  /-- a line that is printed, and its text, if that is known -/
  | line (text : Option S.Str)

/-- What the host keeps: the log, the promise jobs that wait, and the Symbol that stands for the text of the next answer. -/
structure Kept (S : Sorts) where
  log : List (Noted S) := []
  jobs : Jobs S := {}
  text : Ref := 0

section
variable {M : Model}

/-- Whether an entry is what is known of it. -/
def Noted.Is : Noted M.toSorts → Entry → Prop
  | .error n m, e => e = .error .exception n m
  | .line (some s), e => e = .effect (Facts.line s)
  | .line none, e => e.isEffect = true

/-- The same of a whole log, entry by entry. -/
inductive Are : List (Noted M.toSorts) → List Entry → Prop where
  | nil : Are [] []
  | cons {a : Noted M.toSorts} {e : Entry} {as : List (Noted M.toSorts)} {es : List Entry} (h : a.Is e) (hs : Are as es) : Are (a :: as) (e :: es)

/-- What is known of a line with this text. -/
def noted : Value M → Noted M.toSorts
  | .str s => .line (some s)
  | _ => .line none

variable (M) in
/-- The host of a run with unknowns. It is asked for an answer, for what is left to do, and to print. It has promise jobs, and everything else it refuses. -/
@[reducible] def unknownHost (K : Knowledge M.toSorts) : HostOps M where
  State := Kept M.toSorts
  Choice := Bool
  op a args _ σ s := match s.jobs.op M a args σ with
    | some x => answerInside (fun jobs => { s with jobs }) x
    | none => match args with
      | [] => match Nat.beq a n%"Answers.AwaitAnswer" with
        | true => .choose fun b => match b with
          | true => some (.sym s.text, σ, s)
          | false => none
        | false => .stop (.unsupported a)
      | [v] => match Nat.beq a n%"HostPrint", Nat.beq a n%"HostReportError" with
        | true, _ => match K.shapeOf v with
          | some (.string _) => .value Host.unused σ { s with log := s.log ++ [noted v] }
          | _ => .stop (.unsupported a)
        | false, true => match K.describe σ v with
          | some (n, m) => .value Host.unused σ { s with log := s.log ++ [.error n m] }
          | none => .stop (.unsupported a)
        | false, false => .stop (.unsupported a)
      | _ => .stop (.unsupported a)

/-- The real host has logged what is known of the log here, and it has the same promise jobs. Nothing else waits in it. -/
structure HostUnder (F : Filling M.toSorts) (_ k' : Nat) (s : Kept M.toSorts) (t : State M) : Prop where
  logged : ∃ es, Logged t.ledger k' es ∧ Are s.log es
  jobs : s.jobs.Are F t
  idle : Idle t

theorem HostUnder.lasts (F : Filling M.toSorts) : Lasts (HostUnder F) := fun _ h => { h with logged := h.logged.imp fun _ h => ⟨h.1.later (by omega), h.2⟩ }

/-- Whether each address that the host has is below `n`. -/
def _root_.Facts.Knowledge.insideAnswers (K : Knowledge M.toSorts) (n : Nat) (s : Kept M.toSorts) : Bool := K.withinJobs n s.jobs

theorem HostUnder.agree {K : Knowledge M.toSorts} {F G : Filling M.toSorts} {n k k' : Nat} {s : Kept M.toSorts} {t : State M} (h : HostUnder F k k' s t) (hA : Agree K n F G)
    (hi : K.insideAnswers n s = true) : HostUnder G k k' s t := ⟨h.logged, h.jobs.agree hA hi, h.idle⟩

/-- What a choice of the page is here: an answer, when the unknown that comes next is its text, or nothing that can happen. -/
def standsFor (u : Ref → Option (LanguageValue M.toSorts)) (s : Kept M.toSorts) (ch : Host.Choice) (x : Bool) : Prop :=
  match textOf? M ch with
  | some t => x = true ∧ u s.text = some ⟨.str (M.strOfUnits t), rfl⟩
  | none => x = false

/-! ## The real host does the same -/

theorem op_await (k : Nat) (σ : M.Store) (s : State M) :
    (hostOps M).op n%"Answers.AwaitAnswer" [] k σ s = .choose fun ch => (textOf? M ch).map fun t => (.str (M.strOfUnits t), σ, s) := rfl
/-- What the host does with its jobs, lean-web's test host does. -/
theorem op_ofJobs {a : AlgId} (h : a ∈ jobNames) (args : List (Value M)) (k : Nat) (σ : M.Store) (s : State M) :
    (hostOps M).op a args k σ s = (Host.Test.environment M).toOps.op a args k σ s := by
  have no : ∀ b ∈ jobNames, Nat.beq b n%"Answers.AwaitAnswer" = false := by decide
  show (match Nat.beq a n%"Answers.AwaitAnswer" with | true => _ | false => _) = _
  rw [no a h]
theorem op_print (t : M.Str) (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostPrint" [.str t] k σ s =
    .value Host.unused σ { s with ledger := s.ledger.log k (line t) } := rfl
theorem op_report (v : Value M) (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostReportError" [v] k σ s =
    .value Host.unused σ { s with ledger := s.ledger.report k .exception (Host.Test.describe σ v).1 (Host.Test.describe σ v).2 } := rfl

theorem also {as : List (Noted M.toSorts)} {es : List Entry} {a : Noted M.toSorts} {e : Entry} (h : Are as es) (he : a.Is e) : Are (as ++ [a]) (es ++ [e]) := by
  induction h with
  | nil => exact .cons he .nil
  | cons h _ ih => exact .cons h ih

theorem HostUnder.log {F : Filling M.toSorts} {k k' : Nat} {s : Kept M.toSorts} {t : State M} (h : HostUnder F k k' s t) {a : Noted M.toSorts} {x : M.Str} (ha : a.Is (.effect (line x))) :
    HostUnder F (k + 1) (k' + 1) { s with log := s.log ++ [a] } { t with ledger := t.ledger.log (k' + 1) (line x) } where
  logged := h.logged.imp' _ fun _ h => ⟨h.1.log _, also h.2 ha⟩
  jobs := ⟨h.jobs.queue, h.jobs.causes, h.jobs.current⟩
  idle := ⟨h.idle.tasks, h.idle.timers, h.idle.lists⟩

theorem HostUnder.report {F : Filling M.toSorts} {k k' : Nat} {s : Kept M.toSorts} {t : State M} (h : HostUnder F k k' s t) (name message : String) :
    HostUnder F (k + 1) (k' + 1) { s with log := s.log ++ [.error name message] } { t with ledger := t.ledger.report (k' + 1) .exception name message } where
  logged := h.logged.imp' _ fun _ h => ⟨h.1.report _ _ _, also h.2 rfl⟩
  jobs := ⟨h.jobs.queue, h.jobs.causes, h.jobs.current⟩
  idle := ⟨h.idle.tasks, h.idle.timers, h.idle.lists⟩

variable {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop}

/-- spec 025 FR2: the real host does what the other one does, with values in the place of the unknowns. Where the other one refuses something, nothing is said of it. -/
theorem host_goes (nb : F.both = false) (hs : Fills M F R) (hF : F.Knows K) :
    HostGoes (unknownHost M K) (hostOps M) (fun s _ => standsFor F.unknown s) F R (HostUnder F) := by
  intro a args σ τ s t k k' hR hh
  simp only [unknownHost]
  split
  · next x hx =>
    have hn := Jobs.op_named hx
    show AnswersAlike _ _ _ _ _ ((hostOps M).op a (args.map F.val) (k' + 1) τ t)
    rw [op_ofJobs hn]
    exact (jobs_go nb hs hR hh.jobs hh.idle hx (k' + 1)).part fun h =>
      ⟨hh.logged.imp fun _ hl => ⟨(hl.1.of_entries h.2.effects h.2.errors).later (Nat.le_succ _), hl.2⟩, h.1, hh.idle.only h.2⟩
  rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · dsimp only
    split
    · next ha =>
      obtain rfl := Nat.beq_eq.mp ha
      show AnswersAlike _ _ _ _ _ ((hostOps M).op n%"Answers.AwaitAnswer" [] (k' + 1) τ t)
      rw [op_await]
      refine .choose fun ch x hx => ?_
      unfold standsFor at hx
      cases ht : textOf? M ch with
      | none => rw [ht] at hx; cases hx; exact .inl ⟨rfl, rfl⟩
      | some u =>
        rw [ht] at hx
        obtain ⟨rfl, hu⟩ := hx
        refine .inr ⟨.sym s.text, σ, τ, s, t, rfl, ?_, hR, HostUnder.lasts F 0 hh⟩
        rw [Option.map_some, F.val_sym_unknown hu]
    · exact .stop
  · dsimp only
    split
    · next ha =>
      obtain rfl := Nat.beq_eq.mp ha
      split
      · next most hv =>
        have hx := shapeOf_has hF hv
        have ht : ∃ x, F.val v = .str x := by revert hx; generalize F.val v = w; intro hx; cases hx; exact ⟨_, rfl⟩
        obtain ⟨x, hx⟩ := ht
        show AnswersAlike _ _ _ _ _ ((hostOps M).op n%"HostPrint" [F.val v] (k' + 1) τ t)
        have is : (noted v).Is (.effect (line x)) := by
          cases v <;> first
            | (cases hx; rfl)
            | rfl
        rw [hx, op_print]
        exact .value (v := .enum _) hR (hh.log is)
      · exact .stop
    · next _ ha =>
      obtain rfl := Nat.beq_eq.mp ha
      split
      · next n m hd =>
        show AnswersAlike _ _ _ _ _ ((hostOps M).op n%"HostReportError" [F.val v] (k' + 1) τ t)
        rw [op_report, describe_sound hs hF hR hd]
        exact .value (v := .enum _) hR (hh.report ..)
      · exact .stop
    · exact .stop
  · exact .stop

end

end Facts.Answers
