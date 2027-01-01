import Facts.Pages.AnswerPage
import Facts.Pages.ClickHost
import Facts.Pages.Jobs

/-!
# The host of the page that gets an answer, with unknowns

The text of an answer is an unknown String. The host of a run with unknowns keeps what was printed as a value that may be an unknown (`Said`), so that one can say that
two pages print the same. It has the promise jobs of the page (`Jobs`). `host_goes` says that the real host does the same with the values in their place (spec 025 FR2,
spec 027 FR6, FR8).
-/

namespace Facts.Answers

open Ecma Ecma.Machine Host.Test
open Facts.Click (describe_sound string_shown)

/-- What the host keeps: the log, the promise jobs that wait, and the Symbol that stands for the text of the next answer. -/
structure Kept (S : Sorts) where
  log : List (Said S) := []
  jobs : Jobs S := {}
  text : Ref := 0

section
variable {M : Model}

/-- Whether each address in an entry of the log is below `n`, but for the unknowns. -/
def _root_.Facts.Knowledge.withinSaid (K : Knowledge M.toSorts) (n : Nat) : Said M.toSorts → Bool
  | .known _ => true
  | .printed v => K.within n v

/-- The text that a value is, if it is one. -/
def textOr : Value M → M.Str
  | .str s => s
  | _ => M.strLit u%""

theorem textUnder_sym (F : Filling M.toSorts) (r : Ref) : textUnder F.unknown (.sym r) = textOr (F.val (.sym r)) := by
  cases hu : F.unknown r with
  | none => rw [F.val_sym hu]; simp only [textUnder, hu]; rfl
  | some w =>
    rw [F.val_sym_unknown hu]
    obtain ⟨w, hw⟩ := w
    cases w <;> first
      | (simp only [textUnder, hu]; rfl)
      | cases hw

/-- What is printed stays the same text, when another filling says the same of the unknowns. -/
theorem entry_agree {K : Knowledge M.toSorts} {F G : Filling M.toSorts} {n : Nat} (hA : Agree K n F G) {s : Said M.toSorts} (h : K.withinSaid n s = true) :
    s.entry F.unknown = s.entry G.unknown := by
  cases s with
  | known => rfl
  | printed v => cases v <;> first
    | rfl
    | (simp only [Said.entry, textUnder_sym, hA.val h])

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
          | some (.string _) => .value Host.unused σ { s with log := s.log ++ [.printed v] }
          | _ => .stop (.unsupported a)
        | false, true => match K.describe σ v with
          | some (n, m) => .value Host.unused σ { s with log := s.log ++ [.known (.error .exception n m)] }
          | none => .stop (.unsupported a)
        | false, false => .stop (.unsupported a)
      | _ => .stop (.unsupported a)

/-- The real host has logged the same, with the values in the place of the unknowns, and it has the same promise jobs. Nothing else waits in it. -/
structure HostUnder (F : Filling M.toSorts) (_ k' : Nat) (s : Kept M.toSorts) (t : State M) : Prop where
  logged : Logged t.ledger k' (s.log.map (Said.entry F.unknown))
  jobs : s.jobs.Are F t
  idle : Idle t

theorem HostUnder.lasts (F : Filling M.toSorts) : Lasts (HostUnder F) := fun _ h => { h with logged := h.logged.later (by omega) }

/-- Whether each address that the host has is below `n`. -/
def _root_.Facts.Knowledge.insideAnswers (K : Knowledge M.toSorts) (n : Nat) (s : Kept M.toSorts) : Bool := K.withinJobs n s.jobs && s.log.all (K.withinSaid n)

theorem HostUnder.agree {K : Knowledge M.toSorts} {F G : Filling M.toSorts} {n k k' : Nat} {s : Kept M.toSorts} {t : State M} (h : HostUnder F k k' s t) (hA : Agree K n F G)
    (hi : K.insideAnswers n s = true) : HostUnder G k k' s t := by
  obtain ⟨hj, hl⟩ := Bool.and_eq_true_iff.1 hi
  exact ⟨List.map_congr_left (fun s hs => entry_agree hA (List.all_eq_true.1 hl s hs)) ▸ h.logged, h.jobs.agree hA hj, h.idle⟩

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

theorem HostUnder.log {F : Filling M.toSorts} {k k' : Nat} {s : Kept M.toSorts} {t : State M} (h : HostUnder F k k' s t) (v : Value M) :
    HostUnder F (k + 1) (k' + 1) { s with log := s.log ++ [.printed v] } { t with ledger := t.ledger.log (k' + 1) (line (textUnder F.unknown v)) } where
  logged := by rw [List.map_append]; exact h.logged.log _
  jobs := ⟨h.jobs.queue, h.jobs.causes, h.jobs.current⟩
  idle := ⟨h.idle.tasks, h.idle.timers, h.idle.lists⟩

theorem HostUnder.report {F : Filling M.toSorts} {k k' : Nat} {s : Kept M.toSorts} {t : State M} (h : HostUnder F k k' s t) (name message : String) :
    HostUnder F (k + 1) (k' + 1) { s with log := s.log ++ [.known (.error .exception name message)] } { t with ledger := t.ledger.report (k' + 1) .exception name message } where
  logged := by rw [List.map_append]; exact h.logged.report _ _ _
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
      ⟨(hh.logged.of_entries h.2.effects h.2.errors).later (Nat.le_succ _), h.1, hh.idle.only h.2⟩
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
        rw [hx, op_print, ← textUnder_val (string_shown hv) hx]
        exact .value (v := .enum _) hR (hh.log v)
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
