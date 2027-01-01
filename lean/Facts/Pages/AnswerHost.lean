import Facts.Pages.AnswerPage
import Facts.Pages.ClickHost

/-!
# The host of the page that gets an answer, with unknowns

The text of an answer is an unknown String. The host of a run with unknowns keeps what was printed, and how many answers came: each has a number of its own. `host_goes` says that the real
host does the same with the texts in their place (spec 025 FR2, spec 027 FR6).
-/

namespace Facts.Answers

open Ecma Ecma.Machine Host.Test
open Facts.Click (Quiet awaits_nothing string_shown describe_sound)

/-- The Symbol that stands for the text of an answer: no store has as many cells. -/
def textRef (n : Nat) : Ref := 2 ^ 42 + n

/-- What the host keeps: the log, and how many answers there were. -/
structure Kept (S : Sorts) where
  log : List (Said S) := []
  answers : Nat := 0

section
variable {M : Model}

variable (M) in
/-- The host of a run with unknowns. It is asked for an answer, for what is left to do, which is nothing, and to print. Everything else it refuses. -/
@[reducible] def unknownHost (K : Knowledge M.toSorts) : HostOps M where
  State := Kept M.toSorts
  Choice := Bool
  op a args _ σ s := match args with
    | [] => match Nat.beq a n%"Answers.AwaitAnswer", Nat.beq a n%"HostHasJob" || Nat.beq a n%"HostAwaitsTask" with
      | true, _ => .choose fun b => match b with
        | true => some (.sym (textRef s.answers), σ, { s with answers := s.answers + 1 })
        | false => none
      | false, true => .value (.bool false) σ s
      | false, false => .stop (.unsupported a)
    | [v] => match Nat.beq a n%"HostPrint", Nat.beq a n%"HostReportError" with
      | true, _ => match K.shapeOf v with
        | some (.string _) => .value Host.unused σ { s with log := s.log ++ [.printed v] }
        | _ => .stop (.unsupported a)
      | false, true => match K.describe σ v with
        | some (n, m) => .value Host.unused σ { s with log := s.log ++ [.known (.error .exception n m)] }
        | none => .stop (.unsupported a)
      | false, false => .stop (.unsupported a)
    | _ => .stop (.unsupported a)

/-- The real host has logged `es`, and then what the other one has, with these values for the unknowns. Nothing waits in it. -/
structure HostUnder (es : List Entry) (u : Ref → Option (LanguageValue M.toSorts)) (k k' : Nat) (s : Kept M.toSorts) (t : State M) : Prop where
  logged : Logged t.ledger k' (es ++ s.log.map (Said.entry u))
  quiet : Quiet t

theorem HostUnder.lasts (es : List Entry) (u : Ref → Option (LanguageValue M.toSorts)) : Lasts (HostUnder es u) :=
  fun j h => { h with logged := h.logged.later (by omega) }

/-- What a choice of the page is here: an answer, when the unknown that comes next is its text, or nothing that can happen. -/
def standsFor (u : Ref → Option (LanguageValue M.toSorts)) (s : Kept M.toSorts) (ch : Host.Choice) (x : Bool) : Prop :=
  match textOf? M ch with
  | some t => x = true ∧ u (textRef s.answers) = some ⟨.str (M.strOfUnits t), rfl⟩
  | none => x = false

/-! ## The real host does the same -/

theorem op_await (k : Nat) (σ : M.Store) (s : State M) :
    (hostOps M).op n%"Answers.AwaitAnswer" [] k σ s = .choose fun ch => (textOf? M ch).map fun t => (.str (M.strOfUnits t), σ, s) := rfl
theorem op_hasJob (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostHasJob" [] k σ s = .value (.bool !s.jobs.isEmpty) σ s := rfl
theorem op_awaitsTask (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostAwaitsTask" [] k σ s =
    .value (.bool (s.tasks.any (fun t => Nat.beq t.1 s.running) || (firstDue s.running s.timers).isSome || awaitsNotification σ s)) σ s := rfl
theorem op_print (t : M.Str) (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostPrint" [.str t] k σ s =
    .value Host.unused σ { s with ledger := s.ledger.log k (line t) } := rfl
theorem op_report (v : Value M) (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostReportError" [v] k σ s =
    .value Host.unused σ { s with ledger := s.ledger.report k .exception (Host.Test.describe σ v).1 (Host.Test.describe σ v).2 } := rfl

theorem HostUnder.log {es : List Entry} {u : Ref → Option (LanguageValue M.toSorts)} {k k' : Nat} {s : Kept M.toSorts} {t : State M} (h : HostUnder es u k k' s t)
    (v : Value M) : HostUnder es u (k + 1) (k' + 1) { s with log := s.log ++ [.printed v] }
      { t with ledger := t.ledger.log (k' + 1) (line (textUnder u v)) } where
  logged := by
    rw [List.map_append, ← List.append_assoc]
    exact h.logged.log _
  quiet := ⟨h.quiet.jobs, h.quiet.tasks, h.quiet.timers, h.quiet.lists⟩

theorem HostUnder.report {es : List Entry} {u : Ref → Option (LanguageValue M.toSorts)} {k k' : Nat} {s : Kept M.toSorts} {t : State M} (h : HostUnder es u k k' s t)
    (kind : Host.ErrorKind) (name message : String) : HostUnder es u (k + 1) (k' + 1) { s with log := s.log ++ [.known (.error kind name message)] }
      { t with ledger := t.ledger.report (k' + 1) kind name message } where
  logged := by
    rw [List.map_append, ← List.append_assoc]
    exact h.logged.report _ _ _
  quiet := ⟨h.quiet.jobs, h.quiet.tasks, h.quiet.timers, h.quiet.lists⟩

variable {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop}

/-- spec 025 FR2: the real host does what the other one does, with values in the place of the unknowns. Where the other one refuses something, nothing is said of it. -/
theorem host_goes (nb : F.both = false) (hs : Fills M F R) (hF : F.Knows K) (es : List Entry) :
    HostGoes (unknownHost M K) (hostOps M) (fun s _ => standsFor F.unknown s) F R (HostUnder es F.unknown) := by
  intro a args σ τ s t k k' hR hh
  rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · simp only [unknownHost]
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
        refine .inr ⟨.sym (textRef s.answers), σ, τ, { s with answers := s.answers + 1 }, t, rfl, ?_, hR, { HostUnder.lasts es _ 0 hh with }⟩
        rw [Option.map_some, F.val_sym_unknown hu]
    · next _ ha =>
      rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at ha
      rcases ha with rfl | rfl
      · show AnswersAlike _ _ _ _ _ ((hostOps M).op n%"HostHasJob" [] (k' + 1) τ t)
        rw [op_hasJob, hh.quiet.jobs]
        exact .value (v := .bool _) hR (HostUnder.lasts es _ 0 hh)
      · show AnswersAlike _ _ _ _ _ ((hostOps M).op n%"HostAwaitsTask" [] (k' + 1) τ t)
        rw [op_awaitsTask, awaits_nothing τ hh.quiet]
        exact .value (v := .bool _) hR (HostUnder.lasts es _ 0 hh)
    · exact .stop
  · simp only [unknownHost]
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
