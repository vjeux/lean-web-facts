import Facts.Pages.Click
import Facts.Pages.ClickSteps
import Facts.Pages.Waiting

/-!
# The host of the page with a button, with unknowns

What a page shows can be unknown, too: the text of a count that is some number. So a run with unknowns has a host of its own, which keeps what was printed as a value that
may be an unknown. `host_goes` says that the real host does the same, with the values in their place, whatever it had logged before (spec 025 FR2). So the page is a
`Watch`, and certificates can be checked for it.
-/

namespace Facts.Click

open Ecma Ecma.Machine Host.Test

/-- Nothing is left to do but to wait for the visitor. -/
structure Quiet {M : Model} (s : State M) : Prop where
  jobs : s.jobs = []
  tasks : s.tasks = []
  timers : s.timers = []
  lists : s.waiting.lists = []

/-- What the host keeps: the log. lean-web's host also keeps what led to each entry, which nobody can see (spec 010 FR3). -/
structure Kept (S : Sorts) where
  log : List (Said S) := []

section
variable {M : Model}

/-! ## What an error says -/

/-- Whether it is known what kind of value each [[Prototype]] is on the way to a property (`dataProperty`), and of each object on the way if it has the property. -/
def _root_.Facts.Knowledge.knowsWay (K : Knowledge M.toSorts) (σ : M.Store) (key : M.Str) : (fuel : Nat) → Ref → Bool
  | 0, _ => true
  | n + 1, o => K.saysOf o key && match M.prop σ o (.str key), M.field σ o n%"Prototype" with
    | some _, _ => true
    | none, .obj p => K.knowsWay σ key n p
    | none, v => K.hasKind v

/-- A property that is a String, as text, when that is known. -/
def _root_.Facts.Knowledge.textAt (K : Knowledge M.toSorts) (σ : M.Store) (o : Ref) (key : Utf16) : Option String :=
  match K.knowsWay σ (M.strLit key) 1000 o, dataProperty σ (M.strLit key) 1000 o with
  | true, some v => match K.of v with
    | none => some (match v with | .str s => textOf s | _ => "")
    | some _ => none
  | true, none => some ""
  | false, _ => none

/-- What an error says: the name of its constructor, and its message. -/
def _root_.Facts.Knowledge.describe (K : Knowledge M.toSorts) (σ : M.Store) (v : Value M) : Option (String × String) :=
  match v with
  | .obj o => match K.textAt σ o u%"message", K.knowsWay σ (M.strLit u%"constructor") 1000 o, dataProperty σ (M.strLit u%"constructor") 1000 o with
    | some m, true, some (.obj c) => (K.textAt σ c u%"name").map (·, m)
    | some m, true, some v => match K.hasKind v with
      | true => some ("", m)
      | false => none
    | some m, true, none => some ("", m)
    | _, _, _ => none
  | v => match K.of v with
    | none => some (Host.Test.describe σ v)
    | some _ => none

/-! ## The host -/

variable (M) in
/-- The host of a run with unknowns. It is asked for a click, for what is left to do, which is nothing, and to print. Everything else it refuses. -/
@[reducible] def unknownHost (K : Knowledge M.toSorts) : HostOps M where
  State := Kept M.toSorts
  Choice := Bool
  op a args _ σ s := match args with
    | [] => match Nat.beq a n%"Click.AwaitClick", Nat.beq a n%"HostHasJob" || Nat.beq a n%"HostAwaitsTask" with
      | true, _ => .choose fun b => match b with
        | true => some (.enum n%"unused", σ, s)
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

variable {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

theorem dataProperty_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (key : M.Str) : ∀ (fuel : Nat) (o : Ref), K.knowsWay σ key fuel o = true →
    dataProperty τ key fuel (F.addr o) = (dataProperty σ key fuel o).map F.val
  | 0, _, _ => rfl
  | n + 1, o, hk => by
    unfold Knowledge.knowsWay at hk
    obtain ⟨says, hk⟩ := Bool.and_eq_true_iff.1 hk
    have hp : M.prop τ (F.addr o) (.str key) = (M.prop σ o (.str key)).map F.property := h.prop o (.str key) hR (hF.saysOf says)
    simp only [notSecret, dataProperty, hp, h.said o _ hR]
    revert hk
    generalize M.field σ o n%"Prototype" = v
    cases M.prop σ o (.str key) with
    | some p => intro _; cases p <;> rfl
    | none =>
      intro hk
      simp only [Option.map_none]
      cases v with
      | obj p => exact dataProperty_eq h hF hR key n p hk
      | sym r => rcases hF.cases hk with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
      | real x => by_real (hF.hides (not_hidden hk))
      | _ => rfl

/-- A property that is a String, as text. -/
def textAt (σ : M.Store) (o : Ref) (key : Utf16) : String :=
  (match dataProperty σ (M.strLit key) 1000 o with
    | some (.str s) => some (textOf s)
    | _ => none).getD ""

/-- The name of the constructor. -/
def className (σ : M.Store) (o : Ref) : String :=
  match dataProperty σ (M.strLit u%"constructor") 1000 o with
  | some (.obj c) => textAt σ c u%"name"
  | _ => ""

theorem describe_obj (σ : M.Store) (o : Ref) : Host.Test.describe σ (.obj o) = (className σ o, textAt σ o u%"message") := rfl

theorem textAt_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {o : Ref} {key : Utf16} {t : String} (ht : K.textAt σ o key = some t) :
    textAt τ (F.addr o) key = t := by
  unfold Knowledge.textAt at ht
  unfold textAt
  split at ht
  · next v hk hv =>
    rw [dataProperty_eq h hF hR _ _ _ hk]
    rw [hv]
    split at ht
    · next hn =>
      cases ht
      cases v <;> first
        | rfl
        | (rw [Option.map_some, hF.sym hn]; rfl)
        | (rw [Option.map_some, hF.real_none hn]; rfl)
    · cases ht
  · next hk hv => rw [dataProperty_eq h hF hR _ _ _ hk, hv]; cases ht; rfl
  · cases ht

theorem className_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {o : Ref} (hk : K.knowsWay σ (M.strLit u%"constructor") 1000 o = true)
    (hv : ∀ v, dataProperty σ (M.strLit u%"constructor") 1000 o = some v → K.hasKind v = true) : className τ (F.addr o) =
    match dataProperty σ (M.strLit u%"constructor") 1000 o with
    | some (.obj c) => textAt τ (F.addr c) u%"name"
    | _ => "" := by
  unfold className
  rw [dataProperty_eq h hF hR _ _ _ hk]
  revert hv
  cases dataProperty σ (M.strLit u%"constructor") 1000 o with
  | none => exact fun _ => rfl
  | some v =>
    intro hv
    have hv := hv v rfl
    cases v <;> first
      | rfl
      | (rcases hF.cases hv with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [Option.map_some, e]; done)
      | (rcases hF.real_cases (not_hidden hv) with e | ⟨_, e⟩ <;> rw [Option.map_some, e])

theorem describe_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {v : Value M} {d : String × String} (hd : K.describe σ v = some d) :
    Host.Test.describe τ (F.val v) = d := by
  have other (hv : ∀ o, v ≠ .obj o) (hd : (match K.of v with | none => some (Host.Test.describe σ v) | some _ => none) = some d) : Host.Test.describe τ (F.val v) = d := by
    split at hd
    · next hn =>
      cases hd
      cases v <;> first
        | exact absurd rfl (hv _)
        | rfl
        | (rw [hF.sym hn]; rfl)
        | (rw [hF.real_none hn]; rfl)
        | (rename_i b; cases b <;> rfl)
    · cases hd
  cases v with
  | obj o =>
    simp only [Filling.val, describe_obj]
    unfold Knowledge.describe at hd
    simp only at hd
    split at hd
    · next m c hm hk hc =>
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hd
      have known : ∀ v, dataProperty σ (M.strLit u%"constructor") 1000 o = some v → K.hasKind v = true := fun v hv => by rw [hc] at hv; cases hv; rfl
      rw [textAt_sound h hF hR hm, className_eq h hF hR hk known, hc]
      exact congrArg (·, m) (textAt_sound h hF hR hn)
    · next m v other hm hk hc =>
      split at hd
      · next hv =>
        cases hd
        have known : ∀ w, dataProperty σ (M.strLit u%"constructor") 1000 o = some w → K.hasKind w = true := fun w hw => by rw [hc] at hw; cases hw; exact hv
        rw [textAt_sound h hF hR hm, className_eq h hF hR hk known, hc]
        cases v <;> first
          | rfl
          | exact absurd rfl (other _)
      · cases hd
    · next m hm hk hc =>
      cases hd
      have none : ∀ v, dataProperty σ (M.strLit u%"constructor") 1000 o = some v → K.hasKind v = true := fun v hv => by rw [hc] at hv; cases hv
      rw [textAt_sound h hF hR hm, className_eq h hF hR hk none, hc]
    · cases hd
  | _ => exact other (fun _ e => by cases e) hd

/-! ## The real host does the same -/

theorem op_await (k : Nat) (σ : M.Store) (s : State M) :
    (hostOps M).op n%"Click.AwaitClick" [] k σ s = .choose (Host.choose isClick fun _ => (.enum n%"unused", σ, s)) := rfl
theorem op_hasJob (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostHasJob" [] k σ s = .value (.bool !s.jobs.isEmpty) σ s := rfl
theorem op_awaitsTask (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostAwaitsTask" [] k σ s =
    .value (.bool (s.tasks.any (fun t => Nat.beq t.1 s.running) || (firstDue s.running s.timers).isSome || awaitsNotification σ s)) σ s := rfl
theorem op_print (t : M.Str) (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostPrint" [.str t] k σ s =
    .value Host.unused σ { s with ledger := s.ledger.log k (line t) } := rfl
theorem op_report (v : Value M) (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostReportError" [v] k σ s =
    .value Host.unused σ { s with ledger := s.ledger.report k .exception (Host.Test.describe σ v).1 (Host.Test.describe σ v).2 } := rfl

theorem awaits_nothing (σ : M.Store) {s : State M} (h : Quiet s) :
    (s.tasks.any (fun t => Nat.beq t.1 s.running) || (firstDue s.running s.timers).isSome || awaitsNotification σ s) = false := by
  unfold awaitsNotification
  rw [h.tasks, h.timers, h.lists]; rfl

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

/-- The one choice of the host with unknowns that stands for a choice of the page: whether it is a click. -/
def standsFor (ch : Host.Choice) (x : Bool) : Prop := x = isClick ch

/-- What is known to be a String hides nothing. -/
theorem string_shown {v : Value M} {most : Nat} (h : K.shapeOf v = some (.string most)) : F.hides v = false := by
  cases v with
  | real x =>
    have h : (K.ofReal x).known = some (.string most) := h
    revert h
    cases K.ofReal x <;> exact fun h => by cases h
  | _ => rfl

/-- spec 025 FR2: the real host does what the other one does, with values in the place of the unknowns, whatever it had logged before. Where the other one refuses
something, nothing is said of it. -/
theorem host_goes (nb : F.both = false) (hs : Fills M F R) (hF : F.Knows K) (es : List Entry) :
    HostGoes (unknownHost M K) (hostOps M) (fun _ _ => standsFor) F R (HostUnder es F.unknown) := by
  intro a args σ τ s t k k' hR hh
  rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · simp only [unknownHost]
    split
    · next ha =>
      obtain rfl := Nat.beq_eq.mp ha
      show AnswersAlike _ _ _ _ _ ((hostOps M).op n%"Click.AwaitClick" [] (k' + 1) τ t)
      rw [op_await]
      refine .choose fun ch x hx => ?_
      cases hx
      cases hc : isClick ch with
      | true => exact .inr ⟨.enum n%"unused", σ, τ, s, t, rfl, Host.choose_valid.2 ⟨hc, rfl⟩, hR, HostUnder.lasts es _ 0 hh⟩
      | false => exact .inl ⟨rfl, Host.choose_invalid.2 hc⟩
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

/-! ## The page as a `Watch` -/

def quiet {M : Model} (s : State M) : Bool := s.jobs.isEmpty && s.tasks.isEmpty && s.timers.isEmpty && s.waiting.lists.isEmpty

theorem quiet_spec {M : Model} {s : State M} (h : quiet s = true) : Quiet s := by
  simp only [quiet, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

section
variable {M : Model} {es : List Entry} {u u' : Ref → Option (LanguageValue M.toSorts)} {k k' : Nat} {s b : Kept M.toSorts} {t : State M}

/-- What was logged before is no unknown. -/
theorem HostUnder.same (h : HostUnder es u k k' s t) (hu : u = u' ∨ s.log = []) : HostUnder es u' k k' s t := by
  rcases hu with rfl | hs
  · exact h
  · exact { h with logged := by have hl := h.logged; rw [hs] at hl ⊢; exact hl }

theorem HostUnder.shown (h : HostUnder es u k k' s t) (hs : s.log = []) : Facts.shown (Host.Observation.ofLedger t.ledger "" .completed) = view es "" := by
  have hl := h.logged
  rw [hs, List.map_nil, List.append_nil] at hl
  exact hl.shown ""

/-- Where the other run has logged nothing, this is all. -/
theorem HostUnder.silent (h : HostUnder es u k k' s t) (hs : s.log = []) : Logged t.ledger k' es := by
  have hl := h.logged
  rwa [hs, List.map_nil, List.append_nil] at hl

/-- The next state begins with an empty log. -/
theorem HostUnder.next (h : HostUnder es u k k' s t) (hb : b.log = []) : HostUnder (es ++ s.log.map (Said.entry u)) u' 0 k' b t :=
  ⟨by rw [hb, List.map_nil, List.append_nil]; exact h.logged, h.quiet⟩

theorem HostUnder.first (h : Logged t.ledger k es) (hb : b.log = []) (hq : Quiet t) : HostUnder es u 0 k b t :=
  ⟨by rw [hb, List.map_nil, List.append_nil]; exact h, hq⟩

/-- A click is all that can happen. -/
theorem only_clicks {K : Knowledge M.toSorts} {a : AlgId} {args : List (Value M)} {σ : M.Store} {f : Bool → Option (Value M × M.Store × Kept M.toSorts)}
    (h : (unknownHost M K).op a args k σ s = .choose f) : ∀ x, x ∉ [true] → f x = none
  | true, hx => absurd List.mem_cons_self hx
  | false, _ => by rcases args with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp only at h <;> (repeat' split at h) <;> cases h <;> rfl

end

/-- spec 010 FR3: the page with a button only adds to its log. -/
theorem logs_only (p : EcmaEngine.Profile) (P : Machine.Program) : LogsOnly (Click.page p P) fun s : Host.Test.State (Page.M p) => s.ledger where
  shows hl := congrArg Shown.log (hl.shown "")
  each alg args k σ s s' hl := by
    change Host.Leads s' (match Nat.beq alg n%"Click.AwaitClick" with
      | true => .choose (Host.choose isClick fun _ => (.enum n%"unused", σ, s))
      | false => (Host.Test.environment (Page.M p)).op alg args k σ s) at hl
    split at hl
    · obtain ⟨ch, v, σ', hl⟩ := hl
      obtain ⟨_, hl⟩ := Host.choose_valid.mp hl
      cases hl; exact .none rfl rfl
    · exact Host.Test.logs_one alg args k σ s s' hl

/-- The page with a button, in the engine of a browser. `P` is its program, which is made once. What one sees is the log alone. -/
def watch (p : EcmaEngine.Profile) (hp : p ∈ Page.browsers) (P : Machine.Program) (hP : P = (program p).plain) : Watch p where
  page := page p P
  Kept := Kept EcmaEngine.sorts
  Event := Bool
  op K _ := (unknownHost (Page.M p) K).op
  inside _ _ _ _ := true
  said s := s.log
  Beside es _ F := HostUnder (M := Page.M p) es F.unknown
  isEvent _ ch x := x = isClick ch
  events _ _ _ _ := [true]
  Sight := Unit
  sight _ _ _ := some ()
  text _ _ := ""
  fits _ b _ := b.log.isEmpty
  begins _ _ b t k := match b.log.isEmpty && quiet t with
    | true => logged? t.ledger k
    | false => none
  right := hP ▸ Summary.all_right (has_steps p) (has_room p hp) (has_bits p hp)
  lasts es _ F := HostUnder.lasts (M := Page.M p) es F.unknown
  agrees _ hu _ h := HostUnder.same (M := Page.M p) h hu
  goes hF nb es _ := host_goes nb (Exact.fills p _ _) hF es
  total ch := ⟨isClick ch, fun _ => rfl⟩
  no_other h := only_clicks (M := Page.M p) h
  shown _ := fun _ hh hs _ => HostUnder.shown (M := Page.M p) hh hs
  fits_sound hf := fun _ h => by
    exact HostUnder.next (M := Page.M p) h (List.isEmpty_iff.1 hf)
  begins_sound h := by
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
      exact HostUnder.first (M := Page.M p) (logged?_spec h) hc.1 (quiet_spec hc.2)
    · cases h
  ledger t := t.ledger
  only := logs_only p P
  logged h hs := HostUnder.silent (M := Page.M p) h hs

end Facts.Click
