import Ecma.Machine.Goes

/-!
# Every algorithm of the standard, as a function

lean-web runs the 2,576 algorithms of ECMA-262 one instruction after the other, on a stack of activations. `run` gives what one activation ends with: a call in it is a call, and there are no steps to
count. `sound` says that lean-web's machine does just that, for every algorithm of every program, in every store, for every host. So whoever proves something of `run` has proved it of the machine.

`run` is a `partial_fixpoint`: where an activation has no end, comes to a limit that no program sees, or can't go on, it is *none*, and nothing is claimed.
-/

namespace Base
open Ecma Ecma.Machine
variable {M : Model}

/-- How an activation ends: it returns, or it is suspended (`yield`, `await`) with what is still to do. -/
inductive Out (M : Model) where
  | returns (v : Value M)
  | yields (v : Value M) (c : Ref) (saved : List (Frame M.toSorts))

/-- What one instruction does. -/
inductive Next (M : Model) where
  | go (pc : Nat) (L : Locals M) (σ : M.Store) (cx : List Ref)
  | out (o : Out M) (σ : M.Store) (cx : List Ref)
  | call (d : Nat) (q : Proc) (vs : List (Value M)) (σ : M.Store)
  | resume (d : Nat) (c : Ref) (fs : List (Frame M.toSorts)) (σ : M.Store)
  | host (d : Nat) (b : AlgId) (args : List (Value M)) (σ : M.Store)
  | unknown

def one (P : Program) (ag : Ref) (below : List (Frame M.toSorts)) (a : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (σ : M.Store) (cx : List Ref) : Instr → Next M
  | .eval d e => match eval ⟨P, below, cx, ag⟩ L e σ with | .ok v σ => .go (pc + 1) (setLocal L d v) σ cx | .fail .. => .unknown
  | .setField r f e => match evalAll ⟨P, below, cx, ag⟩ L [r, e] σ with
    | .ok [.record r, v] σ => .go (pc + 1) L (M.setField σ r f v) cx
    | .ok [.obj r, v] σ => match isThere (M.field σ r f) with | true => .go (pc + 1) L (M.setField σ r f v) cx | false => .unknown
    | _ => .unknown
  | .setElem l i e => match evalAll ⟨P, below, cx, ag⟩ L [l, i, e] σ with
    | .ok [l, .math (.int (.ofNat n)), v] σ => match elements? l with
      | some r => match Nat.blt n (M.length σ r) with | true => .go (pc + 1) L (M.setElem σ r n v) cx | false => .unknown
      | none => .unknown
    | _ => .unknown
  | .act act args => match evalArgs ⟨P, below, cx, ag⟩ L args σ with
    | .ok vs σ => match Act.run act ⟨P, below, cx, ag⟩ vs σ cx with | .ok σ cx => .go (pc + 1) L σ cx | .fail .. => .unknown
    | .fail .. => .unknown
  | .call d f args => match evalArgs ⟨P, below, cx, ag⟩ L args σ with
    | .ok vs σ => match tooMuch σ cx f vs with
      | some which => match callError ⟨P, below, cx, ag⟩ which a σ with | .ok e σ => .go (pc + 1) (setLocal L d (thrownAt which e)) σ cx | .fail .. => .unknown
      | none => match resolve ⟨P, below, cx, ag⟩ σ f vs with
        | .ok t => match P.def? t.alg with
          | some (.proc q) => match bindArgs t.lenient q.params t.args σ with
            | .ok vs σ => match q.known P cx ag vs σ with | (some v, σ) => .go (pc + 1) (setLocal L d v) σ cx | (none, σ) => .call d q vs σ
            | .fail .. => .unknown
          | some .host => .host d t.alg t.args σ
          | none => .unknown
        | .error _ => .unknown
    | .fail .. => .unknown
  | .ret e => match eval ⟨P, below, cx, ag⟩ L e σ with | .ok v σ => .out (.returns v) σ cx | .fail .. => .unknown
  | .returnIfAbrupt d e => match eval ⟨P, below, cx, ag⟩ L e σ with
    | .ok (.completion t v w) σ => match Nat.beq t n%"normal" with | true => .go (pc + 1) (setLocal L d v) σ cx | false => .out (.returns (.completion t v w)) σ cx
    | _ => .unknown
  | .mustBeNormal d e => match eval ⟨P, below, cx, ag⟩ L e σ with
    | .ok (.completion t v _) σ => match Nat.beq t n%"normal" with | true => .go (pc + 1) (setLocal L d v) σ cx | false => .unknown
    | _ => .unknown
  | .jump skip => .go (pc + 1 + skip) L σ cx
  | .loop back => .go (pc - back) L σ cx
  | .branch t skip => match test ⟨P, below, cx, ag⟩ L t σ with | .ok true σ => .go (pc + 1) L σ cx | .ok false σ => .go (pc + 1 + skip) L σ cx | .fail .. => .unknown
  | .next x r skip => match (local? L r).visit with
    | some (some (v, rest)) => .go (pc + 1) (setLocal (setLocal L r rest) x v) σ cx
    | some none => .go (pc + 1 + skip) L σ cx
    | none => .unknown
  | .nextSuch x r c skip => match seekNext ⟨P, below, cx, ag⟩ c x r mostInAStep L σ with
    | .ok (.found, L) σ => .go (pc + 1) L σ cx | .ok (.nothing, L) σ => .go (pc + 1 + skip) L σ cx | .ok (.more, L) σ => .go pc L σ cx | .fail .. => .unknown
  | .first x r xs c skip => match lookForFirst ⟨P, below, cx, ag⟩ L x r xs c σ with | .ok (true, L) σ => .go (pc + 1) L σ cx | .ok (false, L) σ => .go (pc + 1 + skip) L σ cx | .fail .. => .unknown
  | .search what d x xs c => match lookFor ⟨P, below, cx, ag⟩ L what x xs c σ with
    | .ok found σ => match what.answer found with | some v => .go (pc + 1) (setLocal (setFound L x found) d v) σ cx | none => .unknown
    | .fail .. => .unknown
  | .assert t => match test ⟨P, below, cx, ag⟩ L t σ with | .ok true σ => .go (pc + 1) L σ cx | _ => .unknown
  | .resume d c v => match evalAll ⟨P, below, cx, ag⟩ L [c, v] σ with
    | .ok [.record c, v] σ => match M.suspended σ c with
      | .resumed _ d' :: above => match deliver above d' v with | some fs => .resume d c fs (M.setSuspended σ c []) | none => .unknown
      | .alg a' pc' L' d' :: above => .resume d c (.alg a' pc' L' d' :: above) (M.setSuspended σ c [])
      | [] => .unknown
    | _ => .unknown
  | .suspend d r v c => match evalAll ⟨P, below, cx, ag⟩ L [r, v, c] σ with
    | .ok [.record caller, v, .record c] σ => match isRunningContext cx caller with
      | true => .out (.yields v c [.resumed c d, .alg a (pc + 1) L dst]) σ cx
      | false => .unknown
    | _ => .unknown
  | .unsupported _ => .unknown

/-- Whether all of these are activations, with no mark of a resumed context among them. -/
def plain (fs : List (Frame M.toSorts)) : Bool := fs.all fun | .alg .. => true | .resumed .. => false

/-- All that a run changes: the store, the execution contexts, and the host with its queues and its clock. `choices` is what comes from outside: a random number, an answer of the network. -/
structure World (M : Model) (H : HostOps M) where
  store : M.Store
  context : List Ref
  host : H.State
  choices : List H.Choice
  steps : Nat

variable {H : HostOps M}

def World.to (w : World M H) (σ : M.Store) (cx : List Ref) : World M H := ⟨σ, cx, w.host, w.choices, w.steps + 1⟩

inductive Asked (M : Model) (H : HostOps M) where
  | answers (v : Value M) (w : World M H)
  | starts (q : Proc) (vs : List (Value M)) (w : World M H)

/-- What the host does when it is asked. -/
def ask (P : Program) (b : AlgId) (args : List (Value M)) (σ : M.Store) (w : World M H) : Option (Asked M H) :=
  match H.op b args (w.steps + 1) σ w.host with
  | .value v σ h => some (.answers v ⟨σ, w.context, h, w.choices, w.steps + 1⟩)
  | .call a args σ h => match P.def? a with
    | some (.proc q) => match bindArgs false q.params args σ with
      | .ok vs σ => some (.starts q vs ⟨σ, w.context, h, w.choices, w.steps + 1⟩)
      | .fail .. => none
    | _ => none
  | .choose answer => match w.choices with
    | x :: cs => match answer x with
      | some (v, σ, h) => some (.answers v ⟨σ, w.context, h, cs, w.steps + 1⟩)
      | none => none
    | [] => none
  | .stop _ => none

mutual
/-- An activation, to its end, as a function: a call is a call, and there are no steps to count. `none`: it has no end, or it is at a limit, or it can't go on. -/
def run (P : Program) (H : HostOps M) (ag : Ref) (below : List (Frame M.toSorts)) (a : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (w : World M H) : Option (Out M × World M H) :=
  match fetch P a pc with
  | none => none
  | some l => match one P ag below a pc L dst w.store w.context l.instr with
    | .go pc L σ cx => run P H ag below a pc L dst (w.to σ cx)
    | .out o σ cx => some (o, w.to σ cx)
    | .call d q vs σ => do
      let r ← run P H ag (.alg a (pc + 1) L dst :: below) q.id 0 (initialLocals vs q.size) d (w.to σ w.context)
      match r.1 with
      | .returns v => run P H ag below a (pc + 1) (setLocal L d v) dst r.2
      | .yields v c saved => some (.yields v c (saved ++ [.alg a (pc + 1) L dst]), r.2)
    | .resume d c fs σ => do
      let r ← resumed P H ag (.resumed c d :: .alg a (pc + 1) L dst :: below) fs (w.to σ w.context)
      match r.1 with
      | .returns v => run P H ag below a (pc + 1) (setLocal L d v) dst r.2
      | .yields v c' saved => if c' = c then run P H ag below a (pc + 1) (setLocal L d v) dst { r.2 with store := M.setSuspended r.2.store c saved } else none
    | .host d b args σ => match ask P b args σ w with
      | some (.answers v w) => run P H ag below a (pc + 1) (setLocal L d v) dst w
      | some (.starts q vs w) => do
        let r ← run P H ag (.alg a (pc + 1) L dst :: below) q.id 0 (initialLocals vs q.size) d w
        match r.1 with
        | .returns v => run P H ag below a (pc + 1) (setLocal L d v) dst r.2
        | .yields v c saved => some (.yields v c (saved ++ [.alg a (pc + 1) L dst]), r.2)
      | none => none
    | .unknown => none
partial_fixpoint
/-- Activations that were suspended go on, the innermost first. -/
def resumed (P : Program) (H : HostOps M) (ag : Ref) (below fs : List (Frame M.toSorts)) (w : World M H) : Option (Out M × World M H) :=
  match fs with
  | .alg a pc L dst :: fs => do
    let r ← run P H ag (fs ++ below) a pc L dst w
    match r.1 with
    | .returns v => match fs with
      | [] => some (.returns v, r.2)
      | .alg a pc L d :: fs => resumed P H ag below (.alg a pc (setLocal L dst v) d :: fs) r.2
      | .resumed .. :: _ => none
    | .yields v c saved => if plain fs then some (.yields v c (saved ++ fs), r.2) else none
  | _ => none
partial_fixpoint
end

/-! ## lean-web's machine does it -/

variable {P : Program} {ag : Ref}

/-- The machine with these activations, in this world. -/
def World.config (w : World M H) (ag : Ref) (fs : List (Frame M.toSorts)) : Config M H := ⟨fs, w.context, ag, w.store, w.host, w.steps⟩

/-- In `k` steps the machine comes from one place to another. -/
def Comes (P : Program) (ag : Ref) (k : Nat) (fs : List (Frame M.toSorts)) (w : World M H) (fs' : List (Frame M.toSorts)) (w' : World M H) : Prop :=
  ∀ n, Machine.run (k + n) P H (w.config ag fs) w.choices = Machine.run n P H (w'.config ag fs') w'.choices

theorem Comes.trans {j k : Nat} {fs fs' fs'' : List (Frame M.toSorts)} {w w' w'' : World M H} (h₁ : Comes P ag j fs w fs' w') (h₂ : Comes P ag k fs' w' fs'' w'') : Comes P ag (j + k) fs w fs'' w'' := fun n => by
  rw [Nat.add_assoc, h₁, h₂]

theorem Comes.one {fs fs' : List (Frame M.toSorts)} {w : World M H} {σ' : M.Store} {cx' : List Ref} (hs : ∀ h m, step P H ⟨fs, w.context, ag, w.store, h, m⟩ = .next ⟨fs', cx', ag, σ', h, m + 1⟩) : Comes P ag 1 fs w fs' (w.to σ' cx') := fun n => by
  rw [Nat.add_comm 1 n]; simp only [Machine.run, World.config, hs, World.to]

/-- What is true of the machine when an activation ends with `o`. -/
def Ended (P : Program) (ag : Ref) (fs : List (Frame M.toSorts)) (w : World M H) (below : List (Frame M.toSorts)) (dst : Nat) (w' : World M H) : Out M → Prop
  | .returns v => ∀ fs', deliver below dst v = some fs' → ∃ k, Comes P ag k fs w fs' w'
  | .yields v c saved => ∀ above d rest fs', split below [] = some (above, c, d, rest) → deliver rest d v = some fs' →
      ∃ k, Comes P ag k fs w fs' { w' with store := M.setSuspended w'.store c (saved ++ above) }

section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
variable {below : List (Frame M.toSorts)} {a : AlgId} {pc pc' : Nat} {L L' : Locals M} {dst d : Nat} {σ σ' : M.Store} {cx cx' : List Ref} {p : Notation.StepPath} {i : Instr}

set_option maxHeartbeats 2000000
local macro "through" h:ident : tactic => `(tactic| (
  simp only [exec, putIn, putInField, putInList, actOn, acted, callWith, enter, asked, started, refused, returned, unwrapped, normalOnly, resumeWith, runContext, branchOn, nextOf, nextFound, firstFound, searched, assertThat, goOn, goOnWith, *]; try rfl))

theorem one_go (hf : fetch P a pc = some ⟨p, i⟩) (ho : one P ag below a pc L dst σ cx i = .go pc' L' σ' cx') (h : H.State) (m : Nat) :
    step P H ⟨.alg a pc L dst :: below, cx, ag, σ, h, m⟩ = .next ⟨.alg a pc' L' dst :: below, cx', ag, σ', h, m + 1⟩ := by
  rw [step_at hf]
  cases i <;> simp only [one] at ho <;> (repeat' split at ho) <;> first | cases ho | skip
  all_goals (try (through ho))

theorem one_call {q : Proc} {vs : List (Value M)} (hf : fetch P a pc = some ⟨p, i⟩) (ho : one P ag below a pc L dst σ cx i = .call d q vs σ') (h : H.State) (m : Nat) :
    step P H ⟨.alg a pc L dst :: below, cx, ag, σ, h, m⟩ = .next ⟨.alg q.id 0 (initialLocals vs q.size) d :: .alg a (pc + 1) L dst :: below, cx, ag, σ', h, m + 1⟩ := by
  rw [step_at hf]
  cases i <;> simp only [one] at ho <;> (repeat' split at ho) <;> first | cases ho | skip
  all_goals (try (through ho))

theorem one_resume {c : Ref} {fs : List (Frame M.toSorts)} (hf : fetch P a pc = some ⟨p, i⟩) (ho : one P ag below a pc L dst σ cx i = .resume d c fs σ') (h : H.State) (m : Nat) :
    step P H ⟨.alg a pc L dst :: below, cx, ag, σ, h, m⟩ = .next ⟨fs ++ .resumed c d :: .alg a (pc + 1) L dst :: below, cx, ag, σ', h, m + 1⟩ := by
  rw [step_at hf]
  cases i <;> simp only [one] at ho <;> (repeat' split at ho) <;> first | cases ho | skip
  all_goals (try (through ho))

theorem one_returns {v : Value M} {fs : List (Frame M.toSorts)} (hf : fetch P a pc = some ⟨p, i⟩) (ho : one P ag below a pc L dst σ cx i = .out (.returns v) σ' cx') (hd : deliver below dst v = some fs) (h : H.State) (m : Nat) :
    step P H ⟨.alg a pc L dst :: below, cx, ag, σ, h, m⟩ = .next ⟨fs, cx', ag, σ', h, m + 1⟩ := by
  rw [step_at hf]
  cases i <;> simp only [one] at ho <;> (repeat' split at ho) <;> first | cases ho | skip
  all_goals (try (simp only [exec, returned, unwrapped, returnValue, *]; try rfl))

theorem one_yields {v : Value M} {c : Ref} {saved above rest fs : List (Frame M.toSorts)} (hf : fetch P a pc = some ⟨p, i⟩) (ho : one P ag below a pc L dst σ cx i = .out (.yields v c saved) σ' cx')
    (hs : split below [] = some (above, c, d, rest)) (hd : deliver rest d v = some fs) (h : H.State) (m : Nat) :
    step P H ⟨.alg a pc L dst :: below, cx, ag, σ, h, m⟩ = .next ⟨fs, cx', ag, M.setSuspended σ' c (saved ++ above), h, m + 1⟩ := by
  rw [step_at hf]
  cases i <;> simp only [one] at ho <;> (repeat' split at ho) <;> first | cases ho | skip
  all_goals (try (simp only [exec, suspendWith, returnValue, hs, hd, Nat.beq_refl, *]; try rfl))

/-- The host's answer is one step of the machine. -/
theorem one_host {b : AlgId} {args : List (Value M)} {w : World M H} {r : Asked M H} (hf : fetch P a pc = some ⟨p, i⟩) (ho : one P ag below a pc L dst w.store w.context i = .host d b args σ') (hr : ask P b args σ' w = some r) :
    match r with
    | .answers v w' => Comes P ag 1 (.alg a pc L dst :: below) w (.alg a (pc + 1) (setLocal L d v) dst :: below) w'
    | .starts q vs w' => Comes P ag 1 (.alg a pc L dst :: below) w (.alg q.id 0 (initialLocals vs q.size) d :: .alg a (pc + 1) L dst :: below) w' := by
  have st (h : H.State) (m : Nat) : step P H ⟨.alg a pc L dst :: below, w.context, ag, w.store, h, m⟩ = seenByProgram P (m + 1) (answered a pc L dst below w.context ag (m + 1) p P d w.store h (H.op b args (m + 1) σ' h)) := by
    rw [step_at hf]
    cases i <;> simp only [one] at ho <;> (repeat' split at ho) <;> first | cases ho | skip
    all_goals (simp only [exec, callWith, enter, *])
  unfold ask at hr
  (repeat' split at hr) <;> first | cases hr | skip
  all_goals (intro n; rw [Nat.add_comm 1 n]; simp only [Machine.run, World.config, st, answered, started, goOnWith, before, seenByProgram, *])
end

theorem split_past (f : Frame M.toSorts) : ∀ (fs above : List (Frame M.toSorts)), split fs (above ++ [f]) = (split fs above).map fun (ab, c, d, rest) => (f :: ab, c, d, rest)
  | [], _ => rfl
  | .resumed c d :: fs, above => by simp [split]
  | .alg a pc L d :: fs, above => by
    show split fs ((.alg a pc L d :: above) ++ [f]) = _
    rw [split_past f fs]; rfl

theorem split_plain {c : Ref} {d : Nat} {below : List (Frame M.toSorts)} : ∀ (fs above : List (Frame M.toSorts)), plain fs = true → split (fs ++ .resumed c d :: below) above = some (above.reverse ++ fs, c, d, below)
  | [], above, _ => by simp [split]
  | .alg a pc L e :: fs, above, h => by
    show split (fs ++ _) (_ :: above) = _
    rw [split_plain fs _ (by simpa [plain] using h)]; simp
  | .resumed .. :: _, _, h => by simp [plain] at h

theorem Ended.before {k : Nat} {fs fs₁ below : List (Frame M.toSorts)} {w w₁ w' : World M H} {dst : Nat} {o : Out M} (h : Comes P ag k fs w fs₁ w₁) (e : Ended P ag fs₁ w₁ below dst w' o) : Ended P ag fs w below dst w' o := by
  cases o with
  | returns v => exact fun fs' hd => let ⟨j, hj⟩ := e fs' hd; ⟨k + j, h.trans hj⟩
  | yields v c saved => exact fun above d rest fs' hs hd => let ⟨j, hj⟩ := e above d rest fs' hs hd; ⟨k + j, h.trans hj⟩

/-- **lean-web's machine does what `run` says:** for every algorithm of every program, in every store, whatever is below it, for every host and whatever comes from outside. -/
theorem sound (P : Program) (H : HostOps M) (ag : Ref) :
    (∀ below a pc L dst (w : World M H) r, run P H ag below a pc L dst w = some r → Ended P ag (.alg a pc L dst :: below) w below dst r.2 r.1) ∧
    (∀ below fs (w : World M H) r, resumed P H ag below fs w = some r → ∀ c d rest e, below = .resumed c d :: rest → Ended P ag (fs ++ below) w below e r.2 r.1) := by
  have calls (run : List (Frame M.toSorts) → AlgId → Nat → Locals M → Nat → World M H → Option (Out M × World M H))
      (ihr : ∀ below a pc L dst w r, run below a pc L dst w = some r → Ended P ag (.alg a pc L dst :: below) w below dst r.2 r.1) {below : List (Frame M.toSorts)} {a : AlgId} {pc dst d : Nat} {L : Locals M} {w w₁ : World M H} {q : Proc} {vs : List (Value M)} {r : Out M × World M H}
      (first : Comes P ag 1 (.alg a pc L dst :: below) w (.alg q.id 0 (initialLocals vs q.size) d :: .alg a (pc + 1) L dst :: below) w₁)
      (h : (do let r ← run (.alg a (pc + 1) L dst :: below) q.id 0 (initialLocals vs q.size) d w₁
               match r.1 with
               | .returns v => run below a (pc + 1) (setLocal L d v) dst r.2
               | .yields v c saved => some (.yields v c (saved ++ [.alg a (pc + 1) L dst]), r.2)) = some r) : Ended P ag (.alg a pc L dst :: below) w below dst r.2 r.1 := by
    cases hr : run (.alg a (pc + 1) L dst :: below) q.id 0 (initialLocals vs q.size) d w₁ with
    | none => simp [hr] at h
    | some r₁ =>
      obtain ⟨o, w₂⟩ := r₁
      have inner := ihr _ _ _ _ _ _ _ hr
      simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
      cases o with
      | returns v =>
        obtain ⟨k, hk⟩ := inner _ rfl
        exact (ihr _ _ _ _ _ _ _ h).before (first.trans hk)
      | yields v c saved =>
        cases h
        intro above d' rest fs' hs hd
        obtain ⟨k, hk⟩ := inner (.alg a (pc + 1) L dst :: above) d' rest fs' (by show split below ([] ++ [_]) = _; rw [split_past, hs]; rfl) hd
        exact ⟨1 + k, by simpa using first.trans hk⟩
  refine run.mutual_partial_correctness P H ag
    (motive_1 := fun below a pc L dst w r => Ended P ag (.alg a pc L dst :: below) w below dst r.2 r.1)
    (motive_2 := fun below fs w r => ∀ c d rest e, below = .resumed c d :: rest → Ended P ag (fs ++ below) w below e r.2 r.1) ?_ ?_
  · intro run resumed ihr ihs below a pc L dst w r h
    split at h
    · cases h
    · rename_i l hf
      obtain ⟨p, i⟩ := l
      split at h
      · rename_i ho
        exact (ihr _ _ _ _ _ _ _ h).before (.one (one_go hf ho))
      · rename_i o σ₁ cx₁ ho
        cases h
        cases o with
        | returns v => exact fun fs' hd => ⟨1, .one (one_returns hf ho hd)⟩
        | yields v c saved => exact fun above d rest fs' hs hd => ⟨1, .one (one_yields hf ho hs hd)⟩
      · rename_i ho
        exact calls run ihr (.one (one_call hf ho)) h
      · rename_i d c fs σ₁ ho
        have first : Comes P ag 1 _ w _ (w.to σ₁ w.context) := .one (one_resume hf ho)
        cases hr : resumed (.resumed c d :: .alg a (pc + 1) L dst :: below) fs (w.to σ₁ w.context) with
        | none => simp [hr] at h
        | some r₁ =>
          obtain ⟨o, w₂⟩ := r₁
          simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
          cases o with
          | returns v =>
            obtain ⟨k, hk⟩ := ihs _ _ _ _ hr c d _ 0 rfl _ rfl
            exact (ihr _ _ _ _ _ _ _ h).before (first.trans hk)
          | yields v c' saved =>
            simp only at h
            split at h
            · rename_i e; subst e
              obtain ⟨k, hk⟩ := ihs _ _ _ _ hr c' d _ 0 rfl [] d _ _ rfl rfl
              rw [List.append_nil] at hk
              exact (ihr _ _ _ _ _ _ _ h).before (first.trans hk)
            · cases h
      · -- the host is asked
        rename_i d b args σ₁ ho
        split at h
        · rename_i v w₁ hr
          exact (ihr _ _ _ _ _ _ _ h).before (one_host hf ho hr)
        · rename_i q vs w₁ hr
          exact calls run ihr (one_host hf ho hr) h
        · cases h
      · cases h
  · intro run resumed ihr ihs below fs w r h c d rest e eb
    split at h
    · rename_i a pc L dst fs
      cases hr : run (fs ++ below) a pc L dst w with
      | none => simp [hr] at h
      | some r₁ =>
        obtain ⟨o, w₂⟩ := r₁
        have inner := ihr _ _ _ _ _ _ _ hr
        simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
        cases o with
        | returns v =>
          simp only at h
          split at h
          · cases h
            subst eb
            exact fun fs' hd => inner fs' hd
          · obtain ⟨k, hk⟩ := inner _ rfl
            exact (ihs _ _ _ _ h c d rest e eb).before hk
          · cases h
        | yields v c' saved =>
          simp only at h
          split at h
          · rename_i hp
            cases h
            subst eb
            intro above d' rest' fs' hs hd
            simp only [split] at hs
            cases hs
            obtain ⟨k, hk⟩ := inner fs _ _ fs' (by rw [split_plain fs [] hp]; rfl) hd
            exact ⟨k, by simpa using hk⟩
          · cases h
    · cases h

/-- An algorithm that returns hands its value to the one that called it. -/
theorem returns {P : Program} {ag : Ref} {a a' : AlgId} {pc pc' dst dst' : Nat} {L L' : Locals M} {w w' : World M H} {v : Value M} {below : List (Frame M.toSorts)} (h : run P H ag (.alg a' pc' L' dst' :: below) a pc L dst w = some (.returns v, w')) :
    ∃ k, Comes P ag k (.alg a pc L dst :: .alg a' pc' L' dst' :: below) w (.alg a' pc' (setLocal L' dst v) dst' :: below) w' := (sound P H ag).1 _ _ _ _ _ _ _ h _ rfl


end Base
