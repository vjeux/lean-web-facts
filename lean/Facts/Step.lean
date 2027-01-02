import Facts.Actions

/-!
# The step with unknowns

`Knowledge.step` takes a step of lean-web's machine in a configuration in which some values are not known. Where it goes on, the machine goes on alike from every
configuration that has values in their place, wherever its cells are (`step_goes`). Where it stops at a limit of the implementation, the machine stops there, too, and a program
sees that as the same error. Where a step has no proof, or would have to look into an unknown, it stops, and nothing is said (spec 025 FR2). Where nothing is an unknown, there is
no such step: then it stops where the machine does, for the same reason (spec 020 FR2, `Facts.step_nothing`).

The run with unknowns can have a host of its own, since what a page shows can be unknown, too. `HostGoes` says what the two hosts have to do with each other.
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- The configuration `d` is `c` with its unknowns filled in, and its cells where they really are. `HR` says what the states of the hosts have to do with each other, after
how many steps of each run: no program can read these numbers, but a host may write them beside what it logs. -/
structure Under {H H' : HostOps M} (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : Nat → Nat → H.State → H'.State → Prop) (c : Config M H) (d : Config M H') :
    Prop where
  frames : d.frames = c.frames.map F.frame
  context : d.context = c.context.map F.addr
  agent : d.agent = F.addr c.agent
  store : R c.store d.store
  host : HR c.steps d.steps c.host d.host

/-- Whether a stop is that something was too much for the implementation. -/
def stopsAtLimit : Stop → Bool
  | .limit _ => true
  | _ => false

/-- Whether the run with the unknowns filled in has to stop for the same reason (`Filling.fails`). -/
def Filling.stops {S : Sorts} (F : Filling S) (why : Stop) : Bool :=
  match stopsAtLimit why with
  | true => true
  | false => F.both

/-- Where nobody asks that both runs fail alike, the other run only has to stop at a limit. -/
theorem Filling.need_not_stop {S : Sorts} {F : Filling S} (nb : F.both = false) {why : Stop} {C : Prop} (no : stopsAtLimit why = false) (h : F.stops why = true) : C := by
  unfold Filling.stops at h
  rw [no] at h
  exact Bool.noConfusion (nb.symm.trans h)

theorem Filling.stops_stop {S : Sorts} (F : Filling S) (why : Fault) (alg : AlgId) (p : StepPath) : F.stops (why.stop alg p) = F.fails why := by cases why <;> rfl

/-- When `x` goes on, ends or asks for a choice, `y` does so alike. `to` says of a choice of the real host which one of the other host stands for it. That can depend on what
both hosts keep, which says what can happen now, and on the filling: a text that somebody types is a choice of the real host, and here an unknown. When `x` stops at a limit, `y` does,
too, and where both runs have to fail alike, it stops for the same reason. `n` and `n'` are how many steps the runs have taken with this one. -/
structure Goes {H H' : HostOps M} (to : H.State → H'.State → H'.Choice → H.Choice → Prop) (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : Nat → Nat → H.State → H'.State → Prop)
    (n n' : Nat) (x : StepResult M H) (y : StepResult M H') : Prop where
  next : ∀ c, x = .next c → ∃ d, y = .next d ∧ Under F R HR c d
  needs : ∀ c f, x = .needs c f → ∃ d g, y = .needs d g ∧ Under F R HR c d ∧
    ∀ ch x, to c.host d.host ch x → (f x = none ∧ g ch = none) ∨ ∃ c' d', f x = some c' ∧ g ch = some d' ∧ Under F R HR c' d'
  done : ∀ v c, x = .done v c → ∃ d, y = .done (F.val v) d ∧ Under F R HR c d
  stop : ∀ why c, x = .stop why c → F.stops why = true → ∃ d, y = .stop why d ∧ Under F R HR c d ∧ HR n n' c.host d.host

/-- Shows of an operation of the real host that it stops for the same reason, where it has to. -/
syntax "stops" : tactic

-- The last one is tried first: nobody asks for it here, or it is so by computation, for a limit or where nothing is an unknown.
macro_rules | `(tactic| stops) => `(tactic|
  (intro both; replace both : Filling.both _ = true := both; simp only [List.map_cons, List.map_nil, Filling.both_sym _ both, Filling.both_real _ both]; rfl))
macro_rules | `(tactic| stops) => `(tactic| exact fun _ => rfl)
macro_rules | `(tactic| stops) => `(tactic| exact fun both => Filling.need_not_stop (by with_reducible assumption) rfl both)

/-- What an operation of the one host answers, and what that of the real one does. -/
inductive AnswersAlike {State State' Choice Choice' : Type} (to : Choice' → Choice → Prop) (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : State → State' → Prop) :
    HostAnswer M State Choice → HostAnswer M State' Choice' → Prop where
  | value {v : Value M} {σ τ : M.Store} {s : State} {t : State'} (hR : R σ τ) (hh : HR s t) : AnswersAlike to F R HR (.value v σ s) (.value (F.val v) τ t)
  | call {a : AlgId} {args : List (Value M)} {σ τ : M.Store} {s : State} {t : State'} (hR : R σ τ) (hh : HR s t) :
      AnswersAlike to F R HR (.call a args σ s) (.call a (args.map F.val) τ t)
  | choose {f : Choice → Option (Value M × M.Store × State)} {g : Choice' → Option (Value M × M.Store × State')}
      (h : ∀ ch x, to ch x → (f x = none ∧ g ch = none) ∨ ∃ v σ τ s t, f x = some (v, σ, s) ∧ g ch = some (F.val v, τ, t) ∧ R σ τ ∧ HR s t) :
      AnswersAlike to F R HR (.choose f) (.choose g)
  | stop {why : Stop} {y : HostAnswer M State' Choice'} (h : F.stops why = true → y = .stop why := by stops) : AnswersAlike to F R HR (.stop why) y

/-- The operations of the one host do what those of the real one do. They are asked at the next step of each run. -/
def HostGoes (H H' : HostOps M) (to : H.State → H'.State → H'.Choice → H.Choice → Prop) (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : Nat → Nat → H.State → H'.State → Prop) : Prop :=
  ∀ {a : AlgId} {args : List (Value M)} {σ τ : M.Store} {s : H.State} {t : H'.State} (k k' : Nat), R σ τ → HR k k' s t →
    AnswersAlike (to s t) F R (HR (k + 1) (k' + 1)) (H.op a args (k + 1) σ s) (H'.op a (args.map F.val) (k' + 1) τ t)

/-- The relation of the hosts goes on when each run takes a step. -/
def GoesOn {S S' : Type} (HR : Nat → Nat → S → S' → Prop) : Prop := ∀ {k k' s t}, HR k k' s t → HR (k + 1) (k' + 1) s t

/-- It goes on with the steps, however many the real run takes for one of the other. -/
def Lasts {S S' : Type} (HR : Nat → Nat → S → S' → Prop) : Prop := ∀ {k k' s t} (j : Nat), HR k k' s t → HR (k + 1) (k' + 1 + j) s t

theorem Lasts.goesOn {S S' : Type} {HR : Nat → Nat → S → S' → Prop} (h : Lasts HR) : GoesOn HR := h 0

/-! ## Searches -/

/-- `seekNext` with unknowns. -/
def Knowledge.seekNext (K : Knowledge M.toSorts) (E : Env M) (c : Test) (x r : Nat) : (most : Nat) → Locals M → M.Store → Res M (Sought × Locals M)
  | 0, L, σ => .ok (.more, L) σ
  | most + 1, L, σ => match (local? L r).visit with
    | some (some (v, rest)) => match K.test E (setLocal (setLocal L r rest) x v) c σ with
      | .ok true σ => .ok (.found, setLocal (setLocal L r rest) x v) σ
      | .ok false σ => K.seekNext E c x r most (setLocal (setLocal L r rest) x v) σ
      | .fail why σ => .fail why σ
    | some none => .ok (.nothing, L) σ
    | none => .fail (.stuck n%"not a List") σ

/-- `seek` with unknowns. -/
def Knowledge.seek (K : Knowledge M.toSorts) (E : Env M) (c : Test) (x : Nat) (wanted : Bool) : List (Value M) → Locals M → M.Store → Res M (Option (Value M))
  | [], _, σ => .ok none σ
  | v :: vs, L, σ => match K.test E (setLocal L x v) c σ with
    | .ok b σ => match b, wanted with
      | true, true | false, false => .ok (some v) σ
      | _, _ => K.seek E c x wanted vs (setLocal L x v) σ
    | .fail why σ => .fail why σ

/-- `seekOne` with unknowns. -/
def Knowledge.seekOne (K : Knowledge M.toSorts) (E : Env M) (c : Test) (x : Nat) : List (Value M) → Option (Value M) → Locals M → M.Store → Res M (Option (Value M))
  | [], found, _, σ => .ok found σ
  | v :: vs, found, L, σ => match K.test E (setLocal L x v) c σ with
    | .ok true σ => match found with
      | some _ => .ok none σ
      | none => K.seekOne E c x vs (some v) (setLocal L x v) σ
    | .ok false σ => K.seekOne E c x vs found (setLocal L x v) σ
    | .fail why σ => .fail why σ

/-- `seekFirst` with unknowns. -/
def Knowledge.seekFirst (K : Knowledge M.toSorts) (E : Env M) (c : Test) (x : Nat) : List (Value M) → Locals M → M.Store → Res M (Bool × Locals M)
  | [], L, σ => .ok (false, L) σ
  | v :: vs, L, σ => match K.test E (setLocal L x v) c σ with
    | .ok true σ => .ok (true, setLocal L x v) σ
    | .ok false σ => K.seekFirst E c x vs (setLocal L x v) σ
    | .fail why σ => .fail why σ

def Knowledge.lookFor (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) (what : Search) (x : Nat) (xs : Exp) (c : Test) (σ : M.Store) : Res M (Option (Value M)) :=
  match allElements (K.eval E L (.elements xs) σ) with
  | .ok vs σ => match what with
    | .any | .the => K.seek E c x true vs L σ
    | .all => K.seek E c x false vs L σ
    | .one => K.seekOne E c x vs none L σ
  | .fail why σ => .fail why σ

def Knowledge.lookForFirst (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) (x rest : Nat) (xs : Exp) (c : Test) (σ : M.Store) : Res M (Bool × Locals M) :=
  match K.eval E L (.elements xs) σ with
  | .ok v σ => match itemsOf v with
    | some (vs, left) => withLeft rest left (K.seekFirst E c x vs L σ)
    | none => .fail (.stuck n%"not a List") σ
  | .fail why σ => .fail why σ

/-! ## The step -/

section
variable (K : Knowledge M.toSorts) {H : HostOps M} (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (h : H.State) (k : Nat) (p : StepPath)

/-- What isn't known, or has no proof here. -/
def refuse (σ : M.Store) : StepResult M H := .stop (.unsupported n%"#unknown") ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩

/-- Whether the cell that a value leads to at once may change (`Filling.fixed`). -/
def Knowledge.changes (K : Knowledge M.toSorts) : Value M → Bool
  | .record r | .obj r | .list r => !K.fixes r
  | _ => true

/-- The same values, when the cell that is going to change may do so: the first one of them, or the last one for a context that is suspended. -/
def Knowledge.onlyAlone (K : Knowledge M.toSorts) (which : List (Value M) → Option (Value M)) : Res M (List (Value M)) → Res M (List (Value M))
  | .ok vs σ => match which vs with
    | some v => match K.changes v with
      | true => .ok vs σ
      | false => .fail unknownFault σ
    | none => .ok vs σ
  | .fail why σ => .fail why σ

/-- The same values, when the first one doesn't keep the field to itself. Of an object the store has to say whether the field is there, since no step adds one. And what a cell keeps to itself is
changed by nobody who doesn't know it, also in a Record. -/
def Knowledge.onlyTold (K : Knowledge M.toSorts) (f : Name) : Res M (List (Value M)) → Res M (List (Value M))
  | .ok (.obj r :: vs) σ => match K.tellsOf r f with
    | true => .ok (.obj r :: vs) σ
    | false => .fail unknownFault σ
  | .ok (.record r :: vs) σ => match K.tellsOf r f with
    | true => .ok (.record r :: vs) σ
    | false => .fail unknownFault σ
  | r => r

/-- `act` -/
def Knowledge.actOn (a : Action) (E : Env M) : Res M (List (Value M)) → StepResult M H
  | .ok vs σ => acted alg pc L dst fs cx ag h k p (K.act a E vs σ cx)
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- Run the target of a call. What something stands for in place of its steps is refused. -/
def Knowledge.enter (P : Machine.Program) (H : HostOps M) (h : H.State) (d : Nat) (σ₀ σ : M.Store) (t : Target M) : StepResult M H :=
  match P.def? t.alg with
  | some (.proc q) => match q.shortcut with
    | none => started alg pc L dst fs cx ag h k p q d (bindArgs t.lenient q.params t.args σ)
    | some _ => refuse alg pc L dst fs cx ag h k σ
  | some .host => answered alg pc L dst fs cx ag k p P d σ₀ h (H.op t.alg t.args k σ h)
  | none => stopHere alg pc L dst fs cx ag h k p (.unsupported t.alg) σ

/-- `call` -/
def Knowledge.callWith (E : Env M) (H : HostOps M) (h : H.State) (d : Nat) (f : Callee) (σ₀ : M.Store) : Res M (List (Value M)) → StepResult M H
  | .ok vs σ => match K.tooMuch σ cx f vs with
    | some (some which) => refused alg pc L dst fs cx ag h k p which d (callError E which alg σ)
    | some none => match K.resolve E σ f vs with
      | .ok t => Knowledge.enter alg pc L dst fs cx ag k p E.prog H h d σ₀ σ t
      | .error why => stopHere alg pc L dst fs cx ag h k p why σ
    | none => refuse alg pc L dst fs cx ag h k σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- Run one instruction. -/
def Knowledge.exec (H : HostOps M) (h : H.State) (E : Env M) (σ : M.Store) : Instr → StepResult M H
  | .eval d e => putIn alg pc L dst fs cx ag h k p d (K.eval E L e σ)
  | .setField r f e => putInField alg pc L dst fs cx ag h k p f (K.onlyTold f (K.onlyAlone List.head? (K.evalAll E L [r, e] σ)))
  | .setElem l i e => putInList alg pc L dst fs cx ag h k p (K.onlyAlone List.head? (K.evalAll E L [l, i, e] σ))
  | .act a args => K.actOn alg pc L dst fs cx ag h k p a E (K.evalArgs E L args σ)
  | .call d f args => K.callWith alg pc L dst fs cx ag k p E H h d f σ (K.evalArgs E L args σ)
  | .ret e => returned alg pc L dst fs cx ag h k p (K.eval E L e σ)
  | .returnIfAbrupt d e => unwrapped alg pc L dst fs cx ag h k p d (K.eval E L e σ)
  | .mustBeNormal d e => normalOnly alg pc L dst fs cx ag h k p d (K.eval E L e σ)
  | .jump skip => .next ⟨.alg alg (pc + 1 + skip) L dst :: fs, cx, ag, σ, h, k⟩
  | .loop back => .next ⟨.alg alg (pc - back) L dst :: fs, cx, ag, σ, h, k⟩
  | .branch t skip => branchOn alg pc L dst fs cx ag h k p skip (K.test E L t σ)
  | .next x r skip => nextOf alg pc L dst fs cx ag h k p x r skip σ (local? L r)
  | .nextSuch x r c skip => nextFound alg pc L dst fs cx ag h k p skip (K.seekNext E c x r mostInAStep L σ)
  | .first x r xs c skip => firstFound alg pc L dst fs cx ag h k p skip (K.lookForFirst E L x r xs c σ)
  | .search what d x xs c => searched alg pc L dst fs cx ag h k p what d x (K.lookFor E L what x xs c σ)
  | .assert t => assertThat alg pc L dst fs cx ag h k p (K.test E L t σ)
  | .resume d c v => resumeWith alg pc L dst fs cx ag h k p d (K.onlyAlone List.head? (K.evalAll E L [c, v] σ))
  | .suspend d r v c => match K.topAlone cx with
    | true => suspendWith alg pc L dst fs cx ag h k p d (K.onlyAlone List.getLast? (K.evalAll E L [r, v, c] σ))
    | false => refuse alg pc L dst fs cx ag h k σ
  | .unsupported what => stopHere alg pc L dst fs cx ag h k p (.unsupported what) σ

end

/-- Whether it is known that the realm has no error for a program that sees a limit, when it has none. -/
def Knowledge.knowsLimit (K : Knowledge M.toSorts) {H : HostOps M} (P : Machine.Program) (c : Config M H) : Bool :=
  match thrower P c.frames with
  | some (fs, _) => K.knowsIntrinsics ⟨P, fs, c.context, c.agent⟩ c.store
  | none => true

/-- What a step gives when a stop at a limit is a throw (`Machine.seenByProgram`). -/
def Knowledge.seenByProgram (K : Knowledge M.toSorts) {H : HostOps M} (P : Machine.Program) (k : Nat) : StepResult M H → StepResult M H
  | .stop (.limit which) c => match limitError P which c with
    | some (e, σ, fs, d) => returnValue d fs c.context c.agent c.host k e σ
    | none => match K.knowsLimit P c with
      | true => .stop (.limit which) c
      | false => .stop (.unsupported n%"#unknown") c
  | r => r

/-- One step with unknowns. -/
def Knowledge.step (K : Knowledge M.toSorts) (P : Machine.Program) (H : HostOps M) (c : Config M H) : StepResult M H :=
  match c with
  | ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩ => match fetch P alg pc with
    | some ⟨p, i⟩ => K.seenByProgram P (k + 1) (K.exec alg pc L dst fs cx ag (k + 1) p H h ⟨P, fs, cx, ag⟩ σ i)
    | none => .stop (.stuck alg 0 n%"no instruction") ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩
  | ⟨fs, cx, ag, σ, h, k⟩ => .stop (.stuck 0 0 n%"nothing to run") ⟨fs, cx, ag, σ, h, k⟩

/-- Whether every algorithm is run by its steps: none has a shortcut (`Machine.Shortcut`). -/
def IsPlain (P : Machine.Program) : Prop := ∀ a q, P.def? a = some (.proc q) → q.shortcut = none

/-! ## Each instruction goes on alike -/

section
variable {H H' : HostOps M} {to : H.State → H'.State → H'.Choice → H.Choice → Prop} {HR : Nat → Nat → H.State → H'.State → Prop} {h : H.State} {h' : H'.State} {n n' : Nat}

theorem next_goes {c : Config M H} {d : Config M H'} (hu : Under F R HR c d) : Goes to F R HR n n' (.next c) (.next d) where
  next _ hc := by cases hc; exact ⟨d, rfl, hu⟩
  needs _ _ hc := by cases hc
  done _ _ hc := by cases hc
  stop _ _ hc := by cases hc

theorem done_goes {v : Value M} {c : Config M H} {d : Config M H'} (hu : Under F R HR c d) : Goes to F R HR n n' (.done v c) (.done (F.val v) d) where
  next _ hc := by cases hc
  needs _ _ hc := by cases hc
  done _ _ hc := by cases hc; exact ⟨d, rfl, hu⟩
  stop _ _ hc := by cases hc

theorem stop_goes {why : Stop} {c : Config M H} {y : StepResult M H'} (hy : F.stops why = true → ∃ d, y = .stop why d ∧ Under F R HR c d ∧ HR n n' c.host d.host) :
    Goes to F R HR n n' (.stop why c) y where
  next _ hc := by cases hc
  needs _ _ hc := by cases hc
  done _ _ hc := by cases hc
  stop _ _ hc := by cases hc; exact hy

/-- What is refused is refused because something isn't known, and where both runs have to fail alike, everything is. -/
theorem refused_here {c : Config M H} {y : StepResult M H'} (known : F.both = true → False) : Goes to F R HR n n' (.stop (.unsupported n%"#unknown") c) y :=
  stop_goes fun both => (known both).elim

variable (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (k k' : Nat) (p : StepPath)

/-- Both stop at this instruction for the same reason. -/
theorem here_goes (hR : R σ τ) (hh : HR k k' h h') (why : Stop) :
    Goes to F R HR k k' (.stop why ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩)
      (.stop why ⟨.alg alg pc (F.locals L) dst :: fs.map F.frame, cx.map F.addr, F.addr ag, τ, h', k'⟩) :=
  stop_goes fun _ => ⟨_, rfl, ⟨rfl, rfl, rfl, hR, hh⟩, hh⟩

/-- What an instruction does with something that it has to evaluate first stops when that fails. -/
theorem failed_goes {α : Type} (hh : HR k k' h h') {why : Fault} {y : Res M α} (f : Res M α → StepResult M H')
    (hf : ∀ why τ, f (.fail why τ) = stopHere alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p why τ) (hy : F.fails why = true → y.FailsWith why (R σ)) :
    Goes to F R HR k k' (stopHere alg pc L dst fs cx ag h k p why σ) (f y) :=
  stop_goes fun both => by
    obtain ⟨τ, rfl, hR⟩ := Res.failsWith_eq (hy (by rw [← F.stops_stop why alg p]; exact both))
    exact ⟨_, hf why τ, ⟨rfl, rfl, rfl, hR, hh⟩, hh⟩

/-- Both stop here, by computation, or since the values that the instruction looks at are no unknowns where both runs have to fail alike. -/
macro "stops_here" hR:ident hh:ident : tactic => `(tactic| first
  | exact here_goes _ _ _ _ _ _ _ _ _ $hR $hh _
  | (refine stop_goes fun both => ?_
     replace both : Filling.both _ = true := both
     simp only [List.map_cons, List.map_nil, Filling.both_sym _ both, Filling.both_real _ both]
     exact ⟨_, rfl, ⟨rfl, rfl, rfl, $hR, $hh⟩, $hh⟩))

theorem goOn_goes (hR : R σ τ) (hh : HR k k' h h') :
    Goes to F R HR n n' (goOn alg pc L dst fs ag h k cx σ) (goOn alg pc (F.locals L) dst (fs.map F.frame) (F.addr ag) h' k' (cx.map F.addr) τ) :=
  next_goes ⟨rfl, rfl, rfl, hR, hh⟩

theorem goOnWith_goes (hR : R σ τ) (hh : HR k k' h h') (d : Nat) (v : Value M) :
    Goes to F R HR n n' (goOnWith alg pc L dst fs cx ag h k d v σ)
      (goOnWith alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' d (F.val v) τ) :=
  next_goes ⟨by simp only [List.map_cons, Filling.frame, F.setLocal_locals], rfl, rfl, hR, hh⟩

theorem returnValue_goes (hR : R σ τ) (hh : HR k k' h h') (v : Value M) :
    Goes to F R HR n n' (returnValue dst fs cx ag h k v σ) (returnValue dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' (F.val v) τ) := by
  unfold returnValue
  rw [deliver_eq]
  cases deliver fs dst v with
  | none => exact done_goes ⟨rfl, rfl, rfl, hR, hh⟩
  | some fs => exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩

theorem putIn_goes (hh : HR k k' h h') (d : Nat) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes to F R HR k k' (putIn alg pc L dst fs cx ag h k p d x) (putIn alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p d y) := by
  cases hx with
  | ok hR => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d _
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy

/-- What goes on goes on alike, and the cell that changes may do so. -/
theorem onlyAlone_alike (hF : F.Knows K) {which : List (Value M) → Option (Value M)} {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R (List.map F.val) (K.onlyAlone which x) y ∧ ∀ vs σ, K.onlyAlone which x = .ok vs σ → ∀ v, which vs = some v → K.changes v = true := by
  cases hx with
  | fail hy => exact ⟨.fail hy, fun _ _ h => by cases h⟩
  | @ok vs σ τ hR =>
    have of : K.onlyAlone which (.ok vs σ) = match which vs with
      | some v => match K.changes v with
        | true => .ok vs σ
        | false => .fail unknownFault σ
      | none => .ok vs σ := rfl
    rw [of]
    split
    · next v hw =>
      split
      · next hc => exact ⟨.ok hR, fun _ _ h w hv => by cases h; rw [hw] at hv; cases hv; exact hc⟩
      · next hc =>
        refine ⟨.fail fun both => ?_, fun _ _ h => by cases h⟩
        rw [hF.both both] at hc
        unfold Knowledge.changes at hc
        split at hc <;> cases hc
    · next hw => exact ⟨.ok hR, fun _ _ h v hv => by cases h; rw [hw] at hv; cases hv⟩

theorem onlyTold_alike (hF : F.Knows K) (f : Name) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R (List.map F.val) (K.onlyTold f x) y ∧ (∀ vs σ, K.onlyTold f x = .ok vs σ → x = .ok vs σ ∧ ∀ r, vs.head? = some (.obj r) → F.hidden r f = false) := by
  cases hx with
  | fail hy => exact ⟨.fail hy, fun _ _ h => by cases h⟩
  | @ok vs σ τ hR =>
    unfold Knowledge.onlyTold
    split
    · next r vs _ e =>
      cases e
      split
      · next ht => exact ⟨.ok hR, fun _ _ h => (by cases h; exact ⟨rfl, fun s hs => (by cases hs; exact hF.tellsOf ht)⟩)⟩
      · next ht => exact ⟨.fail fun both => (by rw [hF.both both] at ht; cases ht), fun _ _ h => (by cases h)⟩
    · next r vs _ e =>
      cases e
      split
      · exact ⟨.ok hR, fun _ _ h => (by cases h; exact ⟨rfl, fun s hs => (by cases hs)⟩)⟩
      · next ht => exact ⟨.fail fun both => (by rw [hF.both both] at ht; cases ht), fun _ _ h => (by cases h)⟩
    · next no _ =>
      refine ⟨.ok hR, fun ws ρ h => ?_⟩
      cases h
      refine ⟨rfl, fun s hs => ?_⟩
      cases vs with
      | nil => cases hs
      | cons v vs => cases hs; exact absurd rfl (no s vs σ)

theorem putInField_goes (hs : Fills M F R) (hF : F.Knows K) (hh : HR k k' h h') (f : Name) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y)
    (ha : ∀ vs σ, x = .ok vs σ → ∀ v, vs.head? = some v → K.changes v = true) (ht : ∀ vs σ, x = .ok vs σ → ∀ r, vs.head? = some (.obj r) → F.hidden r f = false) :
    Goes to F R HR k k' (putInField alg pc L dst fs cx ag h k p f x) (putInField alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p f y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | @ok vs σ τ hR =>
    rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
    · stops_here hR hh
    · cases v <;> stops_here hR hh
    · cases v with
      | record r => exact goOn_goes alg pc L dst fs cx ag k k' (hs.setField r f w hR (hF.may (ha _ _ rfl _ rfl))) hh
      | obj r =>
        simp only [List.map_cons, List.map_nil, Filling.val, putInField, hs.field r f hR (ht _ _ rfl r rfl), isThere_eq]
        cases isThere (M.field σ r f) with
        | true => exact goOn_goes alg pc L dst fs cx ag k k' (hs.setField r f w hR (hF.may (ha _ _ rfl _ rfl))) hh
        | false => stops_here hR hh
      | _ => stops_here hR hh
    · cases v <;> stops_here hR hh

theorem putInList_goes (hs : Fills M F R) (hF : F.Knows K) (hh : HR k k' h h') {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y)
    (ha : ∀ vs σ, x = .ok vs σ → ∀ v, vs.head? = some v → K.changes v = true) :
    Goes to F R HR k k' (putInList alg pc L dst fs cx ag h k p x) (putInList alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | @ok vs σ τ hR =>
    rcases vs with _ | ⟨l, _ | ⟨i, _ | ⟨v, _ | ⟨x, xs⟩⟩⟩⟩
    · stops_here hR hh
    · stops_here hR hh
    · cases i <;> first | stops_here hR hh | (rename_i a; cases a <;> first | stops_here hR hh | (rename_i n; cases n <;> stops_here hR hh))
    · cases i with
      | math a => cases a with
        | int n => cases n with
          | ofNat n =>
            simp only [List.map_cons, List.map_nil, Filling.val, putInList]
            cases hr : elements? l with
            | none =>
              refine stop_goes fun both => ?_
              have : elements? (F.val l) = none := by
                cases l <;> first
                  | (cases hr; done)
                  | rfl
                  | (rw [F.both_sym both]; rfl)
                  | (rw [F.both_real both]; rfl)
              rw [this]
              exact ⟨_, rfl, ⟨rfl, rfl, rfl, hR, hh⟩, hh⟩
            | some r =>
              simp only [elements?_some hr, hs.length r hR]
              cases Nat.blt n (M.length σ r) with
              | true =>
                have alone : F.fixed r = false := by
                  have := ha _ _ rfl _ rfl
                  cases l <;> cases hr <;> exact hF.may this
                exact goOn_goes alg pc L dst fs cx ag k k' (hs.setElem r n v hR alone) hh
              | false => stops_here hR hh
          | negSucc n => stops_here hR hh
        | _ => stops_here hR hh
      | _ => stops_here hR hh
    · cases i <;> first | stops_here hR hh | (rename_i a; cases a <;> first | stops_here hR hh | (rename_i n; cases n <;> stops_here hR hh))

theorem started_goes (hh : HR k k' h h') (q : Proc) (d : Nat) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Goes to F R HR k k' (started alg pc L dst fs cx ag h k p q d x) (started alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p q d y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | ok hR => exact next_goes ⟨by simp only [List.map_cons, Filling.frame, initialLocals_eq], rfl, rfl, hR, hh⟩

theorem returned_goes (hh : HR k k' h h') {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes to F R HR k k' (returned alg pc L dst fs cx ag h k p x) (returned alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | ok hR => exact returnValue_goes dst fs cx ag k k' hR hh _

theorem unwrapped_goes (hh : HR k k' h h') (d : Nat) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes to F R HR k k' (unwrapped alg pc L dst fs cx ag h k p d x) (unwrapped alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p d y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | @ok v σ τ hR => cases v with
    | completion t v w =>
      simp only [Filling.val, unwrapped]
      cases Nat.beq t n%"normal" with
      | true => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d v
      | false => exact returnValue_goes dst fs cx ag k k' hR hh (.completion t v w)
    | _ => stops_here hR hh

/-- The limit that is the reason for a completion is the same with the unknowns filled in, when there is one. -/
theorem limitOf_val (t : Name) (w : Value M) (h : (limitOf t w).isSome = true ∨ F.both = true) : limitOf t (F.val w) = limitOf t w := by
  unfold limitOf at h ⊢
  generalize Nat.beq t n%"throw" = throws at h ⊢
  cases throws with
  | false => rfl
  | true => cases w <;> first
    | rfl
    | (rcases h with h | both
       · cases h
       · first | rw [F.both_sym both] | rw [F.both_real both])

theorem normalOnly_goes (hh : HR k k' h h') (d : Nat) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes to F R HR k k' (normalOnly alg pc L dst fs cx ag h k p d x) (normalOnly alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p d y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | @ok v σ τ hR => cases v with
    | completion t v w =>
      simp only [Filling.val, normalOnly]
      cases Nat.beq t n%"normal" with
      | true => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d v
      | false =>
        have same := limitOf_val (F := F) t w
        revert same
        cases limitOf t w with
        | none => exact fun same => stop_goes fun both => by rw [same (.inr both)]; exact ⟨_, rfl, ⟨rfl, rfl, rfl, hR, hh⟩, hh⟩
        | some which => intro same; rw [same (.inl rfl)]; stops_here hR hh
    | _ => stops_here hR hh

theorem branchOn_goes (hh : HR k k' h h') (skip : Nat) {x y : Res M Bool} (hx : Alike F R id x y) :
    Goes to F R HR k k' (branchOn alg pc L dst fs cx ag h k p skip x) (branchOn alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p skip y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | ok hR =>
    rename_i b _ _
    cases b with
    | true => exact goOn_goes alg pc L dst fs cx ag k k' hR hh
    | false => exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩

theorem assertThat_goes (hh : HR k k' h h') {x y : Res M Bool} (hx : Alike F R id x y) :
    Goes to F R HR k k' (assertThat alg pc L dst fs cx ag h k p x) (assertThat alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | ok hR =>
    rename_i b _ _
    cases b with
    | true => exact goOn_goes alg pc L dst fs cx ag k k' hR hh
    | false => stops_here hR hh

theorem nextOf_goes (hR : R σ τ) (hh : HR k k' h h') (x r skip : Nat) (v : Value M) :
    Goes to F R HR k k' (nextOf alg pc L dst fs cx ag h k p x r skip σ v)
      (nextOf alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p x r skip τ (F.val v)) := by
  unfold nextOf
  split
  · next w rest hv =>
    rw [visit_eq hv]
    simp only [Option.map_some, F.setLocal_locals]
    exact goOnWith_goes alg pc (setLocal L r rest) dst fs cx ag k k' hR hh x w
  · next hv => rw [visit_eq hv]; exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩
  · next hv => exact stop_goes fun both => by rw [visit_none both hv]; exact ⟨_, rfl, ⟨rfl, rfl, rfl, hR, hh⟩, hh⟩

theorem acted_goes (hh : HR k k' h h') {x y : Acted M} (hx : AlikeA F R x y) :
    Goes to F R HR k k' (acted alg pc L dst fs cx ag h k p x) (acted alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p y) := by
  cases hx with
  | ok hR => exact goOn_goes alg pc L dst fs _ ag k k' hR hh
  | @fail why σ _ hy =>
    refine stop_goes fun both => ?_
    obtain ⟨τ, rfl, hR⟩ := Acted.failsWith_eq (hy (by rw [← F.stops_stop why alg p]; exact both))
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, hR, hh⟩, hh⟩

theorem actOn_goes (hs : Fills M F R) (hF : F.Knows K) (hh : HR k k' h h') {a : Action} {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Goes to F R HR k k' (K.actOn alg pc L dst fs cx ag h k p a E x)
      (Machine.actOn alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p a (F.env E) y) := by
  cases hx with
  | ok hR => exact acted_goes alg pc L dst fs cx ag k k' p hh (act_alike hs hF hR a _ cx)
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy

theorem seekNext_alike (hs : Fills M F R) (hF : F.Knows K) (c : Test) (x r : Nat) : ∀ (most : Nat) (L : Locals M) {σ τ : M.Store}, R σ τ →
    Alike F R (fun q : Sought × Locals M => (q.1, F.locals q.2)) (K.seekNext E c x r most L σ) (Machine.seekNext (F.env E) c x r most (F.locals L) τ)
  | 0, L, _, _, hR => Alike.ok (a := (Sought.more, L)) hR
  | most + 1, L, σ, τ, hR => by
    unfold Knowledge.seekNext Machine.seekNext
    rw [F.local?_locals]
    split
    · next v rest hv =>
      rw [visit_eq hv]
      simp only [Option.map_some, F.setLocal_locals]
      have ht := test_alike (E := E) (L := setLocal (setLocal L r rest) x v) hs hF c hR
      revert ht
      generalize K.test E (setLocal (setLocal L r rest) x v) c σ = a, Machine.test (F.env E) (F.locals (setLocal (setLocal L r rest) x v)) c τ = b
      intro ht
      cases ht with
      | fail => exact .fail
      | ok hR =>
        rename_i b _ _
        cases b with
        | true => exact Alike.ok (a := (Sought.found, setLocal (setLocal L r rest) x v)) hR
        | false => exact seekNext_alike hs hF c x r most _ hR
    · next hv => rw [visit_eq hv]; exact Alike.ok (a := (Sought.nothing, L)) hR
    · next hv => exact .fail fun both => by rw [visit_none both hv]; failed

theorem nextFound_goes (hh : HR k k' h h') (skip : Nat) {x y : Res M (Sought × Locals M)}
    (hx : Alike F R (fun q : Sought × Locals M => (q.1, F.locals q.2)) x y) :
    Goes to F R HR k k' (nextFound alg pc L dst fs cx ag h k p skip x) (nextFound alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p skip y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | ok hR =>
    rename_i q _ _
    obtain ⟨s, L'⟩ := q
    cases s <;> exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩

theorem firstFound_goes (hh : HR k k' h h') (skip : Nat) {x y : Res M (Bool × Locals M)}
    (hx : Alike F R (fun q : Bool × Locals M => (q.1, F.locals q.2)) x y) :
    Goes to F R HR k k' (firstFound alg pc L dst fs cx ag h k p skip x) (firstFound alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p skip y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | ok hR =>
    rename_i q _ _
    obtain ⟨s, L'⟩ := q
    cases s <;> exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩

/-! ### Searches -/

theorem integers_map (down : Bool) : ∀ (n : Nat) (a : Int), (Val.integers down a n : List (Value M)).map F.val = Val.integers down a n
  | 0, _ => rfl
  | n + 1, a => congrArg (_ :: ·) (integers_map down n _)

theorem allElements_alike {x y : Res M (Value M)} (hx : Alike F R F.val x y) : Alike F R (List.map F.val) (allElements x) (allElements y) := by
  cases hx with
  | fail => exact .fail
  | @ok v σ τ hR => cases v with
    | rest vs => simp only [Filling.val, allElements, F.vals_eq]; exact .ok hR
    | interval a n d =>
      simp only [Filling.val, allElements]
      split
      · have := Alike.ok (F := F) (to := List.map F.val) (a := (Val.integers d a n : List (Value M))) hR
        rwa [integers_map] at this
      · exact .fail
    | _ => exact .fail

section
variable (hs : Fills M F R) (hF : F.Knows K)
include hs hF

theorem seek_alike (c : Test) (x : Nat) (wanted : Bool) : ∀ (vs : List (Value M)) (L : Locals M) {σ τ : M.Store}, R σ τ →
    Alike F R (Option.map F.val) (K.seek E c x wanted vs L σ) (Machine.seek (F.env E) c x wanted (vs.map F.val) (F.locals L) τ)
  | [], _, _, _, hR => Alike.ok (a := none) hR
  | v :: vs, L, σ, τ, hR => by
    simp only [List.map_cons, Knowledge.seek, Machine.seek, F.setLocal_locals]
    have ht := test_alike (E := E) (L := setLocal L x v) hs hF c hR
    revert ht
    generalize K.test E (setLocal L x v) c σ = a, Machine.test (F.env E) (F.locals (setLocal L x v)) c τ = b
    intro ht
    cases ht with
    | fail => exact .fail
    | ok hR =>
      rename_i b _ _
      cases b <;> cases wanted <;> first
        | exact Alike.ok (a := some v) hR
        | exact seek_alike c x _ vs _ hR

theorem seekOne_alike (c : Test) (x : Nat) : ∀ (vs : List (Value M)) (found : Option (Value M)) (L : Locals M) {σ τ : M.Store}, R σ τ →
    Alike F R (Option.map F.val) (K.seekOne E c x vs found L σ) (Machine.seekOne (F.env E) c x (vs.map F.val) (found.map F.val) (F.locals L) τ)
  | [], found, _, _, _, hR => Alike.ok (a := found) hR
  | v :: vs, found, L, σ, τ, hR => by
    simp only [List.map_cons, Knowledge.seekOne, Machine.seekOne, F.setLocal_locals]
    have ht := test_alike (E := E) (L := setLocal L x v) hs hF c hR
    revert ht
    generalize K.test E (setLocal L x v) c σ = a, Machine.test (F.env E) (F.locals (setLocal L x v)) c τ = b
    intro ht
    cases ht with
    | fail => exact .fail
    | ok hR =>
      rename_i b _ _
      cases b with
      | true => cases found with
        | none => exact seekOne_alike c x vs (some v) _ hR
        | some w => exact Alike.ok (a := none) hR
      | false => exact seekOne_alike c x vs found _ hR

theorem seekFirst_alike (c : Test) (x : Nat) : ∀ (vs : List (Value M)) (L : Locals M) {σ τ : M.Store}, R σ τ →
    Alike F R (fun q : Bool × Locals M => (q.1, F.locals q.2)) (K.seekFirst E c x vs L σ) (Machine.seekFirst (F.env E) c x (vs.map F.val) (F.locals L) τ)
  | [], L, _, _, hR => Alike.ok (a := (false, L)) hR
  | v :: vs, L, σ, τ, hR => by
    simp only [List.map_cons, Knowledge.seekFirst, Machine.seekFirst, F.setLocal_locals]
    have ht := test_alike (E := E) (L := setLocal L x v) hs hF c hR
    revert ht
    generalize K.test E (setLocal L x v) c σ = a, Machine.test (F.env E) (F.locals (setLocal L x v)) c τ = b
    intro ht
    cases ht with
    | fail => exact .fail
    | ok hR =>
      rename_i b _ _
      cases b with
      | true => exact Alike.ok (a := (true, setLocal L x v)) hR
      | false => exact seekFirst_alike c x vs _ hR

theorem lookFor_alike (what : Search) (x : Nat) (xs : Exp) (c : Test) (L : Locals M) (hR : R σ τ) :
    Alike F R (Option.map F.val) (K.lookFor E L what x xs c σ) (Machine.lookFor (F.env E) (F.locals L) what x xs c τ) := by
  have he := allElements_alike (eval_alike (K := K) (E := E) (L := L) hs hF (.elements xs) hR)
  unfold Knowledge.lookFor Machine.lookFor Machine.find
  revert he
  generalize allElements (K.eval E L (.elements xs) σ) = a, allElements (Machine.eval (F.env E) (F.locals L) (.elements xs) τ) = b
  intro he
  cases he with
  | fail => exact .fail
  | ok hR =>
    cases what with
    | any => exact seek_alike hs hF c x true _ L hR
    | the => exact seek_alike hs hF c x true _ L hR
    | all => exact seek_alike hs hF c x false _ L hR
    | one => exact seekOne_alike hs hF c x _ none L hR

theorem lookForFirst_alike (x rest : Nat) (xs : Exp) (c : Test) (L : Locals M) (hR : R σ τ) :
    Alike F R (fun q : Bool × Locals M => (q.1, F.locals q.2)) (K.lookForFirst E L x rest xs c σ) (Machine.lookForFirst (F.env E) (F.locals L) x rest xs c τ) := by
  have he := eval_alike (K := K) (E := E) (L := L) hs hF (.elements xs) hR
  unfold Knowledge.lookForFirst Machine.lookForFirst goToFirst
  revert he
  generalize K.eval E L (.elements xs) σ = a, Machine.eval (F.env E) (F.locals L) (.elements xs) τ = b
  intro he
  have left {vs : List (Value M)} {l : Value M} {σ τ : M.Store} (hR : R σ τ) :
      Alike F R (fun q : Bool × Locals M => (q.1, F.locals q.2)) (withLeft rest l (K.seekFirst E c x vs L σ))
        (withLeft rest (F.val l) (Machine.seekFirst (F.env E) c x (vs.map F.val) (F.locals L) τ)) := by
    have hf := seekFirst_alike (E := E) hs hF c x vs L hR
    revert hf
    generalize K.seekFirst E c x vs L σ = a, Machine.seekFirst (F.env E) c x (vs.map F.val) (F.locals L) τ = b
    intro hf
    cases hf with
    | fail => exact .fail
    | ok hR =>
      rename_i q _ _
      have := Alike.ok (F := F) (to := fun q : Bool × Locals M => (q.1, F.locals q.2)) (a := (q.1, setLocal q.2 rest l)) hR
      simp only [← F.setLocal_locals] at this
      exact this
  cases he with
  | fail => exact .fail
  | @ok v σ τ hR => cases v with
    | rest vs =>
      show Alike F R _ (withLeft rest (.rest []) (K.seekFirst E c x vs L σ)) (withLeft rest (.rest []) (Machine.seekFirst (F.env E) c x (F.vals vs) (F.locals L) τ))
      rw [F.vals_eq]; exact left (l := .rest []) hR
    | interval a n d =>
      have := left (vs := Val.integers d a n) (l := .interval (match d with | true => a - n | false => a + n) 0 d) hR
      rw [integers_map] at this
      exact this
    | _ => exact .fail

end

/-! ### Calls -/

theorem searched_goes (hh : HR k k' h h') (what : Search) (d x : Nat) {a : Res M (Option (Value M))} {b : Res M (Option (Value M))} (hx : Alike F R (Option.map F.val) a b) :
    Goes to F R HR k k' (searched alg pc L dst fs cx ag h k p what d x a) (searched alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p what d x b) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | ok hR =>
    rename_i found _ _
    have ha : what.answer (found.map F.val) = (what.answer found).map F.val := by cases what <;> cases found <;> rfl
    have hl : setFound (F.locals L) x (found.map F.val) = F.locals (setFound L x found) := by
      cases found with
      | none => rfl
      | some v => exact F.setLocal_locals L x v
    simp only [searched, ha, hl]
    cases what.answer found with
    | none => stops_here hR hh
    | some v => exact goOnWith_goes alg pc (setFound L x found) dst fs cx ag k k' hR hh d v

theorem callError_alike (hs : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (which : Name) :
    Alike F R F.val (callError E which alg σ) (callError (F.env E) which alg τ) := by
  unfold callError
  cases M.limits.error? which alg with
  | none => exact .fail
  | some e => exact newError_alike hs hF hR e

theorem refused_goes (hh : HR k k' h h') (which : Name) (d : Nat) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes to F R HR k k' (refused alg pc L dst fs cx ag h k p which d x) (refused alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p which d y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | ok hR => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d (thrownAt which _)

/-- What comes of an answer of the host, in the next step of each run. `h₀` and `h₀'` are what the hosts kept before it. -/
theorem answered_goes (hs : Fills M F R) (hk : GoesOn HR) {P : Machine.Program} (d : Nat) {σ₀ τ₀ : M.Store} {h₀ : H.State} {h₀' : H'.State} (hR₀ : R σ₀ τ₀) (hh₀ : HR k k' h₀ h₀')
    {x : HostAnswer M H.State H.Choice} {y : HostAnswer M H'.State H'.Choice} (hx : AnswersAlike (to h₀ h₀') F R (HR (k + 1) (k' + 1)) x y) :
    Goes to F R HR (k + 1) (k' + 1) (answered alg pc L dst fs cx ag (k + 1) p P d σ₀ h₀ x)
      (answered alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) (k' + 1) p P d τ₀ h₀' y) := by
  have before : Under F R HR (before alg pc L dst fs cx ag (k + 1) σ₀ h₀) (before alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) (k' + 1) τ₀ h₀') :=
    ⟨rfl, rfl, rfl, hR₀, hh₀⟩
  cases hx with
  | value hR hh => exact goOnWith_goes alg pc L dst fs cx ag (k + 1) (k' + 1) hR hh d _
  | @call a args σ τ s t hR hh =>
    simp only [answered]
    cases P.def? a with
    | none => stops_here hR hh
    | some df => cases df with
      | host => stops_here hR hh
      | proc q => exact started_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh q d (bindArgs_alike hs false q.params args hR)
  | stop hy => exact stop_goes fun both => by rw [hy both]; exact ⟨_, rfl, before, hk hh₀⟩
  | @choose f g hc =>
    refine .mk (fun _ h => by cases h) (fun c q h => ?_) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    simp only [answered, StepResult.needs.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, _, rfl, before, fun ch x hx => ?_⟩
    rcases hc ch x hx with ⟨h₁, h₂⟩ | ⟨v, σ, τ, s, t, h₁, h₂, hR, hh⟩
    · exact .inl ⟨by simp only [h₁], by simp only [h₂]⟩
    · refine .inr ⟨⟨.alg alg (pc + 1) (setLocal L d v) dst :: fs, cx, ag, σ, s, k + 1⟩,
        ⟨.alg alg (pc + 1) (setLocal (F.locals L) d (F.val v)) dst :: fs.map F.frame, cx.map F.addr, F.addr ag, τ, t, k' + 1⟩,
        by simp only [h₁], by simp only [h₂], ?_⟩
      exact ⟨by simp only [List.map_cons, Filling.frame, F.setLocal_locals], rfl, rfl, hR, hh⟩

theorem enter_goes (hs : Fills M F R) {P : Machine.Program} (plain : F.both = true → IsPlain P) (hH : HostGoes H H' to F R HR) (hk : GoesOn HR) (hR : R σ τ) (hh : HR k k' h h') (d : Nat)
    {σ₀ τ₀ : M.Store} (hR₀ : R σ₀ τ₀) (t : Target M) : Goes to F R HR (k + 1) (k' + 1) (Knowledge.enter alg pc L dst fs cx ag (k + 1) p P H h d σ₀ σ t)
      (Machine.enter alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) (k' + 1) p P H' h' d τ₀ τ (.ok (F.target t))) := by
  simp only [Knowledge.enter, Machine.enter, Filling.target]
  split
  · next q hq =>
    split
    · next hn =>
      have ha := bindArgs_alike hs t.lenient q.params t.args hR
      simp only [hq]
      have steps (x : Res M (List (Value M))) : Machine.asked alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' (k' + 1) p P q d x =
          started alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' (k' + 1) p q d x := by
        cases x with
        | ok vs σ => simp only [Machine.asked, Proc.known, hn]
        | fail => rfl
      rw [steps]
      exact started_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p (hk hh) q d ha
    · next hn => exact refused_here fun both => by rw [plain both _ _ hq] at hn; cases hn
  · next hq =>
    simp only [hq]
    exact answered_goes alg pc L dst fs cx ag k k' p hs hk d hR₀ hh (hH k k' hR hh)
  · next hq =>
    simp only [hq]
    exact here_goes alg pc L dst fs cx ag (k + 1) (k' + 1) hR (hk hh) _

theorem callWith_goes (hs : Fills M F R) (hF : F.Knows K) (plain : F.both = true → IsPlain E.prog) (hH : HostGoes H H' to F R HR) (hk : GoesOn HR) (hh : HR k k' h h') (d : Nat) (f : Callee)
    {σ₀ τ₀ : M.Store} (hR₀ : R σ₀ τ₀) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Goes to F R HR (k + 1) (k' + 1) (K.callWith alg pc L dst fs cx ag (k + 1) p E H h d f σ₀ x)
      (Machine.callWith alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) (k' + 1) p (F.env E) H' h' d f τ₀ y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p (hk hh) _ (fun _ _ => rfl) hy
  | ok hR =>
    rename_i vs σ τ
    simp only [Knowledge.callWith, Machine.callWith]
    split
    · next which hw =>
      rw [tooMuch_sound hs hF hR hw]
      exact refused_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p (hk hh) which d (callError_alike alg hs hF hR which)
    · next hw =>
      rw [tooMuch_sound hs hF hR hw]
      simp only
      split
      · next t ht =>
        rw [resolve_sound hs hF hR ht]
        exact enter_goes alg pc L dst fs cx ag k k' p hs plain hH hk hR hh d hR₀ t
      · next why ht =>
        refine stop_goes fun both => ?_
        rw [resolve_fails hs hF hR ht (by rw [← F.stops_stop why alg p]; exact both)]
        exact ⟨_, rfl, ⟨rfl, rfl, rfl, hR, hk hh⟩, hk hh⟩
    · next hw => exact refused_here fun both => by rw [hF.both both] at hw; exact tooMuch_nothing _ _ _ _ hw

/-! ### Contexts that go on -/

/-- The activations that wait in a context come on top of the run: the same ones, filled in. -/
theorem runContext_goes (hs : Fills M F R) (hR : R σ τ) (hh : HR k k' h h') {c : Ref} (alone : F.fixed c = false) (d : Nat) (above : Option (List (Frame M.toSorts))) :
    Goes to F R HR k k' (runContext alg pc L dst fs cx ag h k p c d σ above)
      (runContext alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p (F.addr c) d τ (above.map (List.map F.frame))) := by
  cases above with
  | none => stops_here hR hh
  | some above => exact next_goes ⟨by simp only [List.map_append, List.map_cons, Filling.frame], rfl, rfl, hs.setSuspended c [] hR alone, hh⟩

/-- spec 025 FR2: a generator goes on with unknowns as it does with the values in their place. Each function with a parameter has one, which binds its arguments (§8.6.3). -/
theorem resumeWith_goes (hs : Fills M F R) (hF : F.Knows K) (hh : HR k k' h h') (d : Nat) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y)
    (ha : ∀ vs σ, x = .ok vs σ → ∀ v, vs.head? = some v → K.changes v = true) :
    Goes to F R HR k k' (resumeWith alg pc L dst fs cx ag h k p d x) (resumeWith alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p d y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | @ok vs σ τ hR =>
    rcases vs with _ | ⟨c, _ | ⟨v, _ | ⟨_, _⟩⟩⟩
    · stops_here hR hh
    · cases c <;> stops_here hR hh
    · cases c with
      | record c =>
        have goes := runContext_goes (to := to) alg pc L dst fs cx ag k k' p hs hR hh (hF.may (ha _ _ rfl _ rfl)) d
        show Goes to F R HR k k' (match M.suspended σ c with
            | .resumed _ d' :: above => runContext alg pc L dst fs cx ag h k p c d σ (deliver above d' v)
            | .alg a pc' L' d' :: above => runContext alg pc L dst fs cx ag h k p c d σ (some (.alg a pc' L' d' :: above))
            | [] => runContext alg pc L dst fs cx ag h k p c d σ none)
          (match M.suspended τ (F.addr c) with
            | .resumed _ d' :: above => runContext alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p (F.addr c) d τ (deliver above d' (F.val v))
            | .alg a pc' L' d' :: above => runContext alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p (F.addr c) d τ (some (.alg a pc' L' d' :: above))
            | [] => runContext alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p (F.addr c) d τ none)
        rw [hs.suspended c hR]
        cases M.suspended σ c with
        | nil => exact goes none
        | cons f above => cases f with
          | alg a pc' L' d' => exact goes (some (.alg a pc' L' d' :: above))
          | resumed c' d' =>
            simp only [List.map_cons, Filling.frame]
            rw [deliver_eq]; exact goes _
      | _ => stops_here hR hh
    · cases c <;> stops_here hR hh

theorem isRunningContext_eq (hF : F.Knows K) (hc : K.topAlone cx = true) (c : Ref) : isRunningContext (cx.map F.addr) (F.addr c) = isRunningContext cx c := by
  cases cx with
  | nil => rfl
  | cons top _ => exact F.beq_addr (.inr (.inl (F.shared_of_fixed (topAlone_head hF hc))))

theorem split_eq : ∀ fs above : List (Frame M.toSorts),
    split (fs.map F.frame) (above.map F.frame) = (split fs above).map fun q => (q.1.map F.frame, F.addr q.2.1, q.2.2.1, q.2.2.2.map F.frame)
  | [], _ => rfl
  | .resumed c d :: fs, above => by simp only [List.map_cons, Filling.frame, split, Option.map_some, List.map_reverse]
  | .alg a pc L d :: fs, above => split_eq fs (.alg a pc L d :: above)

theorem suspendWith_goes (hs : Fills M F R) (hF : F.Knows K) (hc : K.topAlone cx = true) (hh : HR k k' h h') (d : Nat) {x y : Res M (List (Value M))}
    (hx : Alike F R (List.map F.val) x y) (ha : ∀ vs σ, x = .ok vs σ → ∀ v, vs.getLast? = some v → K.changes v = true) :
    Goes to F R HR k k' (suspendWith alg pc L dst fs cx ag h k p d x) (suspendWith alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p d y) := by
  cases hx with
  | fail hy => exact failed_goes alg pc L dst fs cx ag k k' p hh _ (fun _ _ => rfl) hy
  | @ok vs σ τ hR =>
    rcases vs with _ | ⟨caller, _ | ⟨v, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
    · stops_here hR hh
    · cases caller <;> stops_here hR hh
    · cases caller <;> stops_here hR hh
    · cases caller with
      | record caller => cases c with
        | record c =>
          have hsplit := split_eq (F := F) fs []
          simp only [List.map_nil] at hsplit
          have alone : F.fixed c = false := hF.may (ha _ _ rfl _ rfl)
          simp only [List.map_cons, List.map_nil, Filling.val, suspendWith, isRunningContext_eq cx hF hc, hsplit]
          cases isRunningContext cx caller with
          | false => stops_here hR hh
          | true => cases split fs [] with
            | none => stops_here hR hh
            | some q =>
              obtain ⟨above, c', d', below⟩ := q
              simp only [Option.map_some, F.beq_addr (a := c) (b := c') (.inr (.inl (F.shared_of_fixed alone)))]
              cases Nat.beq c c' with
              | false => stops_here hR hh
              | true => exact returnValue_goes d' below cx ag k k' (hs.setSuspended c (.resumed c d :: .alg alg (pc + 1) L dst :: above) hR alone) hh v
        | _ => stops_here hR hh
      | _ => stops_here hR hh
    · cases caller <;> first
        | stops_here hR hh
        | (cases c <;> stops_here hR hh)

/-! ### All of them -/

theorem exec_goes (hs : Fills M F R) (hF : F.Knows K) (plain : F.both = true → IsPlain E.prog) (hH : HostGoes H H' to F R HR) (hk : GoesOn HR) (hR : R σ τ) (h₀ : HR k k' h h') (i : Instr) :
    Goes to F R HR (k + 1) (k' + 1) (K.exec alg pc L dst fs cx ag (k + 1) p H h E σ i)
      (Machine.exec alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) (k' + 1) p H' h' (F.env E) τ i) := by
  have hh := hk h₀
  cases i with
  | eval d e => exact putIn_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh d (eval_alike hs hF e hR)
  | ret e => exact returned_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh (eval_alike hs hF e hR)
  | returnIfAbrupt d e => exact unwrapped_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh d (eval_alike hs hF e hR)
  | mustBeNormal d e => exact normalOnly_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh d (eval_alike hs hF e hR)
  | setField r f e =>
    obtain ⟨hx, ha⟩ := onlyAlone_alike (which := List.head?) hF (evalAll_alike (E := E) (L := L) hs hF [r, e] hR)
    obtain ⟨hx, ht⟩ := onlyTold_alike hF f hx
    exact putInField_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hs hF hh f hx (fun vs σ e => ha vs σ (ht vs σ e).1) fun vs σ e => (ht vs σ e).2
  | setElem l i e =>
    obtain ⟨hx, ha⟩ := onlyAlone_alike (which := List.head?) hF (evalAll_alike (E := E) (L := L) hs hF [l, i, e] hR)
    exact putInList_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hs hF hh hx ha
  | act a args => exact actOn_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hs hF hh (evalArgs_alike hs hF args hR)
  | call d f args => exact callWith_goes alg pc L dst fs cx ag k k' p hs hF plain hH hk h₀ d f hR (evalArgs_alike hs hF args hR)
  | jump skip => exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩
  | loop back => exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩
  | next x r skip =>
    simp only [Knowledge.exec, Machine.exec, F.local?_locals]
    exact nextOf_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hR hh x r skip _
  | nextSuch x r c skip => exact nextFound_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh skip (seekNext_alike hs hF c x r _ L hR)
  | first x r xs c skip => exact firstFound_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh skip (lookForFirst_alike hs hF x r xs c L hR)
  | search what d x xs c => exact searched_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh what d x (lookFor_alike hs hF what x xs c L hR)
  | branch t skip => exact branchOn_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh skip (test_alike hs hF t hR)
  | assert t => exact assertThat_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh (test_alike hs hF t hR)
  | resume d c v =>
    obtain ⟨hx, ha⟩ := onlyAlone_alike (which := List.head?) hF (evalAll_alike (E := E) (L := L) hs hF [c, v] hR)
    exact resumeWith_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hs hF hh d hx ha
  | suspend d r v c =>
    simp only [Knowledge.exec]
    split
    · next hc =>
      obtain ⟨hx, ha⟩ := onlyAlone_alike (which := List.getLast?) hF (evalAll_alike (E := E) (L := L) hs hF [r, v, c] hR)
      exact suspendWith_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hs hF hc hh d hx ha
    · next hc =>
      refine refused_here fun both => ?_
      rw [hF.both both, topAlone_nothing] at hc; cases hc
  | unsupported => stops_here hR hh

end

/-! ## The step of the machine -/

section
variable {H H' : HostOps M} {to : H.State → H'.State → H'.Choice → H.Choice → Prop} {HR : Nat → Nat → H.State → H'.State → Prop} {n n' : Nat}

theorem thrower_map (P : Machine.Program) : ∀ fs : List (Frame M.toSorts), thrower P (fs.map F.frame) = (thrower P fs).map fun q => (q.1.map F.frame, q.2)
  | [] => rfl
  | .resumed .. :: _ => rfl
  | .alg a pc L d :: fs => by
    simp only [List.map_cons, Filling.frame, thrower]
    cases P.def? a with
    | none => rfl
    | some df => cases df with
      | host => rfl
      | proc q =>
        simp only
        cases q.onLimit <;> first | rfl | exact thrower_map P fs

/-- The error that a program gets at a limit is the same one, filled in, in a store that goes with the other. When there is none, and that is known, there is none in the other run. -/
theorem limitError_goes (P : Machine.Program) (hs : Fills M F R) (hF : F.Knows K) (which : Name) {c : Config M H} {d : Config M H'} (hu : Under F R HR c d) :
    (∀ e σ fs at_, limitError P which c = some (e, σ, fs, at_) → ∃ τ, limitError P which d = some (F.val e, τ, fs.map F.frame, at_) ∧ R σ τ) ∧
      (limitError P which c = none → K.knowsLimit P c = true → limitError P which d = none) := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  obtain ⟨gs, dx, bg, τ, h', k'⟩ := d
  obtain ⟨hf, hc, ha, hR, hh⟩ := hu
  simp only at hf hc ha hR
  subst hf hc ha
  cases fs with
  | nil => exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ => rfl⟩
  | cons f fs => cases f with
    | resumed => exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ => rfl⟩
    | alg a pc L dst =>
      have same := thrower_map (F := F) P (.alg a pc L dst :: fs)
      unfold limitError Knowledge.knowsLimit
      simp only [List.map_cons, Filling.frame] at same ⊢
      rw [same]
      cases M.limits.error? which a with
      | none => exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ => rfl⟩
      | some error => cases thrower P (.alg a pc L dst :: fs) with
        | none => exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ => rfl⟩
        | some q =>
          obtain ⟨below, at_⟩ := q
          simp only [Option.map_some]
          cases he : Machine.Prim.newError ⟨P, below, cx, ag⟩ [.enum error] σ with
          | ok e ρ =>
            obtain ⟨τ₁, ht, hR₁⟩ := (newError_alike (E := ⟨P, below, cx, ag⟩) hs hF hR error).of_ok he
            refine ⟨fun e' ρ' gs d h => ?_, fun h => by cases h⟩
            cases h
            exact ⟨τ₁, by rw [show Machine.Prim.newError ⟨P, below.map F.frame, cx.map F.addr, F.addr ag⟩ [.enum error] τ = _ from ht]; rfl, hR₁⟩
          | fail why ρ =>
            refine ⟨fun _ _ _ _ h => (by cases h), fun _ hk => ?_⟩
            obtain ⟨_, _, ht⟩ := newError_fails (E := ⟨P, below, cx, ag⟩) hs hF hR hk he
            rw [show Machine.Prim.newError ⟨P, below.map F.frame, cx.map F.addr, F.addr ag⟩ [.enum error] τ = _ from ht]

/-- What a program sees of a limit is the same in both runs. -/
theorem Goes.seen {P : Machine.Program} (hs : Fills M F R) (hF : F.Knows K) {x : StepResult M H} {y : StepResult M H'} (hg : Goes to F R HR n n' x y) :
    Goes to F R HR n n' (K.seenByProgram P n x) (seenByProgram P n' y) := by
  cases x with
  | next c => obtain ⟨d, rfl, hu⟩ := hg.next c rfl; exact next_goes hu
  | done v c => obtain ⟨d, rfl, hu⟩ := hg.done v c rfl; exact done_goes hu
  | needs c f =>
    obtain ⟨d, g, rfl, hu, hc⟩ := hg.needs c f rfl
    exact .mk (fun _ h => by cases h) (fun _ _ h => by cases h; exact ⟨d, g, rfl, hu, hc⟩) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  | stop why c =>
    have other (hw : stopsAtLimit why = false) : Goes to F R HR n n' (.stop why c) (seenByProgram P n' y) := stop_goes fun both => by
      obtain ⟨d, rfl, hu, hh⟩ := hg.stop why c rfl both
      refine ⟨d, ?_, hu, hh⟩
      cases why <;> first | rfl | cases hw
    cases why with
    | limit which =>
      obtain ⟨d, rfl, hu, hh⟩ := hg.stop _ c rfl rfl
      obtain ⟨error, none_⟩ := limitError_goes P hs hF which hu
      simp only [Knowledge.seenByProgram, seenByProgram]
      cases he : limitError P which c with
      | some q =>
        obtain ⟨e, σ, fs, at_⟩ := q
        obtain ⟨τ, ht, hR⟩ := error e σ fs at_ he
        rw [ht]
        simp only [hu.context, hu.agent]
        exact returnValue_goes at_ fs c.context c.agent n n' hR hh e
      | none =>
        simp only
        split
        · next hk => rw [none_ he hk]; exact stop_goes fun _ => ⟨d, rfl, hu, hh⟩
        · next hk =>
          refine refused_here fun both => ?_
          rw [hF.both both] at hk
          unfold Knowledge.knowsLimit at hk
          split at hk
          · rw [knowsIntrinsics_nothing] at hk; cases hk
          · cases hk
    | _ => exact other rfl

/-- spec 025 FR2: where a step with unknowns goes on, ends or asks, the machine does so alike from every configuration that has values in their place, wherever its
cells are. Where it stops at a limit, the machine stops there, too. Without unknowns, it stops wherever this one does, for the same reason. -/
theorem step_goes (P : Machine.Program) (hs : Fills M F R) (hF : F.Knows K) (hH : HostGoes H H' to F R HR) (hk : GoesOn HR) {c : Config M H} {d : Config M H'}
    (hu : Under F R HR c d) (plain : F.both = true → IsPlain P) : Goes to F R HR (c.steps + 1) (d.steps + 1) (K.step P H c) (Machine.step P H' d) := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  obtain ⟨gs, dx, bg, τ, h', k'⟩ := d
  obtain ⟨hf, hc, ha, hR, hh⟩ := hu
  simp only at hf hc ha hR hh
  subst hf hc ha
  rcases fs with _ | ⟨f, fs⟩
  · exact stop_goes fun _ => ⟨_, rfl, ⟨rfl, rfl, rfl, hR, hh⟩, hk hh⟩
  · cases f with
    | resumed => exact stop_goes fun _ => ⟨_, rfl, ⟨rfl, rfl, rfl, hR, hh⟩, hk hh⟩
    | alg alg pc L dst =>
      simp only [Knowledge.step]
      show Goes to F R HR _ _ _ (runLine P H' alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) τ h' k' (fetch P alg pc))
      split
      · next p i hl => rw [hl]; exact (exec_goes alg pc L dst fs cx ag k k' p hs hF plain hH hk hR hh i).seen hs hF
      · next hl => rw [hl]; exact stop_goes fun _ => ⟨_, rfl, ⟨rfl, rfl, rfl, hR, hh⟩, hk hh⟩

end

end Facts
