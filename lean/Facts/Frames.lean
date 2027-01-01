import Facts.Evaluate

/-!
# Calls and returns

What a call runs and with which arguments, and where a result goes (spec 020 FR2).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M} {L : Locals M}

/-! ## Results and new activations -/

theorem deliver_eq (v : Value M) : ∀ (fs : List (Frame M.toSorts)) (d : Nat),
    deliver (fs.map F.frame) d (F.val v) = (deliver fs d v).map (List.map F.frame)
  | [], _ => rfl
  | .alg id pc L e :: fs, d => by simp only [List.map_cons, Filling.frame, deliver, F.setLocal_locals, Option.map_some]
  | .resumed c e :: fs, _ => deliver_eq v fs e

theorem pad_eq : ∀ (vs : List (Value M)) (n : Nat), initialLocals.pad (vs.map F.val) n = (initialLocals.pad vs n).map F.val
  | [], n => by
    show List.replicate n .absent = (List.replicate n .absent).map F.val
    rw [List.map_replicate]; rfl
  | v :: vs, n => by
    show F.val v :: initialLocals.pad (vs.map F.val) (n - 1) = F.val v :: (initialLocals.pad vs (n - 1)).map F.val
    rw [pad_eq vs (n - 1)]

theorem initialLocals_eq (vs : List (Value M)) (n : Nat) : initialLocals (vs.map F.val) n = F.locals (initialLocals vs n) := congrArg Array.mk (pad_eq vs n)

theorem bindArgs_alike (h : Fills M F R) (lenient : Bool) : ∀ (ps : List ParamMode) (vs : List (Value M)) {σ τ : M.Store}, R σ τ →
    Alike F R (List.map F.val) (bindArgs lenient ps vs σ) (bindArgs lenient ps (vs.map F.val) τ)
  | [], [], _, _, hR => by simp only [bindArgs, List.map_nil]; exact Alike.ok (a := []) hR
  | [], v :: vs, _, _, hR => by
    cases lenient with
    | true => simp only [bindArgs, List.map_cons]; exact Alike.ok (a := []) hR
    | false => simp only [bindArgs, List.map_cons]; exact .fail
  | .rest :: ps, vs, σ, τ, hR => by
    have hl := newList_alike h hR (vs.take (vs.length - ps.length))
    simp only [bindArgs, List.length_map, ← List.map_take, ← List.map_drop]
    revert hl
    generalize Prim.newList (vs.take (vs.length - ps.length)) σ = x, Prim.newList ((vs.take (vs.length - ps.length)).map F.val) τ = y
    intro hl
    cases hl with
    | ok hR => exact prependTo_alike (bindArgs_alike h lenient ps _ hR)
    | fail => exact .fail
  | .required :: ps, [], _, _, hR => by
    cases lenient with
    | true => simp only [bindArgs, List.map_nil]; exact prependTo_alike (v := .undefined) (bindArgs_alike h true ps [] hR)
    | false => simp only [bindArgs, List.map_nil]; exact .fail
  | .optional :: ps, [], _, _, hR => by simp only [bindArgs, List.map_nil]; exact prependTo_alike (v := .absent) (bindArgs_alike h lenient ps [] hR)
  | .required :: ps, v :: vs, _, _, hR => by simp only [bindArgs, List.map_cons]; exact prependTo_alike (bindArgs_alike h lenient ps vs hR)
  | .optional :: ps, v :: vs, _, _, hR => by simp only [bindArgs, List.map_cons]; exact prependTo_alike (bindArgs_alike h lenient ps vs hR)

/-- A function of the language takes any number of arguments (§10.3.3), and where they are as many as its parameters that makes no difference. -/
theorem bindArgs_lenient (lenient : Bool) {τ : M.Store} : ∀ {ps : List ParamMode} {vs ws : List (Value M)} {σ : M.Store},
    bindArgs false ps vs σ = .ok ws τ → bindArgs lenient ps vs σ = .ok ws τ := by
  have prepended {v : Value M} {x y : Res M (List (Value M))} {ws : List (Value M)} (h : prependTo v x = .ok ws τ) (hx : ∀ {ws}, x = .ok ws τ → y = .ok ws τ) :
      prependTo v y = .ok ws τ := by
    cases x with
    | fail => cases h
    | ok us σ => cases h; rw [hx rfl]; rfl
  intro ps
  induction ps with
  | nil =>
    intro vs ws σ h
    cases vs with
    | nil => exact h
    | cons => cases h
  | cons p ps ih =>
    intro vs ws σ h
    cases p <;> cases vs <;> unfold bindArgs at h ⊢ <;> first
      | (cases h; done)
      | exact prepended h ih
      | (split at h
         · next e => simp only [e]; exact prepended h ih
         · cases h)

/-! ## Limits -/

/-- Whether it is known how many execution contexts there are, where the one on top says so (`Act.depth?`). -/
def Knowledge.clearDepth (K : Knowledge M.toSorts) (σ : M.Store) : List Ref → Bool
  | [] => true
  | c :: _ => K.clear (M.field σ c n%"depth")

theorem depth?_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {cx : List Ref} (hd : K.clearDepth σ cx = true) : Act.depth? τ (cx.map F.addr) = Act.depth? σ cx := by
  cases cx with
  | nil => rfl
  | cons c cs =>
    simp only [Knowledge.clearDepth] at hd
    simp only [notSecret, List.map_cons, Act.depth?, h.said c _ hR]
    revert hd
    generalize M.field σ c n%"depth" = v
    intro hd
    cases v with
    | sym r => rw [hF.sym (hF.clear_sym hd)]
    | real x => rw [hF.real (hF.clear_real hd)]
    | _ => rfl

/-- What `tooMuch` looks at in an argument: how many elements it has, when it is a List. -/
def listLength? (σ : M.Store) : Value M → Option Nat
  | .list l => some (M.length σ l)
  | _ => none

theorem listLength?_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {v : Value M} (hk : K.isHidden v = false) : listLength? τ (F.val v) = listLength? σ v := by
  cases v with
  | list l => exact congrArg some (h.length l hR)
  | sym r => by_unknown
  | real x => by_real (hF.hides hk)
  | _ => rfl

/-- `tooMuch`, by the lengths alone. -/
def tooMuchOf (σ : M.Store) (call construct full : Bool) (vs : List (Value M)) : Option Name :=
  match call, construct, full with
  | false, false, _ => none
  | _, _, true => some n%"call depth"
  | true, false, false => match vs with
    | [_, _, l] => match listLength? σ l with
      | some n => match Nat.blt M.limits.arguments n with | true => some n%"arguments" | false => none
      | none => none
    | _ => none
  | false, true, false => match vs with
    | [_, l, _] => match listLength? σ l with
      | some n => match Nat.blt M.limits.arguments n with | true => some n%"arguments" | false => none
      | none => none
    | _ => none
  | true, true, false => match vs with
    | [_, _, l] => match listLength? σ l with
      | some n => match Nat.blt M.limits.arguments n with | true => some n%"arguments" | false => none
      | none => none
    | _ => none

theorem tooMuch_of (σ : M.Store) (cx : List Ref) (m : Name) (vs : List (Value M)) : tooMuch σ cx (.internalMethod m) vs =
    tooMuchOf σ (Nat.beq m n%"Call") (Nat.beq m n%"Construct") (Nat.ble M.limits.callDepth (Act.contextDepth σ cx)) vs := by
  simp only [tooMuch]
  generalize Nat.beq m n%"Call" = a, Nat.beq m n%"Construct" = b, Nat.ble M.limits.callDepth (Act.contextDepth σ cx) = c
  rcases vs with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩⟩ <;> cases a <;> cases b <;> cases c <;> first
    | rfl
    | (cases v <;> rfl)
    | (cases w <;> rfl)
    | (cases v <;> cases w <;> rfl)

/-- What a call is refused for, if for anything, when that is known: for some calls it depends on how many there are already, and on how many arguments there are. -/
def Knowledge.tooMuch (K : Knowledge M.toSorts) (σ : M.Store) (cx : List Ref) (f : Callee) (vs : List (Value M)) : Option (Option Name) :=
  match f with
  | .internalMethod _ => match K.clearDepth σ cx && !vs.any K.isHidden with
    | true => some (Machine.tooMuch σ cx f vs)
    | false => none
  | _ => some (Machine.tooMuch σ cx f vs)

theorem contextDepth_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {cx : List Ref} (hd : K.clearDepth σ cx = true) :
    Act.contextDepth τ (cx.map F.addr) = Act.contextDepth σ cx := by
  unfold Act.contextDepth
  rw [depth?_eq h hF hR hd, List.length_map]

theorem tooMuch_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {cx : List Ref} {f : Callee} {vs : List (Value M)} {which : Option Name}
    (hw : K.tooMuch σ cx f vs = some which) : Machine.tooMuch τ (cx.map F.addr) f (vs.map F.val) = which := by
  cases f <;> try exact Option.some.inj hw
  rename_i m
  simp only [Knowledge.tooMuch] at hw
  split at hw <;> cases hw
  next hd =>
  obtain ⟨hd, seen⟩ := Bool.and_eq_true_iff.1 hd
  rw [Bool.not_eq_true'] at seen
  have hd := contextDepth_eq h hF hR hd
  have length (v : Value M) (hv : v ∈ vs) : listLength? τ (F.val v) = listLength? σ v := listLength?_eq h hF hR (Bool.not_eq_true _ ▸ List.any_eq_false.1 seen v hv)
  clear seen
  rw [tooMuch_of, tooMuch_of, hd]
  generalize Nat.beq m n%"Call" = a, Nat.beq m n%"Construct" = b, Nat.ble M.limits.callDepth (Act.contextDepth σ cx) = c
  rcases vs with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩⟩ <;> cases a <;> cases b <;> cases c <;> first
    | rfl
    | (simp only [List.map_cons, List.map_nil, tooMuchOf, length v (.tail _ (.head _))]; done)
    | (simp only [List.map_cons, List.map_nil, tooMuchOf, length w (.tail _ (.tail _ (.head _)))]; done)

/-- "a newly created" error (§5.2.4.2). -/
theorem newError_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (c : Name) :
    Alike F R F.val (Machine.Prim.newError E [.enum c] σ) (Machine.Prim.newError (F.env E) [.enum c] τ) := Prims.newError h hF hR [.enum c] rfl

/-- There is no new error in both runs when the realm has no such intrinsic, and that is known. -/
theorem newError_fails (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {c : Name} (hk : K.knowsIntrinsics E σ = true) {why : Fault} {ρ : M.Store}
    (he : Machine.Prim.newError E [.enum c] σ = .fail why ρ) : ∃ why' ρ', Machine.Prim.newError (F.env E) [.enum c] τ = .fail why' ρ' := by
  unfold Machine.Prim.newError at he ⊢
  simp only at he ⊢
  rw [intrinsic_eq h hF hR hk _ (F.hidden_plain (prototype_said c))]
  cases hi : Prim.intrinsic E (c * 2 ^ 80 + n%".prototype") σ with
  | none => exact ⟨_, _, rfl⟩
  | some => rw [hi] at he; cases he

/-! ## What a call runs -/

/-- Whether the store says which algorithm an internal method is, and everything of a text. -/
def Knowledge.tellsCallee (K : Knowledge M.toSorts) (f : Callee) (vs : List (Value M)) : Bool :=
  match f, vs with
  | .internalMethod m, .obj r :: _ => K.tellsOf r m
  | .sdo _, .node t _ :: _ => !K.hides t
  | _, _ => true

theorem tellsCallee_nothing (f : Callee) (vs : List (Value M)) : (Knowledge.nothing : Knowledge M.toSorts).tellsCallee f vs = true := by unfold Knowledge.tellsCallee; split <;> rfl

/-- The algorithm and its arguments, the unknowns filled in. -/
def Filling.target (F : Filling M.toSorts) (t : Target M) : Target M := ⟨t.alg, t.args.map F.val, t.lenient⟩

/-- What a call runs (`Machine.resolve`), when it isn't hidden that other steps are in the place of those of the rule for a Parse Node, and the store says which algorithm an internal method is. -/
def Knowledge.resolve (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (f : Callee) (vs : List (Value M)) : Except Fault (Target M) :=
  match K.tellsCallee f vs with
  | true => match Machine.resolve E σ f vs with
    | .ok t => match f, t.args with
      | .sdo op, .node tree n :: _ => match Nat.beq op n%"Evaluation" && K.isHidden (M.field σ tree (evaluationOf n)) with
        | true => .error unknownFault
        | false => .ok t
      | _, _ => .ok t
    | .error why => .error why
  | false => .error unknownFault

theorem ruleTarget_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {op : Name} {t : Ref} {args : List (Value M)} {r : Rule} {n : ParseNode} (hn : F.secret t = false)
    (hs : ∀ tree n' more, (ruleTarget σ op t args r n).args = .node tree n' :: more → (Nat.beq op n%"Evaluation" && K.isHidden (M.field σ tree (evaluationOf n'))) = false) :
    ruleTarget τ op (F.addr t) (args.map F.val) r n = F.target (ruleTarget σ op t args r n) := by
  have hk : (⟨r.proc, .node (F.addr t) n :: kidArgs (F.addr t) n.kids r.kids ++ args.map F.val, false⟩ : Target M) =
      F.target ⟨r.proc, .node t n :: kidArgs t n.kids r.kids ++ args, false⟩ := by
    simp only [Filling.target, List.map_append, List.map_cons, Filling.val, kidArgs_eq]
  unfold ruleTarget at hs ⊢
  split
  · next ho =>
    simp only [ho] at hs
    rw [h.field t _ hR (F.hidden_none hn _)]
    cases hv : M.field σ t (evaluationOf n) with
    | closure a vs => simp only [Filling.val, F.vals_eq, Filling.target]
    | sym s => obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang s; rw [e]; cases w <;> first | (cases hw; done) | exact hk
    | real x =>
      rw [hv] at hs
      have seen := hs t n _ rfl
      rw [hv, Bool.true_and] at seen
      rcases hF.real_cases seen with e | ⟨_, e⟩ <;> rw [e] <;> exact hk
    | _ => exact hk
  · exact hk

theorem tooMuch_nothing (σ : M.Store) (cx : List Ref) (f : Callee) (vs : List (Value M)) : (Knowledge.nothing : Knowledge M.toSorts).tooMuch σ cx f vs ≠ none := by
  have depth : (Knowledge.nothing : Knowledge M.toSorts).clearDepth σ cx = true := by
    unfold Knowledge.clearDepth
    split <;> first | exact clear_none _ | rfl
  have seen : vs.any (Knowledge.nothing : Knowledge M.toSorts).isHidden = false := List.any_eq_false.2 fun v _ => by rw [isHidden_none]; exact Bool.false_ne_true
  unfold Knowledge.tooMuch
  rw [depth, seen]
  split <;> exact Option.some_ne_none _

theorem behaviourArgs_eq (P : Machine.Program) (a : AlgId) (this newTarget : Value M) (args : List (Value M)) :
    behaviourArgs P a (F.val this) (F.val newTarget) (args.map F.val) = (behaviourArgs P a this newTarget args).map F.val := by
  unfold behaviourArgs
  split <;> rfl

/-- Where nothing is unknown, a call runs nothing in both runs or in none, for the same reason. What it runs is nothing that is too much for an implementation. -/
theorem resolve_fails (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {f : Callee} {vs : List (Value M)} {why : Fault} (ht : K.resolve E σ f vs = .error why) (fails : F.fails why = true) :
    Machine.resolve (F.env E) τ f (vs.map F.val) = .error why := by
  unfold Knowledge.resolve at ht
  split at ht
  case h_2 no => cases ht; rw [hF.both (Filling.both_of rfl fails), tellsCallee_nothing] at no; cases no
  next said =>
  clear said
  split at ht
  · split at ht
    · split at ht <;> cases ht
      next hidden => rw [hF.both fails, isHidden_none, Bool.and_false] at hidden; cases hidden
    · cases ht
  · next hr =>
    cases ht
    have is : isLimit why = false := by
      unfold Machine.resolve at hr
      split at hr <;> first
        | (cases hr; done)
        | (cases hr; rfl)
        | (split at hr <;> first
          | (cases hr; done)
          | (cases hr; rfl)
          | (split at hr <;> first
            | (cases hr; done)
            | (cases hr; rfl)))
    have both := Filling.both_of is fails
    clear fails is
    unfold Machine.resolve at hr
    split at hr
    · cases hr
    · next m r args =>
      show (match M.kind τ (F.addr r) with | some k => (match schemaMethod E.prog m 8 k with | some a => _ | none => _) | none => _ : Except Fault (Target M)) = _
      rw [h.kind r hR]
      split at hr
      · next k hk =>
        rw [hk]
        split at hr <;> cases hr
        next hs => simp only [hs]
      · next hk => cases hr; rw [hk]
    · next m r args =>
      show (match internalMethodOf (F.env E) τ (F.addr r) m with | .alg a => _ | .closure a caps => _ | _ => _ : Except Fault (Target M)) = _
      rw [internalMethodOf_eq h hR r m (F.both_hidden both r m)]
      split at hr <;> cases hr
      next ha hc =>
      cases hv : internalMethodOf E σ r m with
      | alg a => exact absurd hv (ha a)
      | closure a caps => exact absurd hv (hc a caps)
      | sym r => rw [F.both_sym both]
      | real x => rw [F.both_real both]
      | _ => rfl
    · split at hr <;> cases hr
      apply Except.failsWith_eq
      show_failure
    · cases hr
    · next op t n args =>
      show (match E.prog.sdos.find? op with | some table => (match findRule table n with | some (r, n) => _ | none => _) | none => _ : Except Fault (Target M)) = _
      split at hr
      · next table ht =>
        rw [ht]
        split at hr <;> cases hr
        next hn => simp only [hn]
      · next ht => cases hr; rw [ht]
    · split at hr <;> cases hr
      apply Except.failsWith_eq
      show_failure
    · cases hr
      apply Except.failsWith_eq
      show_failure

/-- What a call runs, if it is known, is what it runs with any values in the place of the unknowns. -/
theorem resolve_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {f : Callee} {vs : List (Value M)} {t : Target M} (ht : K.resolve E σ f vs = .ok t) :
    Machine.resolve (F.env E) τ f (vs.map F.val) = .ok (F.target t) := by
  have said : K.tellsCallee f vs = true := by
    unfold Knowledge.resolve at ht
    split at ht
    · assumption
    · cases ht
  have known : Machine.resolve E σ f vs = .ok t ∧ ∀ op tree n more, f = .sdo op → t.args = .node tree n :: more →
      (Nat.beq op n%"Evaluation" && K.isHidden (M.field σ tree (evaluationOf n))) = false := by
    unfold Knowledge.resolve at ht
    rw [said] at ht
    simp only at ht
    split at ht
    case h_2 => cases ht
    next t' ht' =>
    split at ht
    · next hv =>
      split at ht <;> cases ht
      next seen => exact ⟨ht', fun op tree n more hf ha => by cases hf; rw [hv] at ha; cases ha; exact seen⟩
    · next hv => cases ht; exact ⟨ht', fun op tree n more hf ha => absurd ha (hv op tree n more hf)⟩
  clear ht
  obtain ⟨ht, seen⟩ := known
  unfold Machine.resolve at ht
  split at ht
  · cases ht; rfl
  · next m r args =>
    split at ht
    · next k hk =>
      split at ht
      · next a ha =>
        cases ht
        show (match M.kind τ (F.addr r) with | some k => _ | none => _) = _
        rw [h.kind r hR, hk]
        show (match schemaMethod E.prog m 8 k with | some a => _ | none => _) = _
        rw [ha]; rfl
      · cases ht
    · cases ht
  · next m r args =>
    show (match internalMethodOf (F.env E) τ (F.addr r) m with | .alg a => _ | .closure a caps => _ | _ => _) = _
    rw [internalMethodOf_eq h hR r m (hF.tellsOf said)]
    split at ht
    · next a ha => cases ht; rw [ha]; rfl
    · next a caps ha =>
      cases ht; rw [ha]
      simp only [Filling.val, F.vals_eq, Filling.target, List.map_append, List.map_cons]
    · cases ht
  · next a caps args =>
    split at ht
    · cases ht
    · next hb =>
      cases ht
      show (match isBehaviour E.prog a with | true => _ | false => _) = _
      rw [hb]
      simp only [F.vals_eq, Filling.target, List.map_append]
  · cases ht; rfl
  · next op t n args =>
    split at ht
    · next table hs =>
      split at ht
      · next r n' hr =>
        cases ht
        show (match E.prog.sdos.find? op with | some table => _ | none => _) = _
        rw [hs]
        simp only [hr]
        have hn : F.secret _ = false := hF.hidesNot (by simpa only [Knowledge.tellsCallee, Bool.not_eq_true'] using said)
        exact congrArg Except.ok (ruleTarget_eq h hF hR hn fun tree n more ha => seen op tree n more rfl ha)
      · cases ht
    · cases ht
  · next f this l newTarget =>
    show (match M.field τ (F.addr f) n%"Behaviour" with | .alg a => _ | .closure a caps => _ | _ => _) = _
    rw [h.plain f _ hR]
    split at ht
    · next a ha =>
      cases ht; rw [ha]
      simp only [Filling.val, h.elems l hR, Filling.target, List.map_cons]
    · next a caps ha =>
      cases ht; rw [ha]
      simp only [Filling.val, F.vals_eq, h.elems l hR, Filling.target, List.map_append]
      rw [← behaviourArgs_eq]; rfl
    · cases ht
  · cases ht

end Facts
