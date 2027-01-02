import Facts.Pages.AnswerLoop
import Facts.Renamed

/-!
# Behind a loop

When a loop is over, the run goes on from the beginning of its last round. What its rounds changed has the value of `Op.rounds` then, for the values that the loop began with. Another script with
the same loop gets the same operation, so both have the same values there. Where such a value has a name already, this name stands in its place (spec 028 DEC-5).

`Loop.behind` gives the states in which a run can be there, and what is known. `Loop.behind_sound` says that the real run is in one of them.
-/

namespace Facts.Answers

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

section
variable {p : EcmaEngine.Profile}

/-! ## The check -/

/-- Where the run goes on behind a loop, and what is known there. -/
structure Behind where
  known : Knowledge sorts
  /-- the next free number -/
  next : Nat
  state : Small
  /-- what is so of the values of the last round -/
  facts : List (Linear sorts)
  /-- what the last round does: with the values that it reads it leaves the loop -/
  round : Round
  values : List (Val sorts)

/-- What a loop is computed of: what the rounds change, as it is where the loop begins, and what they read and never change. -/
def Loop.args (l : Loop) : List (Val sorts) := l.first.values.take l.reads ++ l.fixed

/-- The unknowns of the round that have a name already, since the same loop was there before. -/
def Loop.named (l : Loop) (K : Knowledge sorts) (us : List (Nat × Shape)) (round : Round) : List ((Nat × Shape) × Val sorts) :=
  (us.take l.reads).zipIdx.filterMap fun u => (K.make (.rounds round l.reads u.2) l.args).map fun v => (u.1, v)

/-- Those names in the places of the unknowns. -/
def Loop.toNames (l : Loop) (K : Knowledge sorts) (us : List (Nat × Shape)) (round : Round) : Filling sorts :=
  let named := l.named K us round
  newNames (named.map (·.1)) (named.map (·.2))

/-- What is known with the values that a loop gives. -/
def withLoop (K : Knowledge sorts) (round : Round) (reads : Nat) (args names : List (Val sorts)) : Knowledge sorts := { K with
  make := fun op vs => match op with
    | .rounds r n i => match decide (n = reads ∧ vs = args ∧ r = round), names[i]? with
      | true, some v => some v
      | _, _ => K.make op vs
    | op => K.make op vs
  origin := fun r => match names.findIdx? fun v => decide (v = .sym r) || decide (v = mark r) with
    | some i => match K.origin r with
      | some o => some o
      | none => some (.rounds round reads i, args)
    | none => K.origin r }

/-- A sum with other names. -/
def sumUnder (T : Filling sorts) (l : Linear sorts) : Linear sorts := { l with terms := l.terms.map fun t => (t.1, T.val t.2) }

/-- Whether a state is another one with other names. -/
def Small.isRenamed (b : Small) (T : Filling sorts) (s : Small) : Bool :=
  Nat.beq b.store.size s.store.size && changed s.store b.store (fun r => atFits T r (s.store.cell? r) (b.store.cell? r)) && decide (b.frames = s.frames.map T.frame)

/-- One of these states, when the values are in these places. -/
def Loop.place (l : Loop) (a : Small) (T : Filling sorts) (L : Knowledge sorts) (next : Nat) (round : Round) (names : List (Val sorts)) (values : List (Spot × Val sorts)) : Behind where
  known := L
  next
  state := a.placed (values.map fun v => (v.1, T.val v.2))
  facts := l.facts.map (sumUnder T)
  round
  values := names ++ l.fixed

/-- Each state with a leaf that leaves the loop, and where the run is behind it. -/
def Loop.places (l : Loop) (a : Small) (T : Filling sorts) (L : Knowledge sorts) (next : Nat) (round : Round) (names : List (Val sorts)) : List (List (Spot × Val sorts) × Behind) :=
  (l.states.zip l.rounds).filterMap fun s => match s.2.leaves with
    | true => some (s.1, l.place a T L next round names s.1)
    | false => none

/-- The states in which a run can be behind the loop: one for each of the loop's states with a leaf that leaves it, in their order. It is `none` when something isn't right. -/
def Loop.behind (p : EcmaEngine.Profile) (P : Machine.Program) (l : Loop) (a : Small) (K : Knowledge sorts) (k : Nat) (facts : List (Linear sorts)) : Option (List Behind) :=
  match Nat.ble a.store.size firstUnknown && l.fits p a K k facts && (Knowledge.shapesOf (M := Page.M p) K l.args).isSome, l.round? p P a K k with
  | true, some round =>
    let us := numbered k l.shapes
    let T := l.toNames K us round
    let names := ((us.take l.reads).map standsAt).map T.val
    let L := withLoop (l.known p K k) round l.reads l.args names
    let places := l.places a T L (k + l.shapes.length) round names
    match places.all fun x => x.2.state.isRenamed T (a.placed x.1) && x.2.state.whole (p := p) L a.store with
    | true => some (places.map (·.2))
    | false => none
  | _, _ => none

/-! ## What the names say -/

variable {P : Machine.Program} {K : Knowledge sorts} {k : Nat} {a : Small} {F F₁ : Filling sorts} {l : Loop} {facts : List (Linear sorts)} {round : Round} {us : List (Nat × Shape)}
  {d : Config (Page.M p) (hostOps (Page.M p))}

theorem valueAt_pairs {m : Bool} {r : Nat} {v : Val sorts} : ∀ {xs : List ((Nat × Shape) × Val sorts)}, Given.valueAt m r (xs.map (·.1)) (xs.map (·.2)) = some v →
    ∃ x ∈ xs, x.1.1 = r ∧ x.1.2.isMarked = m ∧ x.2 = v
  | [], h => by cases h
  | x :: xs, h => by
    unfold Given.valueAt at h
    simp only [List.map_cons] at h
    split at h
    · next e =>
      cases h
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at e
      exact ⟨x, List.mem_cons_self, e.1, e.2, rfl⟩
    · obtain ⟨y, hy, h⟩ := valueAt_pairs (xs := xs) h
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem named_mem {x : (Nat × Shape) × Val sorts} (h : x ∈ l.named K us round) : ∃ i, us[i]? = some x.1 ∧ i < l.reads ∧ K.make (.rounds round l.reads i) l.args = some x.2 := by
  obtain ⟨⟨u, i⟩, hu, h⟩ := List.mem_filterMap.1 h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
  have hi := List.mem_zipIdx_iff_getElem?.1 hu
  rw [List.getElem?_take] at hi
  split at hi
  · next lt => exact ⟨i, hi, lt, hv⟩
  · cases hi

/-- The old and the new names stand for the same values, in the last round. -/
theorem toNames_same (hF : Filling.Knows (M := Page.M p) F K) (closed : Knowledge.Closed (M := Page.M p) K) (hF₁ : Filling.Knows (M := Page.M p) F₁ (Knowledge.opening (M := Page.M p) K us)) (old : Old K F F₁)
    (settled : ((us.take l.reads).map standsAt).all (Knowledge.settled (M := Page.M p) (Knowledge.opening (M := Page.M p) K us)) = true)
    (gives : ∀ (j : Nat) (u : Nat × Shape), us[j]? = some u → j < l.reads → Op.value (M := Page.M p) (.rounds round l.reads j) (l.args.map F.val) = some (F₁.val (standsAt u))) :
    SameNames F₁ ((l.named K us round).map (·.1)) ((l.named K us round).map (·.2)) := by
  have one {x : (Nat × Shape) × Val sorts} (hx : x ∈ l.named K us round) : F₁.val x.2 = F₁.val (standsAt x.1) ∧ Knowledge.settled (M := Page.M p) (Knowledge.opening (M := Page.M p) K us) (standsAt x.1) = true := by
    obtain ⟨i, hi, lt, hm⟩ := named_mem hx
    have e : F.val x.2 = F₁.val (standsAt x.1) := hF.made _ _ _ _ hm (gives i _ hi lt)
    have same : F₁.val x.2 = F.val x.2 := shapeOf_val (M := Page.M p) (F := F₁) (G := F) old.unknown (fun r hr => by rw [old.unknown r hr]; exact hF.unknown_ne r hr) old.marks (closed _ _ _ hm).2
    refine ⟨same.trans e, List.all_eq_true.1 settled _ (List.mem_map_of_mem (List.mem_of_getElem? (i := i) ?_))⟩
    rw [List.getElem?_take, ite_eq_left lt]; exact hi
  refine ⟨fun r v h => ?_, fun r v h => ?_⟩
  · obtain ⟨x, hx, rfl, hm, rfl⟩ := valueAt_pairs h
    rw [(one hx).1]; unfold standsAt; rw [hm]
  · obtain ⟨x, hx, rfl, hm, rfl⟩ := valueAt_pairs h
    have e : standsAt (S := sorts) x.1 = mark x.1.1 := by unfold standsAt; rw [hm]
    obtain ⟨val, known⟩ := one hx
    rw [e] at val
    refine ⟨val, ?_⟩
    have known : Knowledge.settled (M := Page.M p) (Knowledge.opening (M := Page.M p) K us) (mark x.1.1) = true := e ▸ known
    have known : ((Knowledge.opening (M := Page.M p) K us).marks x.1.1).isKnown = true := known
    have said := hF₁.marks x.1.1
    cases hk : (Knowledge.opening (M := Page.M p) K us).marks x.1.1 with
    | integer a b => rw [hk] at said; obtain ⟨n, hn, _⟩ := said; rw [hn]; exact nofun
    | _ => rw [hk] at known; cases known

/-- What is known with the loop's values is so. -/
theorem withLoop_knows {L : Knowledge sorts} {reads : Nat} {args names : List (Val sorts)} (hF : Filling.Knows (M := Page.M p) F₁ L) (nb : F₁.both = false) (closed : Knowledge.Closed (M := Page.M p) L)
    (known : (Knowledge.shapesOf (M := Page.M p) L args).isSome = true) (settled : ∀ v ∈ names, Knowledge.settled (M := Page.M p) L v = true)
    (gives : ∀ (i : Nat) (v : Val sorts), names[i]? = some v → Op.value (M := Page.M p) (.rounds round reads i) (args.map F₁.val) = some (F₁.val v)) :
    Filling.Knows (M := Page.M p) F₁ (withLoop L round reads args names) ∧ Knowledge.Closed (M := Page.M p) (withLoop L round reads args names) := by
  have shape (v : Val sorts) : Knowledge.shapeOf (M := Page.M p) (withLoop L round reads args names) v = Knowledge.shapeOf (M := Page.M p) L v := by cases v <;> rfl
  have shapes (vs : List (Val sorts)) : Knowledge.shapesOf (M := Page.M p) (withLoop L round reads args names) vs = Knowledge.shapesOf (M := Page.M p) L vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [Knowledge.shapesOf, shape, ih]
  have settled_ (v : Val sorts) : Knowledge.settled (M := Page.M p) (withLoop L round reads args names) v = Knowledge.settled (M := Page.M p) L v := by cases v <;> rfl
  have cases_ {op : Op} {vs : List (Val sorts)} {v : Val sorts} (h : (withLoop L round reads args names).make op vs = some v) :
      (∃ i, op = .rounds round reads i ∧ vs = args ∧ names[i]? = some v) ∨ L.make op vs = some v := by
    unfold withLoop at h
    simp only at h
    split at h
    · next r n i =>
      split at h
      · next v' e hv =>
        cases h
        obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true e
        exact .inl ⟨i, rfl, rfl, hv⟩
      · exact .inr h
    · exact .inr h
  refine ⟨⟨hF.known, hF.has, fun op vs v w hm hw => ?_, hF.marks, hF.unsaid, hF.shared, hF.stays, hF.secret, fun both => by rw [nb] at both; cases both⟩, fun op vs v hm => ?_⟩
  · rcases cases_ hm with ⟨i, rfl, rfl, hv⟩ | hm
    · exact Option.some.inj ((gives i v hv).symm.trans hw)
    · exact hF.made op vs v w hm hw
  · have both : (Knowledge.shapesOf (M := Page.M p) L vs).isSome = true ∧ Knowledge.settled (M := Page.M p) L v = true := by
      rcases cases_ hm with ⟨i, rfl, rfl, hv⟩ | hm
      · exact ⟨known, settled v (List.mem_of_getElem? hv)⟩
      · exact closed op vs v hm
    exact ⟨(congrArg Option.isSome (shapes vs)).trans both.1, (settled_ v).trans both.2⟩

theorem withLoop_less {L : Knowledge sorts} {reads : Nat} {args names : List (Val sorts)} : L.Less (withLoop L round reads args names) := ⟨fun _ h => h, fun _ _ h => h⟩

/-- The real run is where a state with other names is, too. -/
theorem At.renamed {L : Knowledge sorts} {k' : Nat} {s b : Small} {d' : Config (Page.M p) (hostOps (Page.M p))} (h : Answers.At (p := p) L k' s F₁ d') (hw : Whole p L s) {ps : List (Nat × Shape)} {ys : List (Val sorts)}
    (names : SameNames F₁ ps ys) (same : b.isRenamed (newNames ps ys) s = true) (rest : b.context = s.context ∧ b.agent = s.agent ∧ b.log = s.log ∧ b.jobs = s.jobs) : Answers.At (p := p) L k' b F₁ d' := by
  simp only [Small.isRenamed, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at same
  obtain ⟨⟨size, cells⟩, frames⟩ := same
  obtain ⟨e₁, e₂, e₃, e₄⟩ := rest
  have agree : Agree L s.store.size F₁ (F₁.comp (newNames ps ys)) := newNames_agree names
  refine { h with plain := { h.plain with unsaid := fun r hr => h.plain.unsaid r (size ▸ hr) }, frames := ?_, context := ?_, agent := ?_, store := ?_, host := ?_, jobs := ?_ }
  · refine h.frames.trans ((agree.frames hw.frames).trans ?_)
    rw [frames, List.map_map]
    exact List.map_congr_left fun f _ => Filling.comp_frame F₁ _ f
  · rw [e₁]; exact h.context
  · rw [e₂]; exact h.agent
  · refine h.store.renamed h.plain.shared names size hw.store fun r hr => ?_
    rcases (changed_spec cells).2.1 r hr with e | e
    · exact .inl e
    · exact .inr (atFits_spec (fun _ => rfl) e)
  · rw [e₃]; exact h.host
  · rw [e₄]; exact h.jobs

/-- A value of which something is known is the same later, and something is known of it then, too. -/
theorem _root_.Facts.Json.Later.known {K' : Knowledge sorts} {G : Filling sorts} (h : Later K K' F G) {v : Val sorts} (hv : Knowledge.settled (M := Page.M p) K v = true) :
    Knowledge.settled (M := Page.M p) K' v = true ∧ F.val v = G.val v := by
  cases v with
  | sym r => exact ⟨h.shape r hv, h.val r hv⟩
  | real x =>
    have hv : ((K.ofReal x).known).isSome = true := hv
    show ((K'.ofReal x).known).isSome = true ∧ _
    unfold Knowledge.ofReal at hv ⊢
    cases hx : marked x with
    | none => rw [hx] at hv; cases hv
    | some r =>
      rw [hx] at hv
      obtain ⟨known, same⟩ := h.marks r hv
      refine ⟨known, ?_⟩
      have behind : F.behind x = G.behind x := by unfold Filling.behind; rw [hx]; exact same
      simp only [Filling.val, behind]
  | math m => cases m <;> first | exact ⟨rfl, rfl⟩ | cases hv
  | bool | num | str => exact ⟨rfl, rfl⟩
  | _ => cases hv

/-- What is so behind a loop: the real run is there, with the last round's values, and that round leaves the loop. -/
structure IsBehind (p : EcmaEngine.Profile) (K : Knowledge sorts) (F : Filling sorts) (b : Behind) (F₁ : Filling sorts) (d : Config (Page.M p) (hostOps (Page.M p))) : Prop where
  at_ : Answers.At (p := p) b.known b.next b.state F₁ d
  whole : Whole p b.known b.state
  later : Later K b.known F F₁
  less : K.Less b.known
  facts : ∀ f ∈ b.facts, sumKnown p b.known f = true ∧ 0 ≤ Linear.value (M := Page.M p) F₁ f
  settled : ∀ v ∈ b.values, Knowledge.settled (M := Page.M p) b.known v = true
  leaves : ∃ ws, Round.goes (M := Page.M p) b.round (b.values.map F₁.val) = some (.left ws)

/-- A value of which something is known has no address in it. -/
theorem settled_within {L : Knowledge sorts} {v : Val sorts} (h : Knowledge.settled (M := Page.M p) L v = true) : L.within 0 v = true := by
  cases v with
  | sym r => show ((L.shape r).isSome || _) = true; rw [show (L.shape r).isSome = true from h]; rfl
  | real x =>
    have h : ((L.ofReal x).known).isSome = true := h
    unfold Knowledge.ofReal at h
    unfold Knowledge.within
    cases hx : marked x with
    | none => rfl
    | some r =>
      rw [hx] at h
      have h : ((L.marks r).known).isSome = true := h
      show (L.marks r).isIn 0 r = true
      cases hk : L.marks r <;> rw [hk] at h <;> first | rfl | cases h
  | bool | num | str | math => rfl
  | _ => cases h

/-- With the new name such a value is the same. -/
theorem named_same {L : Knowledge sorts} {ps : List (Nat × Shape)} {ys : List (Val sorts)} (names : SameNames F₁ ps ys) {v : Val sorts} (h : Knowledge.settled (M := Page.M p) L v = true) :
    F₁.val ((newNames ps ys).val v) = F₁.val v :=
  (Filling.comp_val F₁ _ v).symm.trans ((newNames_agree (K := L) (n := 0) names).val (settled_within (p := p) h)).symm

theorem sumUnder_value {L : Knowledge sorts} {ps : List (Nat × Shape)} {ys : List (Val sorts)} (names : SameNames F₁ ps ys) {f : Linear sorts} (h : sumKnown p L f = true) :
    Linear.value (M := Page.M p) F₁ (sumUnder (newNames ps ys) f) = Linear.value (M := Page.M p) F₁ f := by
  have all : ∀ ts : List (Int × Val sorts), (ts.all fun t => Knowledge.settled (M := Page.M p) L t.2) = true →
      Linear.sum (M := Page.M p) F₁ (ts.map fun t => (t.1, (newNames ps ys).val t.2)) = Linear.sum (M := Page.M p) F₁ ts := by
    intro ts
    induction ts with
    | nil => exact fun _ => rfl
    | cons t ts ih =>
      intro h
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
      have e : F₁.val ((newNames ps ys).val t.2) = F₁.val t.2 := named_same (p := p) names h₁
      show t.1 * sizeOf (M := Page.M p) (F₁.val ((newNames ps ys).val t.2)) + Linear.sum (M := Page.M p) F₁ (ts.map _) = t.1 * sizeOf (M := Page.M p) (F₁.val t.2) + Linear.sum (M := Page.M p) F₁ ts
      rw [ih h₂, e]
  exact congrArg (f.constant + ·) (all f.terms h)

/-- Of a value of which something is known, something is known under its new name. -/
theorem named_settled {L : Knowledge sorts} {ps : List (Nat × Shape)} {ys : List (Val sorts)} (all : ∀ (m : Bool) (r : Nat) (v : Val sorts), Given.valueAt m r ps ys = some v → Knowledge.settled (M := Page.M p) L v = true)
    {v : Val sorts} (h : Knowledge.settled (M := Page.M p) L v = true) : Knowledge.settled (M := Page.M p) L ((newNames ps ys).val v) = true := by
  cases v with
  | sym r =>
    cases hu : (newNames ps ys).unknown r with
    | none => rw [Filling.val_sym _ hu]; exact h
    | some w =>
      rw [Filling.val_sym_unknown _ hu]
      obtain ⟨v, hv, hw⟩ := Option.bind_eq_some_iff.1 (show (Given.valueAt false r ps ys).bind Val.language? = some w from hu)
      have e : w.val = v := Val.language?_eq_some.1 hw
      rw [e]; exact all _ _ _ hv
  | real x =>
    cases hb : (newNames ps ys).behind x with
    | none => rw [Filling.val_real _ hb]; exact h
    | some w =>
      rw [Filling.val_real_unknown _ hb]
      unfold Filling.behind at hb
      cases hx : marked x with
      | none => rw [hx] at hb; cases hb
      | some r =>
        rw [hx] at hb
        obtain ⟨v, hv, hw⟩ := Option.bind_eq_some_iff.1 (show (Given.valueAt true r ps ys).bind thing? = some w from hb)
        have e : w.val = v := by
          unfold thing? at hw
          split at hw
          · cases hw; rfl
          · cases hw
        rw [e]; exact all _ _ _ hv
  | bool | num | str | math => exact h
  | _ => cases h

/-- spec 028 DEC-5: the real run comes to one of the states behind the loop. What was known before it is still so, and what its rounds changed are the values of `Op.rounds`. -/
theorem Loop.behind_sound (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) (h : Answers.At (p := p) K k a F d) (hw : Whole p K a)
    (hold : ∀ f ∈ facts, 0 ≤ Linear.value (M := Page.M p) F f) {bs : List Behind} (hb : l.behind p P a K k facts = some bs) :
    ∃ (i : Nat) (b : Behind) (d' : Config (Page.M p) (hostOps (Page.M p))) (F₁ : Filling sorts), bs[i]? = some b ∧ Comes P (hostOps (Page.M p)) d d' ∧ IsBehind p K F b F₁ d' := by
  unfold Loop.behind at hb
  split at hb
  case h_2 => cases hb
  next round ok hr =>
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨small, fits⟩, known⟩ := ok
  obtain ⟨i, values, t, d', F₁, hs, ht, leaves, comes, here, gives, goes⟩ := Loop.leaves_sound right h hw (Nat.ble_eq.mp small) hold fits hr
  have fits_ := fits
  unfold Loop.fits at fits_
  simp only [Bool.and_eq_true, Nat.beq_eq] at fits_
  obtain ⟨⟨⟨⟨⟨⟨⟨new, len⟩, wholes⟩, few⟩, sums⟩, settled⟩, fixed⟩, first⟩ := fits_
  obtain ⟨us, hu⟩ : ∃ us, us = numbered k l.shapes := ⟨_, rfl⟩
  have opened : l.known p K k = Knowledge.opening (M := Page.M p) K us := by rw [hu]
  simp only [← hu] at hb gives goes settled new
  generalize hT : l.toNames K us round = T at hb
  generalize hN : ((us.take l.reads).map standsAt).map T.val = names at hb
  generalize hL : withLoop (l.known p K k) round l.reads l.args names = L at hb
  split at hb
  case h_2 => cases hb
  next all =>
  cases hb
  have settledFront : ((us.take l.reads).map standsAt).all (Knowledge.settled (M := Page.M p) (Knowledge.opening (M := Page.M p) K us)) = true := by
    rw [← opened]; exact (List.all_append .. ▸ settled |> Bool.and_eq_true_iff.1).1
  have same : SameNames F₁ ((l.named K us round).map (·.1)) ((l.named K us round).map (·.2)) :=
    toNames_same h.knows h.closed (opened ▸ here.at_.knows) here.old settledFront fun j u hj lt => gives j u hj lt
  have less₀ : K.Less (l.known p K k) := opened ▸ opening_less us
  have lessL : (l.known p K k).Less L := hL ▸ withLoop_less
  have settledL {v : Val sorts} (hv : Knowledge.settled (M := Page.M p) (l.known p K k) v = true) : Knowledge.settled (M := Page.M p) L v = true := by rw [← hL]; cases v <;> exact hv
  have settledOld {v : Val sorts} (hv : Knowledge.settled (M := Page.M p) K v = true) : Knowledge.settled (M := Page.M p) (l.known p K k) v = true := by rw [opened]; exact opening_settled (M := Page.M p) new hv
  -- the names are known
  have named (m : Bool) (r : Nat) (v : Val sorts) (hv : Given.valueAt m r ((l.named K us round).map (·.1)) ((l.named K us round).map (·.2)) = some v) :
      Knowledge.settled (M := Page.M p) (l.known p K k) v = true := by
    obtain ⟨x, hx, _, _, rfl⟩ := valueAt_pairs hv
    obtain ⟨i, _, _, hm⟩ := named_mem hx
    exact settledOld (h.closed _ _ _ hm).2
  have hT' : T = newNames ((l.named K us round).map (·.1)) ((l.named K us round).map (·.2)) := hT.symm
  have keeps {v : Val sorts} (hv : Knowledge.settled (M := Page.M p) (l.known p K k) v = true) : F₁.val (T.val v) = F₁.val v := by rw [hT']; exact named_same (p := p) same hv
  have known_ {v : Val sorts} (hv : Knowledge.settled (M := Page.M p) (l.known p K k) v = true) : Knowledge.settled (M := Page.M p) (l.known p K k) (T.val v) = true := by rw [hT']; exact named_settled (p := p) named hv
  have front {v : Val sorts} (hv : v ∈ (us.take l.reads).map standsAt) : Knowledge.settled (M := Page.M p) (l.known p K k) v = true := List.all_eq_true.1 settled v (List.mem_append_left _ hv)
  have namesKnown : ∀ v ∈ names, Knowledge.settled (M := Page.M p) (l.known p K k) v = true := fun v hv => by
    rw [← hN] at hv
    obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hv
    exact known_ (front hw')
  have fixedKnown : ∀ v ∈ l.fixed, Knowledge.settled (M := Page.M p) (l.known p K k) v = true := fun v hv => List.all_eq_true.1 settled v (List.mem_append_right _ hv)
  have namesAre : names.map F₁.val = ((us.take l.reads).map standsAt).map F₁.val := by
    rw [← hN, List.map_map]; exact List.map_congr_left fun v hv => keeps (front hv)
  have args : l.args.map F.val = l.args.map F₁.val := shapesOf_map (M := Page.M p) (K := K) (F := F) (G := F₁) (fun r hr => (here.old.unknown r hr).symm) h.knows.unknown_ne (fun r hr => (here.old.marks r hr).symm) known
  have knows := withLoop_knows (p := p) (round := round) (reads := l.reads) (args := l.args) (names := names) here.at_.knows here.at_.plain.both here.at_.closed (by
      rw [opened]; exact (congrArg Option.isSome (opening_shapes (M := Page.M p) new known)).trans known) namesKnown fun i v hv => by
    have hv := (congrArg (·[i]?) hN).trans hv
    simp only [List.getElem?_map, List.getElem?_take] at hv
    split at hv
    · next lt =>
      obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.1 hv
      obtain ⟨u, hj, rfl⟩ := Option.map_eq_some_iff.1 hw'
      have e : F₁.val (T.val (standsAt u)) = F₁.val (standsAt u) := keeps (front (List.mem_map_of_mem (List.mem_of_getElem? (i := i) (by rw [List.getElem?_take, ite_eq_left lt]; exact hj))))
      exact ((congrArg (Op.value (M := Page.M p) (.rounds round l.reads i)) args.symm).trans (gives i u hj lt)).trans (congrArg some e.symm)
    · cases hv
  rw [hL] at knows
  -- the place of this state among those behind the loop
  have mem : (values, l.place a T L (k + l.shapes.length) round names values) ∈ l.places a T L (k + l.shapes.length) round names := by
    unfold Loop.places
    refine List.mem_filterMap.2 ⟨(values, t), List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2 ⟨hs, ht⟩), ?_⟩
    rw [show (values, t).2.leaves = true from leaves]
  have ok := List.all_eq_true.1 all _ mem
  obtain ⟨renamed, whole⟩ := Bool.and_eq_true_iff.1 ok
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_map_of_mem (f := (·.2)) mem)
  have at₁ : Answers.At (p := p) L (k + l.shapes.length) (a.placed values) F₁ d' := { here.at_ with
    knows := knows.1
    closed := knows.2
    below := by rw [← hL]; exact here.at_.below
    above := by rw [← hL]; exact here.at_.above
    marks := by rw [← hL]; exact here.at_.marks }
  have whole₁ : Whole p L (a.placed values) := here.whole.less lessL
  have whole₂ := (whole_spec hw.store (Knowledge.Less.trans less₀ lessL) whole).1
  have rest : (l.place a T L (k + l.shapes.length) round names values).state.context = (a.placed values).context ∧ (l.place a T L (k + l.shapes.length) round names values).state.agent = (a.placed values).agent ∧
      (l.place a T L (k + l.shapes.length) round names values).state.log = (a.placed values).log ∧ (l.place a T L (k + l.shapes.length) round names values).state.jobs = (a.placed values).jobs := by
    obtain ⟨e₁, e₂, e₃, e₄⟩ := placed_keeps values a
    obtain ⟨g₁, g₂, g₃, g₄⟩ := placed_keeps (values.map fun v => (v.1, T.val v.2)) a
    exact ⟨g₁.trans e₁.symm, g₂.trans e₂.symm, g₃.trans e₃.symm, g₄.trans e₄.symm⟩
  refine ⟨j, _, d', F₁, hj, comes, ⟨At.renamed at₁ whole₁ same (hT' ▸ renamed) rest, whole₂, ⟨(Knowledge.Less.trans less₀ lessL).shape, fun r hr => ?_, fun r hr => ⟨?_, (here.old.marks r hr).symm⟩⟩,
    Knowledge.Less.trans less₀ lessL, fun f hf => ?_, fun v hv => ?_, ((us.take l.reads).map standsAt).map F₁.val, ?_⟩⟩
  · cases hu : F.unknown r with
    | none => exact absurd hu (h.knows.unknown_ne r hr)
    | some w => rw [F.val_sym_unknown hu, F₁.val_sym_unknown ((here.old.unknown r hr).trans hu)]
  · rw [show (l.place a T L (k + l.shapes.length) round names values).known = L from rfl, ← hL]
    exact opened ▸ opening_marks (M := Page.M p) new hr
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (show f ∈ l.facts.map (sumUnder T) from hf)
    have known₁ := List.all_eq_true.1 sums g hg
    refine ⟨List.all_eq_true.2 fun t ht' => ?_, ?_⟩
    · obtain ⟨t', ht'', rfl⟩ := List.mem_map.1 (show t ∈ g.terms.map fun t => (t.1, T.val t.2) from ht')
      exact settledL (known_ (List.all_eq_true.1 known₁ t' ht''))
    · rw [hT', sumUnder_value (p := p) same known₁]; exact here.facts g hg
  · rcases List.mem_append.1 (show v ∈ names ++ l.fixed from hv) with hv | hv
    · exact settledL (namesKnown v hv)
    · exact settledL (fixedKnown v hv)
  · have e : (names ++ l.fixed).map F₁.val = ((us.take l.reads).map standsAt ++ l.fixed).map F₁.val := by rw [List.map_append, namesAre, ← List.map_append]
    exact (congrArg (Round.goes (M := Page.M p) round) e).trans goes

/-! ## Where a round can't leave the loop

Behind a loop the run goes through the beginning of a round once more, and there it asks what the last round has asked. That round has left the loop, so an answer with which it would go on can't
be: each way through the round that is still open leads to the next one. -/

mutual
/-- What an atom is among what is known, when the round has these values: a value of which something is known. -/
def atomAmong (p : EcmaEngine.Profile) (K : Knowledge sorts) (vs : List (Val sorts)) : Atom → Option (Val sorts)
  | .at i => vs[i]?
  | .text us => some (.str ((Page.M p).strOfUnits us))
  | .int n => some (.math (.int n))
  | .num n => some (.num ((Page.M p).numOf (.int n)))
  | .bool b => some (.bool b)
  | .app op args => match atomsAmong p K vs args with
    | some ws => K.make op ws
    | none => none
def atomsAmong (p : EcmaEngine.Profile) (K : Knowledge sorts) (vs : List (Val sorts)) : Atoms → Option (List (Val sorts))
  | .nil => some []
  | .cons a as => match atomAmong p K vs a, atomsAmong p K vs as with
    | some w, some ws => some (w :: ws)
    | _, _ => none
end

/-- The answer to a question of the round, when it is known. -/
def answerAmong (p : EcmaEngine.Profile) (K : Knowledge sorts) (vs : List (Val sorts)) (op : Op) (args : Atoms) : Option Bool :=
  match atomsAmong p K vs args with
  | some ws => match K.make op ws with
    | some (.bool b) => some b
    | _ => none
  | none => none

/-- Whether each way through the round that is still open goes on to the next one. -/
def staysIn (p : EcmaEngine.Profile) (K : Knowledge sorts) (vs : List (Val sorts)) : Round → Bool
  | .leave _ => false
  | .again _ => true
  | .ask op args yes no => match answerAmong p K vs op args with
    | some true => staysIn p K vs yes
    | some false => staysIn p K vs no
    | none => staysIn p K vs yes && staysIn p K vs no

mutual
theorem among_sound {vs : List (Val sorts)} (hF : Filling.Knows (M := Page.M p) F K) :
    ∀ {a : Atom} {v w : Val sorts}, atomAmong p K vs a = some v → a.value (M := Page.M p) (vs.map F.val) = some w → F.val v = w
  | .at i, v, w, h, hw => by
    unfold atomAmong at h
    have hw : (vs.map F.val)[i]? = some w := hw
    rw [List.getElem?_map, h] at hw
    exact Option.some.inj hw
  | .text us, v, w, h, hw => by cases h; exact Option.some.inj hw
  | .int n, v, w, h, hw => by cases h; exact Option.some.inj hw
  | .num n, v, w, h, hw => by cases h; exact Option.some.inj hw
  | .bool b, v, w, h, hw => by cases h; exact Option.some.inj hw
  | .app op args, v, w, h, hw => by
    unfold atomAmong at h
    split at h
    case h_2 => cases h
    next ws hs =>
    obtain ⟨us, hu, hw⟩ := Atom.value_app (M := Page.M p) hw
    exact hF.made _ _ _ _ h ((congrArg (Op.value (M := Page.M p) op) (among_all hF hs hu)).trans hw)
theorem among_all {vs : List (Val sorts)} (hF : Filling.Knows (M := Page.M p) F K) :
    ∀ {as : Atoms} {us ws : List (Val sorts)}, atomsAmong p K vs as = some us → as.values (M := Page.M p) (vs.map F.val) = some ws → us.map F.val = ws
  | .nil, _, _, h, hw => by cases h; cases hw; rfl
  | .cons a as, _, _, h, hw => by
    unfold atomsAmong at h
    obtain ⟨w, ws, hw₁, hw₂, rfl⟩ := Atoms.values_cons (M := Page.M p) hw
    split at h
    · next v vs' hv hvs =>
      cases h
      exact (List.map_cons ..).trans (congr (congrArg List.cons (among_sound hF hv hw₁)) (among_all hF hvs hw₂))
    · cases h
end

/-- spec 028 DEC-5: a round that leaves the loop with these values isn't one where every open way goes on. -/
theorem staysIn_sound {vs : List (Val sorts)} (hF : Filling.Knows (M := Page.M p) F K) : ∀ {r : Round}, staysIn p K vs r = true → ∀ ws, r.goes (M := Page.M p) (vs.map F.val) ≠ some (.left ws)
  | .leave _, h, _ => by cases h
  | .again _, _, _ => Round.goes_again (M := Page.M p)
  | .ask op args yes no, h, ws => by
    intro hg
    obtain ⟨us, b', hu, hb, hg⟩ := Round.goes_asks (M := Page.M p) hg
    -- what is known of the answer is right
    have right {b : Bool} (ha : answerAmong p K vs op args = some b) : b = b' := by
      unfold answerAmong at ha
      split at ha
      case h_2 => cases ha
      next ws' hs =>
      split at ha
      case h_2 => cases ha
      next b'' hm =>
      cases ha
      exact Val.bool.inj (hF.made _ _ _ _ hm ((congrArg (Op.value (M := Page.M p) op) (among_all hF hs hu)).trans hb))
    unfold staysIn at h
    cases b' with
    | true =>
      refine staysIn_sound (r := yes) hF ?_ ws hg
      split at h
      · exact h
      · next ha => cases right ha
      · exact (Bool.and_eq_true_iff.1 h).1
    | false =>
      refine staysIn_sound (r := no) hF ?_ ws hg
      split at h
      · next ha => cases right ha
      · exact h
      · exact (Bool.and_eq_true_iff.1 h).2

end

end Facts.Answers
