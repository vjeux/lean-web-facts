import Facts.Cases
import Facts.Comes

/-!
# The round that a run with unknowns goes through

One round of a loop is run with unknowns for what it begins with, and what comes of it is a tree of cases: terms, questions, and at each leaf the values that the loop leaves with, or that the
next round begins with. `Cases.round?` writes that as a `Round`, which knows no unknowns, only places. `Cases.round_goes` says that the two are the same: with any values for the unknowns, the
round goes where the tree leads (spec 028 DEC-5). Whoever makes the tree is not trusted, and the round is read off it.
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} [DecidableEq (Value M)] {F G : Filling M.toSorts} {K : Knowledge M.toSorts}

/-! ## Values as atoms -/

/-- Values that a round can speak of, each with an atom for it. -/
abbrev Named (S : Sorts) := List (Val S × Atom)

/-- A value as an atom: the one that it has, or a text, a Boolean or an integer that is known. -/
def atomOf (names : Named M.toSorts) (v : Value M) : Option Atom :=
  match names.find? fun n => decide (n.1 = v) with
  | some n => some n.2
  | none => match v with
    | .str s => some (.text (M.strUnits s))
    | .bool b => some (.bool b)
    | .math (.int n) => some (.int n)
    | .num x => match integerOf (.num x : Value M) with
      | some n => if (.num (M.numOf (.int n)) : Value M) = .num x then some (.num n) else none
      | none => none
    | _ => none

def atomsOf (names : Named M.toSorts) : List (Value M) → Option Atoms
  | [] => some .nil
  | v :: vs => match atomOf names v, atomsOf names vs with
    | some a, some as => some (.cons a as)
    | _, _ => none

/-- Each atom is the value that it is for, when a round has the values `vs`, and something is known of that value. -/
def Named.Are (names : Named M.toSorts) (F : Filling M.toSorts) (K : Knowledge M.toSorts) (vs : List (Value M)) : Prop :=
  ∀ n ∈ names, n.2.value vs = some (F.val n.1) ∧ K.settled n.1 = true

variable {names : Named M.toSorts} {vs : List (Value M)}

theorem atomOf_sound (h : names.Are F K vs) {v : Value M} {a : Atom} (ha : atomOf names v = some a) : a.value vs = some (F.val v) := by
  unfold atomOf at ha
  split at ha
  · next n hn =>
    cases ha
    have e : n.1 = v := of_decide_eq_true (by simpa using List.find?_some hn)
    rw [← e]; exact (h n (List.mem_of_find?_eq_some hn)).1
  · split at ha
    · next s _ => cases ha; exact congrArg (fun s => some (Val.str s)) (M.laws.strUnits_inj _ _ (M.laws.strUnits_of _ (M.laws.strUnits_lt s)))
    · cases ha; rfl
    · cases ha; rfl
    · split at ha
      · split at ha
        · next e => cases ha; exact congrArg some e
        · cases ha
      · cases ha
    · cases ha

theorem atomsOf_sound (h : names.Are F K vs) : ∀ {ws : List (Value M)} {as : Atoms}, atomsOf names ws = some as → as.values vs = some (ws.map F.val)
  | [], _, e => by cases e; rfl
  | w :: ws, _, e => by
    unfold atomsOf at e
    split at e
    · next a as ha has => cases e; simp only [Atoms.values, atomOf_sound h ha, atomsOf_sound h has]; rfl
    · cases e

/-! ## Terms change nothing of what was known -/

omit [DecidableEq (Value M)] in
/-- With one more term that fits, a value of which something was known is the same. -/
theorem also_val (hF : F.Knows K) {t : Term M.toSorts} (ht : t.isNew K = true ∧ K.shapeOfTerm t.op t.args = some t.shape) {v : Value M} (h : K.settled v = true) : F.val v = (F.also t).val v := by
  obtain ⟨w, hw, has⟩ := shapeOfTerm_sound hF ht.2
  have kind := Term.cases ht.1 hw has
  refine shapeOf_val (fun r hr => ?_) hF.unknown_ne (fun r hr => ?_) h
  · show _ = if (r : Nat) = t.ref ∧ t.shape.isMarked = false then t.value F else F.unknown r
    rw [ite_eq_right]
    rintro ⟨e, hm⟩
    rcases kind with ⟨_, hn, _⟩ | ⟨_, _, _, e', _⟩
    · rw [show r = t.ref from e, hn] at hr; cases hr
    · rw [e'] at hm; cases hm
  · show _ = if r = t.ref ∧ t.shape.isMarked = true then t.thing F else F.marks r
    rw [ite_eq_right]
    rintro ⟨e, hm⟩
    rcases kind with ⟨hn, _⟩ | ⟨_, _, _, _, hn, _⟩
    · rw [hn] at hm; cases hm
    · rw [e, hn] at hr; cases hr

omit [DecidableEq (Value M)] in
/-- A term that fits is new, and has the shape that its operation gives. -/
theorem Term.fits_iff {t : Term M.toSorts} : t.fits K = true ↔ t.isNew K = true ∧ K.shapeOfTerm t.op t.args = some t.shape := by
  simp only [Term.fits, Bool.and_eq_true, decide_eq_true_eq]

/-- It has the value that its operation gives, and something is known of it. -/
theorem also_term (hF : F.Knows K) (hK : K.Closed) {t : Term M.toSorts} (ht : t.fits K = true) :
    t.op.value (t.args.map F.val) = some ((F.also t).val t.val) ∧ (K.also t).settled t.val = true := by
  have next := hF.also hK ht
  have fits := Term.fits_iff.1 ht
  obtain ⟨w, hw, _⟩ := shapeOfTerm_sound hF fits.2
  have args : (K.shapesOf t.args).isSome = true := shapeOfTerm_args fits.2
  have make : (K.also t).make t.op t.args = some t.val := ite_eq_left ⟨rfl, rfl⟩
  have same : ∀ {vs : List (Value M)}, (K.shapesOf vs).isSome = true → vs.map F.val = vs.map (F.also t).val := by
    intro vs
    induction vs with
    | nil => exact fun _ => rfl
    | cons v vs ih =>
      intro h
      unfold Knowledge.shapesOf at h
      split at h
      · next s ss hs hss => rw [List.map_cons, List.map_cons, also_val hF fits (settled_of hs), ih (by rw [hss]; rfl)]
      · cases h
  rw [same args] at hw ⊢
  exact ⟨hw.trans (congrArg some (next.1.made _ _ _ _ make hw).symm), (next.2 _ _ _ make).2⟩

/-! ## The round of a tree -/

/-- What a leaf of one round says: whether the loop is left, and with which values, or with which ones the next round begins. -/
structure Turned (S : Sorts) where
  leaves : Bool
  to : List (Val S)

/-- Where the round comes to there, when the unknowns are these. -/
def Turned.went (F : Filling M.toSorts) (x : Turned M.toSorts) : Went M := match x.leaves with
  | true => .left (x.to.map F.val)
  | false => .again (x.to.map F.val)

variable {α : Type}

/-- A tree of cases as a round. A term is only another name for what it computes, so it is in the round where it is used, and nowhere else. -/
def Cases.round? (out : α → Turned M.toSorts) : Cases M.toSorts α → Named M.toSorts → Option Round
  | .leaf a, names => (atomsOf names (out a).to).map (if (out a).leaves then .leave else .again)
  | .term t rest, names => match atomsOf names t.args with
    | some as => rest.round? out ((t.val, .app t.op as) :: names)
    | none => none
  | .ask op args yes no, names => match atomsOf names args, yes.round? out names, no.round? out names with
    | some as, some y, some n => some (.ask op as y n)
    | _, _, _ => none

/-- spec 028 DEC-5: the round goes where the values of the unknowns lead in the tree. -/
theorem Cases.round_goes {out : α → Turned M.toSorts} {test : Knowledge M.toSorts → α → Bool} : ∀ {c : Cases M.toSorts α} {F : Filling M.toSorts} {K : Knowledge M.toSorts}
    {names : Named M.toSorts} {r : Round}, F.Knows K → F.both = false → K.Closed → c.check test K = true → names.Are F K vs → c.round? out names = some r →
      r.goes vs = some ((out (c.goTo F K).leaf).went (c.goTo F K).filling)
  | .leaf a, F, K, names, r, _, _, _, _, hn, h => by
    obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 h
    have vals := atomsOf_sound hn has
    unfold Cases.goTo Turned.went
    cases (out a).leaves with
    | true => show (as.values vs).map Went.left = _; rw [vals]; rfl
    | false => show (as.values vs).map Went.again = _; rw [vals]; rfl
  | .term t rest, F, K, names, r, hF, _, hK, hc, hn, h => by
    simp only [Cases.check, Bool.and_eq_true] at hc
    unfold Cases.round? at h
    split at h
    case h_2 => cases h
    next as has =>
    have next := hF.also hK hc.1
    obtain ⟨value, known⟩ := also_term hF hK hc.1
    refine Cases.round_goes (F := F.also t) next.1 rfl next.2 hc.2 (fun n hm => ?_) h
    rcases List.mem_cons.1 hm with rfl | hm
    · refine ⟨?_, known⟩
      show (match as.values vs with | some ws => t.op.value ws | none => none) = _
      rw [atomsOf_sound hn has]; exact value
    · obtain ⟨hv, hs⟩ := hn n hm
      exact ⟨by rw [← also_val hF (Term.fits_iff.1 hc.1) hs]; exact hv, settled_also hs⟩
  | .ask op args yes no, F, K, names, r, hF, nb, hK, hc, hn, h => by
    obtain ⟨_, b, hb, h₁, h₂, hc', e⟩ := Cases.goTo_ask hF nb hK hc
    unfold Cases.round? at h
    split at h
    case h_2 => cases h
    next as y n has hy hn' =>
    cases h
    have hn₁ : names.Are F (K.assume op args b) vs := fun n hm => ⟨(hn n hm).1, by rw [settled_assume]; exact (hn n hm).2⟩
    rw [e]
    unfold Round.goes
    rw [atomsOf_sound hn has]
    show (match op.value (args.map F.val) with | some (.bool true) => y.goes vs | some (.bool false) => n.goes vs | _ => none) = _
    rw [hb]
    cases b with
    | true => exact Cases.round_goes h₁ nb h₂ hc' hn₁ hy
    | false => exact Cases.round_goes h₁ nb h₂ hc' hn₁ hn'

/-- The values that a round begins with, each at its place. -/
def namesFrom {S : Sorts} (i : Nat) : List (Val S) → Named S
  | [] => []
  | v :: vs => (v, .at i) :: namesFrom (i + 1) vs

omit [DecidableEq (Value M)] in
theorem namesFrom_are : ∀ {ws : List (Value M)} {i : Nat}, (∀ j w, ws[j]? = some w → vs[i + j]? = some (F.val w) ∧ K.settled w = true) → (namesFrom i ws).Are F K vs
  | [], _, _ => fun _ hm => by cases hm
  | w :: ws, i, h => fun n hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h 0 w rfl
    · exact namesFrom_are (ws := ws) (i := i + 1) (fun j w hj => by rw [Nat.add_assoc, Nat.add_comm 1]; exact h (j + 1) w hj) n hm

/-! ## All rounds -/

omit [DecidableEq (Value M)] in
/-- spec 028 DEC-5: a run that comes from each round to the next one, until a round leaves the loop, comes to the beginning of that last round. What the loop leaves is what this round
leaves. `At n vs c` says that `c` is the beginning of a round with the values `vs`, and `n` gets less from round to round. -/
theorem all_leave {P : Machine.Program} {H : HostOps M} {round : List (Value M) → Option (Went M)} {At : Nat → List (Value M) → Config M H → Prop}
    (each : ∀ n vs c, At n vs c → (∃ ws, round vs = some (.left ws)) ∨ ∃ m ws d, round vs = some (.again ws) ∧ Comes P H c d ∧ At m ws d ∧ m < n) {n : Nat} {vs : List (Value M)}
    {c : Config M H} (h : At n vs c) : ∃ k m us ws d, roundsOf round k vs = some ws ∧ Comes P H c d ∧ At m us d ∧ round us = some (.left ws) := by
  induction n using Nat.strongRecOn generalizing vs c with
  | ind n ih =>
    rcases each n vs c h with ⟨ws, hw⟩ | ⟨m, ws, d, hw, hd, next, less⟩
    · exact ⟨1, n, vs, ws, c, by simp only [roundsOf, hw], .here, h, hw⟩
    · obtain ⟨k, m', us, ws', d', hk, hd', last, hl⟩ := ih m less next
      exact ⟨k + 1, m', us, ws', d', by simp only [roundsOf, hw]; exact hk, hd.trans hd', last, hl⟩

end Facts
