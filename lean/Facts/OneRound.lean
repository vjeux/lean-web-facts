import Facts.Cases
import Facts.Comes

/-!
# The round that a run with unknowns goes through

One round of a loop is run with unknowns for what it begins with, as a tree of cases: terms, questions, and at each leaf the values that the loop leaves with, or that the next round begins
with. `Knowledge.atomOf` writes such a value as an `Atom`, which knows no unknowns, only places. `Knowledge.asked?` puts the rounds for both answers of a question together. Where the two don't
differ, or where no run comes to one of them, the round doesn't ask. So the `Round` is read off the run (`Answers.walk`, spec 028 DEC-5), and nobody has to trust who made the tree.
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F G : Filling M.toSorts} {K : Knowledge M.toSorts}

/-! ## Terms change nothing of what was known -/

section
variable [DecidableEq (Value M)]

omit [DecidableEq (Value M)] in
/-- With one more term that fits, the unknowns of which something was known are the same. -/
theorem also_old (hF : F.Knows K) {t : Term M.toSorts} (ht : t.isNew K = true ∧ K.shapeOfTerm t.op t.args = some t.shape) :
    (∀ r, (K.shape r).isSome = true → F.unknown r = (F.also t).unknown r) ∧ ∀ r, (K.marks r).isKnown = true → F.marks r = (F.also t).marks r := by
  obtain ⟨w, hw, has⟩ := shapeOfTerm_sound hF ht.2
  have kind := Term.cases ht.1 hw has
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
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
/-- And so is each value of which something was known. -/
theorem also_val (hF : F.Knows K) {t : Term M.toSorts} (ht : t.isNew K = true ∧ K.shapeOfTerm t.op t.args = some t.shape) {v : Value M} (h : K.settled v = true) : F.val v = (F.also t).val v :=
  shapeOf_val (also_old hF ht).1 hF.unknown_ne (also_old hF ht).2 h

omit [DecidableEq (Value M)] in
/-- A term that fits is new, and has the shape that its operation gives. -/
theorem Term.fits_iff [DecidableEq (Value M)] {t : Term M.toSorts} : t.fits K = true ↔ t.isNew K = true ∧ K.shapeOfTerm t.op t.args = some t.shape := by
  simp only [Term.fits, Bool.and_eq_true, decide_eq_true_eq]

omit [DecidableEq (Value M)] in
/-- It has the value that its operation gives, and something is known of it. -/
theorem also_term [DecidableEq (Value M)] (hF : F.Knows K) (hK : K.Closed) {t : Term M.toSorts} (ht : t.fits K = true) :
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

end

/-! ## What an atom and a round come to -/

theorem Atom.value_app {op : Op} {args : Atoms} {vs : List (Value M)} {w : Value M} (h : (Atom.app op args).value vs = some w) : ∃ ws, args.values vs = some ws ∧ op.value ws = some w := by
  unfold Atom.value at h
  split at h
  · next ws hs => exact ⟨ws, hs, h⟩
  · cases h

theorem Atoms.values_cons {a : Atom} {as : Atoms} {vs ws : List (Value M)} (h : (Atoms.cons a as).values vs = some ws) :
    ∃ w ws', a.value vs = some w ∧ as.values vs = some ws' ∧ ws = w :: ws' := by
  unfold Atoms.values at h
  split at h
  · next w ws' h₁ h₂ => cases h; exact ⟨w, ws', h₁, h₂, rfl⟩
  · cases h

/-- Where a round comes to that begins with a question, it is there that the answer leads. -/
theorem Round.goes_asks {op : Op} {args : Atoms} {yes no : Round} {vs : List (Value M)} {w : Went M} (h : (Round.ask op args yes no).goes vs = some w) :
    ∃ ws b, args.values vs = some ws ∧ op.value ws = some (.bool b) ∧ (match b with | true => yes | false => no).goes vs = some w := by
  unfold Round.goes at h
  split at h
  case h_2 => cases h
  next ws hs =>
  split at h
  · next hb => exact ⟨ws, true, hs, hb, h⟩
  · next hb => exact ⟨ws, false, hs, hb, h⟩
  · cases h

theorem Round.goes_again {to : Atoms} {vs ws : List (Value M)} : (Round.again to).goes vs ≠ some (.left ws) := by
  unfold Round.goes
  cases to.values vs <;> exact nofun

/-! ## Values as atoms -/

section
variable [DecidableEq (Value M)]

/-- Values that a round can speak of, each with an atom for it: those that it begins with, and those that are the same in every round. -/
abbrev Named (S : Sorts) := List (Val S × Atom)

mutual
/-- A value as an atom: the one that it has, or a text, a Boolean or an integer that is known, or what an operation gives for some of these. It makes no difference when that was computed. `n` is
how far to look. -/
def Knowledge.atomOf (K : Knowledge M.toSorts) (names : Named M.toSorts) : (n : Nat) → Value M → Option Atom
  | 0, _ => none
  | n + 1, v => match names.find? fun n => decide (n.1 = v) with
    | some n => some n.2
    | none => match v with
      | .str s => some (.text (M.strUnits s))
      | .bool b => some (.bool b)
      | .math (.int n) => some (.int n)
      | .num x => match integerOf (.num x : Value M) with
        | some n => if (.num (M.numOf (.int n)) : Value M) = .num x then some (.num n) else none
        | none => none
      | v => match K.madeOf v with
        | some (op, args) => match K.shapeOfTerm op args, K.atomsOf names n args with
          | some _, some as => some (.app op as)
          | _, _ => none
        | none => none
def Knowledge.atomsOf (K : Knowledge M.toSorts) (names : Named M.toSorts) : (n : Nat) → List (Value M) → Option Atoms
  | _, [] => some .nil
  | n, v :: vs => match K.atomOf names n v, K.atomsOf names n vs with
    | some a, some as => some (.cons a as)
    | _, _ => none
end

/-- Each atom is the value that it is for, when a round has the values `vs`, and something is known of that value. -/
def Named.Are (names : Named M.toSorts) (F : Filling M.toSorts) (K : Knowledge M.toSorts) (vs : List (Value M)) : Prop :=
  ∀ n ∈ names, n.2.value vs = some (F.val n.1) ∧ K.settled n.1 = true

variable {names : Named M.toSorts} {vs : List (Value M)}

omit [DecidableEq (Value M)] in
/-- What a question comes to in a round. -/
theorem Round.goes_ask {op : Op} {as : Atoms} {y n : Round} {ws : List (Value M)} {b : Bool} (has : as.values vs = some ws) (hb : op.value ws = some (.bool b)) :
    (Round.ask op as y n).goes vs = (match b with | true => y | false => n).goes vs := by
  rw [Round.goes, has]
  simp only [hb]
  cases b <;> rfl

mutual
theorem atomOf_sound (hF : F.Knows K) (h : names.Are F K vs) : ∀ {n : Nat} {v : Value M} {a : Atom}, K.atomOf names n v = some a → a.value vs = some (F.val v)
  | 0, _, _, ha => by unfold Knowledge.atomOf at ha; cases ha
  | n + 1, v, a, ha => by
    unfold Knowledge.atomOf at ha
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
      · split at ha
        case h_2 => cases ha
        next op args hm =>
        split at ha
        case h_2 => cases ha
        next s as hs has =>
        cases ha
        obtain ⟨w, hw, _⟩ := shapeOfTerm_sound hF hs
        show (match as.values vs with | some ws => op.value ws | none => none) = _
        rw [atomsOf_sound hF h has, hF.madeOf hm hw]; exact hw
theorem atomsOf_sound (hF : F.Knows K) (h : names.Are F K vs) : ∀ {n : Nat} {ws : List (Value M)} {as : Atoms}, K.atomsOf names n ws = some as → as.values vs = some (ws.map F.val)
  | n, [], _, e => by unfold Knowledge.atomsOf at e; cases e; rfl
  | n, w :: ws, _, e => by
    unfold Knowledge.atomsOf at e
    split at e
    · next a as ha has => cases e; simp only [Atoms.values, atomOf_sound hF h ha, atomsOf_sound hF h has]; rfl
    · cases e
end

/-! ## The round of a tree -/

/-- How deep what a round computes may be. -/
def deepest : Nat := 64

/-- A question in a round, when `y` and `n` are what comes with yes and with no. Where no run comes to one of them, or where both are the same, the round doesn't ask. It is `none` inside when no run
comes to either. -/
def Knowledge.asked? (K : Knowledge M.toSorts) (names : Named M.toSorts) (op : Op) (args : List (Value M)) (y n : Option (Option Round)) : Option (Option Round) :=
  match y, n with
  | some none, some n => some n
  | some y, some none => some y
  | some (some y), some (some n) => match decide (y = n) with
    | true => some (some y)
    | false => (K.atomsOf names deepest args).map fun as => some (.ask op as y n)
  | _, _ => none

/-- The round goes where the answer leads. -/
theorem asked_goes (hF : F.Knows K) (hn : names.Are F K vs) {op : Op} {args : List (Value M)} {b : Bool} (hb : op.value (args.map F.val) = some (.bool b)) {y n : Option (Option Round)}
    {r : Option Round} (h : K.asked? names op args y n = some r) {w : Went M}
    (branch : ∀ r', (match b with | true => y | false => n) = some r' → ∃ r'', r' = some r'' ∧ r''.goes vs = some w) : ∃ r'', r = some r'' ∧ r''.goes vs = some w := by
  unfold Knowledge.asked? at h
  split at h
  · cases h
    cases b with
    | true => obtain ⟨_, e, _⟩ := branch none rfl; cases e
    | false => exact branch _ rfl
  · cases h
    cases b with
    | true => exact branch _ rfl
    | false => obtain ⟨_, e, _⟩ := branch none rfl; cases e
  · next y n =>
    split at h
    · next same =>
      cases h
      obtain rfl := of_decide_eq_true same
      cases b <;> exact branch _ rfl
    · obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨_, rfl, (Round.goes_ask (atomsOf_sound hF hn has) hb).trans ?_⟩
      cases b with
      | true => obtain ⟨_, e, hg⟩ := branch _ rfl; cases e; exact hg
      | false => obtain ⟨_, e, hg⟩ := branch _ rfl; cases e; exact hg
  · cases h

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

end

/-! ## All rounds -/

theorem roundsOf_left {round : List (Value M) → Option (Went M)} {vs ws : List (Value M)} {n : Nat} (h : round vs = some (.left ws)) : roundsOf round (n + 1) vs = some ws := by
  simp only [roundsOf, h]

theorem roundsOf_again {round : List (Value M) → Option (Went M)} {vs ws : List (Value M)} {n : Nat} (h : round vs = some (.again ws)) : roundsOf round (n + 1) vs = roundsOf round n ws := by
  simp only [roundsOf, h]

end Facts
