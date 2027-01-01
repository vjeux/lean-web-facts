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

variable {M : Model} [DecidableEq (Value M)] {F : Filling M.toSorts} {K : Knowledge M.toSorts}

/-! ## Values at places -/

/-- The place of a value among some others. -/
def spotOf (v : Value M) : (i : Nat) → List (Value M) → Option Nat
  | _, [] => none
  | i, w :: ws => if v = w then some i else spotOf v (i + 1) ws

theorem spotOf_sound {v : Value M} : ∀ {ws : List (Value M)} {i j : Nat}, spotOf v i ws = some j → ∃ k, j = i + k ∧ ws[k]? = some v
  | [], _, _, h => by cases h
  | w :: ws, i, j, h => by
    unfold spotOf at h
    split at h
    · next e => cases h; exact ⟨0, rfl, by rw [e]; rfl⟩
    · obtain ⟨k, rfl, hk⟩ := spotOf_sound h; exact ⟨k + 1, by omega, hk⟩

/-- A value as an atom: the place that it is at, or a text or an integer that is known. -/
def atomOf (places : List (Value M)) (v : Value M) : Option Atom :=
  match spotOf v 0 places with
  | some i => some (.at i)
  | none => match v with
    | .str s => some (.text (M.strUnits s))
    | .math (.int n) => some (.int n)
    | .num x => match integerOf (.num x : Value M) with
      | some n => if (.num (M.numOf (.int n)) : Value M) = .num x then some (.num n) else none
      | none => none
    | _ => none

def atomsOf (places : List (Value M)) : List (Value M) → Option (List Atom)
  | [] => some []
  | v :: vs => match atomOf places v, atomsOf places vs with
    | some a, some as => some (a :: as)
    | _, _ => none

theorem atomOf_sound {places : List (Value M)} {v : Value M} {a : Atom} (h : atomOf places v = some a) : a.value (places.map F.val) = some (F.val v) := by
  unfold atomOf at h
  split at h
  · next i hi =>
    cases h
    obtain ⟨k, rfl, hk⟩ := spotOf_sound hi
    show (places.map F.val)[0 + k]? = _
    rw [Nat.zero_add, List.getElem?_map, hk]; rfl
  · split at h
    · next s _ => cases h; exact congrArg (fun s => some (Val.str s)) (M.laws.strUnits_inj _ _ (M.laws.strUnits_of _ (M.laws.strUnits_lt s)))
    · cases h; rfl
    · split at h
      · split at h
        · next e => cases h; exact congrArg some e
        · cases h
      · cases h
    · cases h

theorem atomsOf_sound {places : List (Value M)} : ∀ {vs : List (Value M)} {as : List Atom}, atomsOf places vs = some as → Atom.values (places.map F.val) as = some (vs.map F.val)
  | [], _, h => by cases h; rfl
  | v :: vs, _, h => by
    unfold atomsOf at h
    split at h
    · next a as ha has => cases h; simp only [Atom.values, atomOf_sound ha, atomsOf_sound has]; rfl
    · cases h

/-! ## Terms change nothing of what was known -/

omit [DecidableEq (Value M)] in
/-- With one more term that fits, a value of which something was known is the same. -/
theorem also_val (hF : F.Knows K) {t : Term M.toSorts} (ht : t.fits K = true) {v : Value M} (h : K.settled v = true) : F.val v = (F.also t).val v := by
  simp only [Term.fits, Bool.and_eq_true] at ht
  obtain ⟨w, hw, has⟩ := shapeOfTerm_sound hF (of_decide_eq_true ht.2)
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

/-- The term has the value that its operation gives, and something is known of it. -/
theorem also_term (hF : F.Knows K) (hK : K.Closed) {t : Term M.toSorts} (ht : t.fits K = true) :
    t.op.value (t.args.map F.val) = some ((F.also t).val t.val) ∧ (K.also t).settled t.val = true := by
  have next := hF.also hK ht
  obtain ⟨w, hw, _⟩ := shapeOfTerm_sound hF (of_decide_eq_true (Bool.and_eq_true_iff.1 ht).2)
  have args : (K.shapesOf t.args).isSome = true := shapeOfTerm_args (of_decide_eq_true (Bool.and_eq_true_iff.1 ht).2)
  have make : (K.also t).make t.op t.args = some t.val := ite_eq_left ⟨rfl, rfl⟩
  have same : ∀ {vs : List (Value M)}, (K.shapesOf vs).isSome = true → vs.map F.val = vs.map (F.also t).val := by
    intro vs
    induction vs with
    | nil => exact fun _ => rfl
    | cons v vs ih =>
      intro h
      unfold Knowledge.shapesOf at h
      split at h
      · next s ss hs hss => rw [List.map_cons, List.map_cons, also_val hF ht (settled_of hs), ih (by rw [hss]; rfl)]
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

/-- A tree of cases as a round, where the round begins with `places`. -/
def Cases.round? (out : α → Turned M.toSorts) : Cases M.toSorts α → (places : List (Value M)) → Option Round
  | .leaf a, places => (atomsOf places (out a).to).map (if (out a).leaves then .leave else .again)
  | .term t rest, places => match atomsOf places t.args, rest.round? out (places ++ [t.val]) with
    | some as, some r => some (.term t.op as r)
    | _, _ => none
  | .ask op args yes no, places => match atomsOf places args, yes.round? out places, no.round? out places with
    | some as, some y, some n => some (.ask op as y n)
    | _, _, _ => none

/-- spec 028 DEC-5: the round goes where the values of the unknowns lead in the tree. -/
theorem Cases.round_goes {out : α → Turned M.toSorts} {test : Knowledge M.toSorts → α → Bool} : ∀ {c : Cases M.toSorts α} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {places : List (Value M)}
    {r : Round}, F.Knows K → F.both = false → K.Closed → c.check test K = true → (∀ v ∈ places, K.settled v = true) → c.round? out places = some r →
      r.goes (places.map F.val) = some ((out (c.goTo F K).leaf).went (c.goTo F K).filling)
  | .leaf a, F, K, places, r, _, _, _, _, _, h => by
    obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 h
    have vals := atomsOf_sound (F := F) has
    unfold Cases.goTo Turned.went
    cases (out a).leaves with
    | true => show (Atom.values _ as).map Went.left = _; rw [vals]; rfl
    | false => show (Atom.values _ as).map Went.again = _; rw [vals]; rfl
  | .term t rest, F, K, places, r, hF, _, hK, hc, hs, h => by
    simp only [Cases.check, Bool.and_eq_true] at hc
    unfold Cases.round? at h
    split at h
    case h_2 => cases h
    next as r' has hr =>
    cases h
    have next := hF.also hK hc.1
    obtain ⟨value, known⟩ := also_term hF hK hc.1
    have ih := Cases.round_goes (F := F.also t) next.1 rfl next.2 hc.2 (fun v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact settled_also (hs v hv)
      · rw [List.mem_singleton.1 hv]; exact known) hr
    have same : (places ++ [t.val]).map (F.also t).val = places.map F.val ++ [(F.also t).val t.val] := by
      rw [List.map_append]
      exact congrArg (· ++ _) (List.map_congr_left fun v hv => (also_val hF hc.1 (hs v hv)).symm)
    rw [same] at ih
    unfold Round.goes
    rw [atomsOf_sound has]
    show (match t.op.value (t.args.map F.val) with | some w => r'.goes (places.map F.val ++ [w]) | none => none) = _
    rw [value]; exact ih
  | .ask op args yes no, F, K, places, r, hF, nb, hK, hc, hs, h => by
    obtain ⟨_, b, hb, h₁, h₂, hc', e⟩ := Cases.goTo_ask hF nb hK hc
    unfold Cases.round? at h
    split at h
    case h_2 => cases h
    next as y n has hy hn =>
    cases h
    have hs' : ∀ v ∈ places, (K.assume op args b).settled v = true := fun v hv => by rw [settled_assume]; exact hs v hv
    rw [e]
    unfold Round.goes
    rw [atomsOf_sound has]
    show (match op.value (args.map F.val) with | some (.bool true) => y.goes (places.map F.val) | some (.bool false) => n.goes (places.map F.val) | _ => none) = _
    rw [hb]
    cases b with
    | true => exact Cases.round_goes h₁ nb h₂ hc' hs' hy
    | false => exact Cases.round_goes h₁ nb h₂ hc' hs' hn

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
