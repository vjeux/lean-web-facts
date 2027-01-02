import Facts.Bounds
import Facts.Escape
import Facts.OneRound
import Facts.Quantities

/-!
# The loop with which React DOM escapes a text

`escapeTextForBrowser` of React DOM goes through a text from the first character that it escapes. What one round of that loop does was read off a run with unknowns (`Plan.loop`), and is `round`
here. What the loop leaves is an operation, `Op.rounds`. `escapes` says what that is, for every text: with what is behind it in the text, it is the text as HTML has it, `escapeUnits` (spec 028
DEC-5, spec 031 FR7).

Nothing here knows of a machine or a store: a round is a function of the values that it begins with.
-/

namespace Facts.EscapeRound

open Ecma Ecma.Machine
open EcmaEngine.ShortcutCorrect.Dates (view_int)
open EcmaEngine.ShortcutCorrect.Numbers (numIs_of_view numLt_of_view)

/-! ## The round -/

def gives (op : Op) (args : List Atom) : Atom := .app op (.of args)

/-- The code unit at the index. The values are `index`, `lastIndex` and `html`, and then the text. -/
def unit : Atom := gives .unit [.at 3, gives .toMath [.at 0]]

def next : Atom := gives .sum [.at 0, .num 1]

/-- A character that stays as it is. -/
def keep : Round := .again (.of [next, .at 1, .at 2])

/-- One in whose place `s` is put, behind what stands before it. -/
def put (s : String) : Round :=
  .ask (.same .strict) (.of [.at 0, .at 1]) (.again (.of [next, next, gives .concat [.at 2, .text (s.toList.map Char.toNat)]]))
    (.again (.of [next, next, gives .concat [.at 2, gives .part [.at 3, gives .toMath [.at 1], gives .toMath [.at 0]], .text (s.toList.map Char.toNat)]]))

def below (n : Int) (yes no : Round) : Round := .ask .less (.of [unit, .int n]) yes no

/-- What one round does. -/
def round : Round :=
  .ask .less (.of [.at 0, gives .toNumber [gives .length [.at 3]]])
    (below 34 keep (below 35 (put "&quot;") (below 38 keep (below 39 (put "&amp;") (below 40 (put "&#x27;")
      (below 60 keep (below 61 (put "&lt;") (below 62 keep (below 63 (put "&gt;") keep)))))))))
    (.leave (.of [.at 0, .at 1, .at 2]))

variable {M : Model}

/-! ## Numbers that are places in a text -/

/-- A place as a Number. -/
def num (M : Model) (i : Nat) : M.Number := M.numOf (.int i)

/-- In the model of an engine, the kernel would compute the number instead of looking at the two sides. So this is the way from one to the other. -/
theorem num_eq (M : Model) (i : Nat) : num M i = M.numOf (.int i) := rfl

/-- No text is so long that a place in it, or the next one, isn't a Number. -/
def most : Nat := 2 ^ 53

theorem view_num {i : Nat} (h : i ≤ most) : M.numView (num M i) = .real (i : Int) := view_int (M := M) (by unfold most at h; omega)

/-- What the round computes with them. -/
theorem num_next {i : Nat} (h : i + 1 ≤ most) : M.numAdd (num M i) (M.numOf (.int 1)) = num M (i + 1) := by
  refine M.laws.numView_inj _ _ ((view_num h).symm ▸ ?_)
  have add := M.laws.numView_add (num M i) (M.numOf (.int 1))
  rw [view_num (Nat.le_of_succ_le h), show M.numView (M.numOf (.int 1)) = .real ((1 : Nat) : Int) from view_num (i := 1) (by decide)] at add
  have add : NumberValueFor (((i : Int) : Rat) + (((1 : Nat) : Int) : Rat)) (M.numView (M.numAdd (num M i) (M.numOf (.int 1)))) := add
  rw [← Rat.intCast_add] at add
  exact view_of_integer (n := ((i + 1 : Nat) : Int)) (by unfold most at h; omega) add

theorem num_less {i n : Nat} (hi : i ≤ most) (hn : n ≤ most) : M.numLt (num M i) (num M n) = decide (i < n) := by
  refine numLt_of_view (view_num hi) (view_num hn) ?_
  show (((i : Nat) : Int) : Rat) < (((n : Nat) : Int) : Rat) ↔ _
  rw [Rat.intCast_lt_intCast, decide_eq_true_eq]; omega

theorem num_is {i n : Nat} (hi : i ≤ most) (hn : n ≤ most) : M.numIs (num M i) (num M n) = decide (i = n) := by
  rw [numIs_of_view (view_num hi) (view_num hn), decide_eq_decide]
  exact ⟨fun e => by have := Rat.intCast_inj.1 (NumberView.real.inj e); omega, fun e => by rw [e]⟩

theorem num_zero {i : Nat} (hi : i ≤ most) : isZero (num M i) = decide (i = 0) := by
  unfold isZero
  rw [show M.numIs (num M i) (M.numOf (.int 0)) = decide (i = 0) from num_is (n := 0) hi (Nat.zero_le _), numIs_of_view (view_num hi) M.laws.numView_negZero]
  exact Bool.or_false _

theorem num_same {i n : Nat} (hi : i ≤ most) (hn : n ≤ most) : compared .strict (Val.num (num M i) : Value M) (.num (num M n)) = decide (i = n) := by
  have nan (i : Nat) (hi : i ≤ most) : M.numIs (num M i) M.numNaN = false := by rw [numIs_of_view (view_num hi) M.laws.numView_nan]; rfl
  show (true && (!M.numIs (num M i) M.numNaN && !M.numIs (num M n) M.numNaN && (M.numIs (num M i) (num M n) || (isZero (num M i) && isZero (num M n))))) = _
  rw [nan i hi, nan n hn, num_is hi hn, num_zero hi, num_zero hn]
  by_cases e : i = n
  · subst e; simp
  · simp only [e, decide_false, Bool.false_or, Bool.not_false, Bool.true_and]
    rw [Bool.and_eq_false_iff]
    by_cases hz : i = 0
    · exact .inr (decide_eq_false fun h => e (hz.trans h.symm))
    · exact .inl (decide_eq_false hz)

/-! ## What a round computes -/

/-- The values of a round: two places in the text, what was written until now, and the text. -/
def values (M : Model) (index last : Nat) (html text : M.Str) : List (Value M) := [.num (num M index), .num (num M last), .str html, .str text]

section
variable {index last : Nat} {html text : M.Str} {us : List Nat}

theorem gives_value {op : Op} {args : List Atom} {vs ws : List (Value M)} {w : Value M} (ha : (Atoms.of args).values vs = some ws) (hv : op.value ws = some w) : (gives op args).value vs = some w := by
  unfold gives Atom.value
  rw [ha]; exact hv

theorem values_one {a : Atom} {vs : List (Value M)} {v : Value M} (h : a.value vs = some v) : (Atoms.of [a]).values vs = some [v] := by
  show (match a.value vs, some [] with | some w, some ws => some (w :: ws) | _, _ => none) = _
  rw [h]

theorem values_cons {a : Atom} {as : List Atom} {vs ws : List (Value M)} {v : Value M} (h : a.value vs = some v) (hs : (Atoms.of as).values vs = some ws) : (Atoms.of (a :: as)).values vs = some (v :: ws) := by
  show (match a.value vs, (Atoms.of as).values vs with | some w, some ws => some (w :: ws) | _, _ => none) = _
  rw [h, hs]

/-- A place as an integer. -/
theorem place_value {a : Atom} {vs : List (Value M)} {i : Nat} (h : a.value vs = some (.num (num M i))) (hi : i ≤ most) : (gives .toMath [a]).value vs = some (.math (.int i)) :=
  gives_value (values_one h) (by show (M.numMath (num M i)).map _ = _; rw [numMath_whole (view_num hi)]; rfl)

theorem unit_value (hi : index ≤ most) : unit.value (values M index last html text) = some (.math (.int ((M.strUnits text)[index]?.getD 0 : Nat))) :=
  gives_value (values_cons rfl (values_one (place_value (a := .at 0) rfl hi))) rfl

theorem next_value (hi : index + 1 ≤ most) : next.value (values M index last html text) = some (.num (num M (index + 1))) :=
  gives_value (values_cons rfl (values_one rfl)) (congrArg (fun x => some (Val.num x)) (num_next hi))

/-- A text is as long as it has code units, and a place behind it is the end of it. -/
theorem inside (hi : index ≤ most) (few : (M.strUnits text).length ≤ most) : Op.value (M := M) .less [.num (num M index), .num (M.numOf (.int (M.strLength text)))] = some (.bool (decide (index < (M.strUnits text).length))) := by
  rw [M.laws.strLength_eq]
  exact congrArg (fun b => some (Val.bool b)) (num_less hi few)

end

/-! ## One round -/

/-- A place where the next round begins: what the code unit there makes of the values. -/
def step (M : Model) (text : M.Str) (index last : Nat) (html : List Nat) (u : Nat) : List Nat × Nat :=
  let us := M.strUnits text
  if isEscaped u then (html ++ (us.take index).drop last ++ escapeUnit u, index + 1) else (html, last)

section
variable {index last u : Nat} {html text : M.Str}

/-- Some texts one after the other. -/
theorem units_concat (ss : List M.Str) : M.strUnits (Prim.concatAll 64 ss) = EcmaEngine.StringCorrect.unitsOfAll ss := EcmaEngine.StringCorrect.concatAll_units 64 ss

theorem keep_goes (hi : index + 1 ≤ most) : keep.goes (values M index last html text) = some (.again [.num (num M (index + 1)), .num (num M last), .str html]) := by
  show ((Atoms.of [next, .at 1, .at 2]).values (values M index last html text)).map Went.again = _
  rw [values_cons (next_value hi) (values_cons rfl (values_one rfl))]; rfl

/-- What stands in the place of a character is put behind the text before it. -/
theorem put_goes {s : String} (hi : index + 1 ≤ most) (order : last ≤ index) (small : ∀ v ∈ s.toList.map Char.toNat, v < 65536) :
    ∃ t : M.Str, M.strUnits t = M.strUnits html ++ ((M.strUnits text).take index).drop last ++ s.toList.map Char.toNat ∧
      (put s).goes (values M index last html text) = some (.again [.num (num M (index + 1)), .num (num M (index + 1)), .str t]) := by
  have hi' : index ≤ most := Nat.le_of_succ_le hi
  have hl : last ≤ most := Nat.le_trans order hi'
  have asks : (put s).goes (values M index last html text) = (match decide (index = last) with
      | true => (Round.again (.of [next, next, gives .concat [.at 2, .text (s.toList.map Char.toNat)]])).goes (values M index last html text)
      | false => (Round.again (.of [next, next, gives .concat [.at 2, gives .part [.at 3, gives .toMath [.at 1], gives .toMath [.at 0]], .text (s.toList.map Char.toNat)]])).goes (values M index last html text)) := by
    unfold put
    refine (Round.goes_ask (ws := [.num (num M index), .num (num M last)]) (b := decide (index = last)) (values_cons rfl (values_one rfl)) ?_).trans (by cases decide (index = last) <;> rfl)
    exact congrArg (fun b => some (Val.bool b)) (num_same hi' hl)
  rw [asks]
  by_cases e : index = last
  · subst e
    refine ⟨Prim.concatAll 64 [html, M.strOfUnits (s.toList.map Char.toNat)], ?_, ?_⟩
    · rw [units_concat, List.drop_eq_nil_of_le (List.length_take_le _ _), List.append_nil]
      show M.strUnits html ++ (M.strUnits _ ++ []) = _
      rw [List.append_nil, M.laws.strUnits_of _ small]
    · rw [decide_eq_true rfl]
      show ((Atoms.of _).values (values M index index html text)).map Went.again = _
      rw [values_cons (next_value hi) (values_cons (next_value hi) (values_one (gives_value (ws := [.str html, .str (M.strOfUnits (s.toList.map Char.toNat))]) (values_cons rfl (values_one rfl)) rfl)))]
      rfl
  · refine ⟨Prim.concatAll 64 [html, M.strSub text last index, M.strOfUnits (s.toList.map Char.toNat)], ?_, ?_⟩
    · rw [units_concat]
      show M.strUnits html ++ (M.strUnits _ ++ (M.strUnits _ ++ [])) = _
      rw [List.append_nil, M.laws.strUnits_of _ small, M.laws.strUnits_sub, List.append_assoc]
    · rw [decide_eq_false e]
      show ((Atoms.of _).values (values M index last html text)).map Went.again = _
      have part : (gives .part [.at 3, gives .toMath [.at 1], gives .toMath [.at 0]]).value (values M index last html text) = some (.str (M.strSub text last index)) :=
        gives_value (values_cons rfl (values_cons (place_value (a := .at 1) rfl hl) (values_one (place_value (a := .at 0) rfl hi')))) rfl
      rw [values_cons (next_value hi) (values_cons (next_value hi) (values_one (gives_value (values_cons rfl (values_cons part (values_one rfl))) rfl)))]
      rfl

/-- Where a question about the code unit leads. -/
theorem below_goes {n : Int} {yes no : Round} (hi : index ≤ most) (hu : (M.strUnits text)[index]? = some u) :
    (below n yes no).goes (values M index last html text) = if (u : Int) < n then yes.goes (values M index last html text) else no.goes (values M index last html text) := by
  unfold below
  refine (Round.goes_ask (ws := [.math (.int u), .math (.int n)]) (b := decide ((u : Int) < n)) (values_cons ?_ (values_one rfl)) rfl).trans ?_
  · rw [unit_value hi, hu]; rfl
  · by_cases h : (u : Int) < n
    · rw [decide_eq_true h, ite_eq_left h]
    · rw [decide_eq_false h, ite_eq_right h]

/-- One round inside the text. -/
theorem round_goes (few : (M.strUnits text).length ≤ most) (hu : (M.strUnits text)[index]? = some u) (order : last ≤ index) :
    ∃ t : M.Str, M.strUnits t = (step M text index last (M.strUnits html) u).1 ∧
      round.goes (values M index last html text) = some (.again [.num (num M (index + 1)), .num (num M (step M text index last (M.strUnits html) u).2), .str t]) := by
  have lt : index < (M.strUnits text).length := (List.getElem?_eq_some_iff.1 hu).1
  have hi : index + 1 ≤ most := Nat.le_trans lt few
  have hi' : index ≤ most := Nat.le_of_succ_le hi
  -- the index is in the text
  have first : round.goes (values M index last html text) = (below 34 keep (below 35 (put "&quot;") (below 38 keep (below 39 (put "&amp;") (below 40 (put "&#x27;")
      (below 60 keep (below 61 (put "&lt;") (below 62 keep (below 63 (put "&gt;") keep))))))))).goes (values M index last html text) := by
    unfold round
    have length : (gives .toNumber [gives .length [.at 3]]).value (values M index last html text) = some (.num (M.numOf (.int (M.strLength text)))) := gives_value (values_one (gives_value (values_one rfl) rfl)) rfl
    refine (Round.goes_ask (ws := [.num (num M index), .num (M.numOf (.int (M.strLength text)))]) (b := true) (values_cons rfl (values_one length)) ?_)
    rw [inside hi' few, decide_eq_true lt]
  rw [first]
  simp only [below_goes hi' hu]
  have stays (h : isEscaped u = false) : ∃ t : M.Str, M.strUnits t = (step M text index last (M.strUnits html) u).1 ∧
      keep.goes (values M index last html text) = some (.again [.num (num M (index + 1)), .num (num M (step M text index last (M.strUnits html) u).2), .str t]) := by
    unfold step; rw [h]; exact ⟨html, rfl, keep_goes hi⟩
  have puts {s : String} (h : isEscaped u = true) (e : escapeUnit u = s.toList.map Char.toNat) (small : ∀ v ∈ s.toList.map Char.toNat, v < 65536) :
      ∃ t : M.Str, M.strUnits t = (step M text index last (M.strUnits html) u).1 ∧
        (put s).goes (values M index last html text) = some (.again [.num (num M (index + 1)), .num (num M (step M text index last (M.strUnits html) u).2), .str t]) := by
    unfold step; rw [h, ite_eq_left rfl]
    obtain ⟨t, ht, hg⟩ := put_goes (html := html) (s := s) hi order small
    exact ⟨t, by rw [ht, e], hg⟩
  have plain (h₁ : u ≠ 0x22) (h₂ : u ≠ 0x26) (h₃ : u ≠ 0x27) (h₄ : u ≠ 0x3C) (h₅ : u ≠ 0x3E) : isEscaped u = false := by
    simp only [isEscaped, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
  split
  · exact stays (plain (by omega) (by omega) (by omega) (by omega) (by omega))
  split
  · obtain rfl : u = 0x22 := by omega
    exact puts (by decide) (by decide) (by decide)
  split
  · exact stays (plain (by omega) (by omega) (by omega) (by omega) (by omega))
  split
  · obtain rfl : u = 0x26 := by omega
    exact puts (by decide) (by decide) (by decide)
  split
  · obtain rfl : u = 0x27 := by omega
    exact puts (by decide) (by decide) (by decide)
  split
  · exact stays (plain (by omega) (by omega) (by omega) (by omega) (by omega))
  split
  · obtain rfl : u = 0x3C := by omega
    exact puts (by decide) (by decide) (by decide)
  split
  · exact stays (plain (by omega) (by omega) (by omega) (by omega) (by omega))
  split
  · obtain rfl : u = 0x3E := by omega
    exact puts (by decide) (by decide) (by decide)
  · exact stays (plain (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Behind the text the loop is left. -/
theorem round_leaves (few : (M.strUnits text).length ≤ most) : round.goes (values M (M.strUnits text).length last html text) =
    some (.left [.num (num M (M.strUnits text).length), .num (num M last), .str html]) := by
  unfold round
  have length : (gives .toNumber [gives .length [.at 3]]).value (values M (M.strUnits text).length last html text) = some (.num (M.numOf (.int (M.strLength text)))) :=
    gives_value (values_one (gives_value (values_one rfl) rfl)) rfl
  refine (Round.goes_ask (ws := [.num (num M (M.strUnits text).length), .num (M.numOf (.int (M.strLength text)))]) (b := false) (values_cons rfl (values_one length)) ?_).trans ?_
  · rw [inside few few, decide_eq_false (Nat.lt_irrefl _)]
  · show ((Atoms.of [.at 0, .at 1, .at 2]).values (values M (M.strUnits text).length last html text)).map Went.left = _
    rw [values_cons rfl (values_cons rfl (values_one rfl))]; rfl

end

/-! ## All rounds -/

/-- What is so where a round begins: what was written is the text up to the last character that was escaped, and `last` is how far that is. -/
structure Until (M : Model) (text : M.Str) (index last : Nat) (html : M.Str) : Prop where
  inside : index ≤ (M.strUnits text).length
  last : last = behindLast ((M.strUnits text).take index)
  html : M.strUnits html = escapedFront ((M.strUnits text).take index)

section
variable {index last u : Nat} {html text : M.Str}

theorem Until.next (h : Until M text index last html) (hu : (M.strUnits text)[index]? = some u) {t : M.Str} (ht : M.strUnits t = (step M text index last (M.strUnits html) u).1) :
    Until M text (index + 1) (step M text index last (M.strUnits html) u).2 t := by
  have lt : index < (M.strUnits text).length := (List.getElem?_eq_some_iff.1 hu).1
  have more : (M.strUnits text).take (index + 1) = (M.strUnits text).take index ++ [u] := by rw [List.take_add_one, hu]; rfl
  have size : ((M.strUnits text).take index).length = index := by rw [List.length_take]; omega
  refine ⟨lt, ?_, ?_⟩
  · rw [more, behindLast_snoc, size]
    unfold step
    cases isEscaped u with
    | true => rfl
    | false => exact h.last
  · rw [more, escapedFront_snoc, ht]
    unfold step
    cases isEscaped u with
    | true => rw [ite_eq_left rfl, ite_eq_left rfl, h.html, h.last]
    | false => rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; exact h.html

/-- spec 028 DEC-5: from there the loop goes on to the end of the text. -/
theorem goes_on (few : (M.strUnits text).length ≤ most) : ∀ (n : Nat) {index last : Nat} {html : M.Str}, (M.strUnits text).length - index = n → Until M text index last html →
    ∃ t : M.Str, M.strUnits t = escapedFront (M.strUnits text) ∧ roundsOf (fun ws => round.goes (ws ++ [.str text])) (n + 1) [.num (num M index), .num (num M last), .str html] =
      some [.num (num M (M.strUnits text).length), .num (num M (behindLast (M.strUnits text))), .str t]
  | 0, index, last, html, hn, h => by
    obtain rfl : index = (M.strUnits text).length := by have := h.inside; omega
    have all : (M.strUnits text).take (M.strUnits text).length = M.strUnits text := List.take_length
    refine ⟨html, by rw [h.html, all], ?_⟩
    have last_ := h.last
    rw [all] at last_
    subst last_
    exact roundsOf_left (round := fun ws => round.goes (ws ++ [.str text])) (vs := [.num (num M (M.strUnits text).length), .num (num M (behindLast (M.strUnits text))), .str html]) (round_leaves few)
  | n + 1, index, last, html, hn, h => by
    have lt : index < (M.strUnits text).length := by omega
    have hu : (M.strUnits text)[index]? = some (M.strUnits text)[index] := List.getElem?_eq_getElem lt
    have order : last ≤ index := by
      rw [h.last]; exact Nat.le_trans (behindLast_le _) (List.length_take_le _ _)
    obtain ⟨t, ht, hg⟩ := round_goes (html := html) few hu order
    obtain ⟨t', ht', hr⟩ := goes_on few n (index := index + 1) (by omega) (h.next hu ht)
    exact ⟨t', ht', (roundsOf_again (round := fun ws => round.goes (ws ++ [.str text])) (vs := [.num (num M index), .num (num M last), .str html]) hg).trans hr⟩

/-- spec 028 DEC-5, spec 031 FR7: what the loop of React DOM leaves for a text, when it begins at a place before which nothing is escaped. `html` is the text as HTML has it up to the last character
that was escaped, and `lastIndex` is how far that is. So `html` with the rest of the text is the whole of it (`escapedFront_rest`). -/
theorem escapes {empty : M.Str} (few : (M.strUnits text).length ≤ most) (hi : index ≤ (M.strUnits text).length) (plain : ∀ u ∈ (M.strUnits text).take index, isEscaped u = false)
    (none_ : M.strUnits empty = []) : ∃ t : M.Str, M.strUnits t ++ (M.strUnits text).drop (behindLast (M.strUnits text)) = escapeUnits (M.strUnits text) ∧
      let vs : List (Value M) := [.num (num M index), .num (num M 0), .str empty, .str text]
      (Op.rounds round 3 0).value vs = some (.num (num M (M.strUnits text).length)) ∧ (Op.rounds round 3 1).value vs = some (.num (num M (behindLast (M.strUnits text)))) ∧
        (Op.rounds round 3 2).value vs = some (.str t) := by
  have none_last : ∀ us : List Nat, (∀ u ∈ us, isEscaped u = false) → behindLast us = 0 := by
    intro us
    induction us with
    | nil => exact fun _ => rfl
    | cons v us ih =>
      intro h
      unfold behindLast
      rw [ih fun u hu => h u (List.mem_cons_of_mem _ hu), h v List.mem_cons_self]; rfl
  have begins : Until M text index 0 empty := by
    refine ⟨hi, (none_last _ plain).symm, ?_⟩
    rw [none_]; unfold escapedFront; rw [none_last _ plain]; rfl
  obtain ⟨t, ht, hr⟩ := goes_on few _ rfl begins
  refine ⟨t, by rw [ht]; exact escapedFront_rest _, ?_⟩
  have gives (i : Nat) := Op.rounds_value (round := round) (vars := 3) (i := i) (vs := [.num (num M index), .num (num M 0), .str empty, .str text]) hr
  exact ⟨gives 0, gives 1, gives 2⟩

end

/-! ## From the first match on -/

/-- The five characters, as `exec` looks for them with `/["'&<>]/`: where the set begins and where it ends, one after the other. -/
def five : Chars := [0x22, 0x23, 0x26, 0x28, 0x3C, 0x3D, 0x3E, 0x3F]

theorem five_escaped (u : Nat) : five.contains u = isEscaped u := by
  by_cases h : u < 64
  · have each : ∀ u < 64, five.contains u = isEscaped u := by decide
    exact each u h
  · have out : five.contains u = false := by
      have no {p : Nat} (hp : p ≤ 64) : Nat.blt u p = false := Bool.eq_false_iff.2 fun e => by have := Nat.blt_eq.mp e; omega
      simp only [five, Chars.contains, Chars.has, no (p := 0x22) (by decide), no (p := 0x23) (by decide), no (p := 0x26) (by decide), no (p := 0x28) (by decide), no (p := 0x3C) (by decide),
        no (p := 0x3D) (by decide), no (p := 0x3E) (by decide), no (p := 0x3F) (by decide)]
      rfl
    have plain : isEscaped u = false := by simp only [isEscaped, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
    rw [out, plain]

/-- Before the first of them none is escaped. -/
theorem before_first : ∀ (us : List Nat), ∀ u ∈ us.take (firstOf five us), isEscaped u = false
  | [], _, h => by cases h
  | v :: us, u, h => by
    unfold firstOf at h
    rw [five_escaped] at h
    cases hv : isEscaped v with
    | true => rw [hv] at h; cases h
    | false =>
      rw [hv] at h
      rcases List.mem_cons.1 (show u ∈ v :: us.take (firstOf five us) from h) with rfl | h
      · exact hv
      · exact before_first us u h

/-- spec 031 FR7: the loop of React DOM from the first character that it escapes on. Behind it `html`, and what is left of the text, are the text as HTML has it. -/
theorem escapes_from_first {text empty : M.Str} (few : (M.strUnits text).length ≤ most) (none_ : M.strUnits empty = []) :
    ∃ t : M.Str, M.strUnits t ++ (M.strUnits text).drop (behindLast (M.strUnits text)) = escapeUnits (M.strUnits text) ∧
      let vs : List (Value M) := [.num (num M (firstOf five (M.strUnits text))), .num (num M 0), .str empty, .str text]
      (Op.rounds round 3 0).value vs = some (.num (num M (M.strUnits text).length)) ∧ (Op.rounds round 3 1).value vs = some (.num (num M (behindLast (M.strUnits text)))) ∧
        (Op.rounds round 3 2).value vs = some (.str t) :=
  escapes few (firstOf_le five _) (before_first _) none_

end Facts.EscapeRound
