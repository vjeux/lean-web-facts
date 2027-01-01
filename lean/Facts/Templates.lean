import Facts.Comes

/-!
# What a loop over a list writes

`products.map(p => "<li>" + p + "</li>").join("")` and a loop that adds to a text write the same: for each element the same pieces, one element after the other. `Template` is that text before
the list is known, and `Template.text` says what it is for a list: code units, by a function that knows of no machine and no store. So a script can be proved to write it on one side, and
something else, such as machine code, on the other (spec 028 DEC-5).

`all_rounds` is the induction: when one round leads from what was written before to that and what the element adds, then the whole loop leads to that and what all elements add. It is about one
script alone, so two loops in one script can come to the same as one loop in another.
-/

namespace Facts

open Ecma Ecma.Machine

/-! ## What is written -/

/-- A piece of what is written for one element: a text that is always the same, or the element itself. -/
inductive Piece where
  | always (us : List Nat)
  | element
deriving DecidableEq, Repr

/-- What a piece is for an element. -/
def Piece.text (x : List Nat) : Piece → List Nat
  | .always us => us
  | .element => x

/-- What is written for one element, piece by piece. -/
def textOfRound (ps : List Piece) (x : List Nat) : List Nat := ps.flatMap (Piece.text x)

/-- What is written for a list of texts: something before it, the pieces for each element, with a separator between two elements, and something behind it. -/
structure Template where
  before : List Nat := []
  round : List Piece
  separator : List Nat := []
  behind : List Nat := []
deriving DecidableEq, Repr

/-- What it is for a list. -/
def Template.text (t : Template) (xs : List (List Nat)) : List Nat := t.before ++ t.separator.intercalate (xs.map (textOfRound t.round)) ++ t.behind

theorem intercalate_nothing : ∀ yss : List (List Nat), ([] : List Nat).intercalate yss = yss.flatten
  | [] => rfl
  | [_] => by simp [List.intercalate, List.intersperse]
  | a :: b :: yss => by
    have ih := intercalate_nothing (b :: yss)
    simp only [List.intercalate, List.intersperse, List.flatten_cons, List.nil_append] at ih ⊢
    rw [ih]

/-- Without a separator it is what each element adds, one after the other. -/
theorem Template.text_plain (before behind : List Nat) (round : List Piece) (xs : List (List Nat)) :
    (Template.mk before round [] behind).text xs = before ++ xs.flatMap (textOfRound round) ++ behind := by
  rw [Template.text, intercalate_nothing, List.flatMap_def]

/-! ## One form for the same pieces -/

/-- Pieces where texts that are side by side are one, and none is empty. -/
def Piece.gathered : List Piece → List Piece
  | [] => []
  | .element :: ps => .element :: gathered ps
  | .always us :: ps => match us, gathered ps with
    | us, .always vs :: qs => .always (us ++ vs) :: qs
    | [], qs => qs
    | us, qs => .always us :: qs

/-- They write the same. So pieces that are put together in another way, such as `"<" + "li>"`, can be compared by this form. -/
theorem Piece.gathered_text (x : List Nat) : ∀ ps : List Piece, textOfRound (Piece.gathered ps) x = textOfRound ps x
  | [] => rfl
  | .element :: ps => congrArg (x ++ ·) (gathered_text x ps)
  | .always us :: ps => by
    have ih := gathered_text x ps
    have whole (us : List Nat) (ps : List Piece) : textOfRound (.always us :: ps) x = us ++ textOfRound ps x := rfl
    rw [whole, ← ih]
    simp only [Piece.gathered]
    split
    · next vs qs e => rw [e, whole, whole]; exact List.append_assoc _ vs _
    · rfl
    · exact whole _ _

/-- spec 028 DEC-5: the same pieces in this form write the same, for every list. -/
theorem Template.same {s t : Template} (before : s.before = t.before) (separator : s.separator = t.separator) (behind : s.behind = t.behind)
    (round : Piece.gathered s.round = Piece.gathered t.round) (xs : List (List Nat)) : s.text xs = t.text xs := by
  have each : textOfRound s.round = textOfRound t.round := funext fun x => by rw [← Piece.gathered_text x s.round, round, Piece.gathered_text]
  rw [Template.text, Template.text, before, separator, behind, each]

/-! ## All rounds of a loop -/

section
variable {M : Model} {P : Machine.Program} {H : HostOps M} {α β : Type}

/-- spec 028 DEC-5: a run that has `b` at the beginning of round `k`, and comes to the next round with `add b x` for the element `x` of this one, goes through all rounds. `At k b c` says that
the configuration `c` is the beginning of round `k`, with `b`. -/
theorem all_rounds {At : Nat → β → Config M H → Prop} {add : β → α → β} {xs : List α}
    (each : ∀ (k : Nat) (x : α) (b : β) (c : Config M H), xs[k]? = some x → At k b c → ∃ d, Comes P H c d ∧ At (k + 1) (add b x) d) {b : β} {c : Config M H} (h : At 0 b c) :
    ∃ d, Comes P H c d ∧ At xs.length (xs.foldl add b) d := by
  have from_ : ∀ (ys : List α) (k : Nat) (b : β) (c : Config M H), xs.drop k = ys → At k b c → k ≤ xs.length → ∃ d, Comes P H c d ∧ At xs.length (ys.foldl add b) d := by
    intro ys
    induction ys with
    | nil =>
      intro k b c hy hc hk
      have : k = xs.length := Nat.le_antisymm hk (List.drop_eq_nil_iff.1 hy)
      exact ⟨c, .here, this ▸ hc⟩
    | cons y ys ih =>
      intro k b c hy hc _
      have here : xs[k]? = some y := by rw [← List.head?_drop, hy]; rfl
      obtain ⟨d, hd, next⟩ := each k y b c here hc
      obtain ⟨e, he, last⟩ := ih (k + 1) (add b y) d (by rw [← List.tail_drop, hy]; rfl) next (List.getElem?_eq_some_iff.1 here).1
      exact ⟨e, hd.trans he, last⟩
  exact from_ xs 0 b c rfl h (Nat.zero_le _)

/-- A loop that adds to a text writes what each element adds, one after the other. -/
theorem foldl_text (g : α → List Nat) : ∀ (xs : List α) (us : List Nat), xs.foldl (fun us x => us ++ g x) us = us ++ xs.flatMap g
  | [], us => (List.append_nil us).symm
  | x :: xs, us => by rw [List.foldl_cons, foldl_text g xs, List.flatMap_cons, List.append_assoc]

/-- A loop that puts one more element into a list in each round makes the list of them, as `map` does. -/
theorem foldl_list {γ : Type} (g : α → γ) : ∀ (xs : List α) (ys : List γ), xs.foldl (fun ys x => ys ++ [g x]) ys = ys ++ xs.map g
  | [], ys => (List.append_nil ys).symm
  | x :: xs, ys => by rw [List.foldl_cons, foldl_list g xs, List.map_cons, List.append_assoc]; rfl

/-- So one loop that makes a list and another one that puts its texts together write what one loop writes that adds to a text. -/
theorem two_loops (g : α → List Nat) (xs : List α) :
    (xs.foldl (fun ys x => ys ++ [g x]) []).foldl (fun us y => us ++ y) [] = xs.foldl (fun us x => us ++ g x) [] := by
  rw [foldl_list, foldl_text g]
  have := foldl_text (fun y : List Nat => y) (xs.map g) []
  rw [List.nil_append, this, List.flatMap_map]

end

end Facts
