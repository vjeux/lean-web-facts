import EcmaEngine.StringCorrect
import Facts.Bounds
import Facts.Digits
import Facts.Lengths
import Facts.Trimming
import Facts.Within

/-!
# The unknowns of a run

Some unknowns are free: nothing is known of them but their shape, such as the count of a page after any number of clicks. The others are terms: an operation of unknowns
that came before, such as that count plus 1, or the text of it. Two runs that compute the same term have the same value there, whatever the free ones are. `Term.fits`
checks a table of terms, and then the values of the free ones give the values of all (spec 025 FR4). Who made the table doesn't matter. A free unknown is a value of the language,
since it comes from outside. A term can be a mathematical value, too, and then it has a mark in the place of a Symbol.
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model}

/-! ## The shape of what an operation gives -/

/-- How many code units some Strings have together at most. -/
def mostTogether : List Shape → Option Nat
  | [] => some 0
  | .string n :: ss => (mostTogether ss).map (n + ·)
  | _ :: _ => none

/-- How many code units of a String with `most` at most are between two places, the first one not before `l` and the second one not behind `m`. -/
def mostBetween (most : Nat) (l m : Option Int) : Nat :=
  match m with
  | some m => min most (m.toNat - (l.getD 0).toNat)
  | none => most

/-- What is known of the value that an operation gives, from what is known of its arguments. -/
def Op.shape : Op → List Shape → Option Shape
  | .sum, [a, b] => a.sum b
  | .product, [a, b] => a.product b
  | .quotient, [a, b] => a.someNumber b
  | .remainder, [a, b] => a.remainder b
  | .bits op, [a, b] => a.bits op b
  | .minus, [a] => a.minus
  | .bitNot, [a] => a.bitNot
  | .rounded _, [a] => a.rounded
  | .magnitude, [a] => a.magnitude
  | .root, [a] => if a.isNumber then some .number else none
  | .text, [a] => if a.isNumber then some (.string 100) else none
  | .concat, ss => (mostTogether ss).map .string
  | .length, [.string most] => some (.integer (some 0) (some most))
  | .part, [.string most, .integer l _, .integer _ m] => some (.string (mostBetween most l m))
  | .toNumber, [.integer l m] => some (.numberOf l m)
  | .toMath, [.whole l m] => some (.integer l m)
  | .trim _, [.string most] => some (.string most)
  | _, _ => none

/-- Each value has the shape at its place. -/
inductive HaveShapes : List Shape → List (Value M) → Prop where
  | nil : HaveShapes [] []
  | cons {s : Shape} {ss : List Shape} {v : Value M} {vs : List (Value M)} (h : s.Has v) (hs : HaveShapes ss vs) : HaveShapes (s :: ss) (v :: vs)

theorem strings_most : ∀ {ss : List Shape} {vs : List (Value M)} {n : Nat}, HaveShapes ss vs → mostTogether ss = some n →
    ∃ ts, strings vs = some ts ∧ (EcmaEngine.StringCorrect.unitsOfAll ts).length ≤ n
  | _, _, _, .nil, h => by cases h; exact ⟨[], rfl, Nat.le_refl _⟩
  | _, _, n, .cons (s := s) (ss := ss) hv hs, h => by
    cases hv with
    | @string most t ht =>
      simp only [mostTogether, Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      obtain ⟨ts, hts, hl⟩ := strings_most hs hm
      refine ⟨t :: ts, by simp only [strings, hts, Option.map_some], ?_⟩
      rw [EcmaEngine.StringCorrect.unitsOfAll, List.flatMap_cons, List.length_append, ← M.laws.strLength_eq]
      exact Nat.add_le_add ht hl
    | _ => cases h

/-- spec 025 FR4: an operation gives a value of the shape that is said of it. -/
theorem Op.shape_sound {op : Op} {ss : List Shape} {vs : List (Value M)} {s : Shape} (h : HaveShapes ss vs) (hs : op.shape ss = some s) :
    ∃ w, op.value vs = some w ∧ s.Has w := by
  cases op with
  | sum | product | quotient | remainder | bits =>
    rcases h with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, h⟩⟩⟩ <;> first
      | (cases hs; done)
      | exact Shape.sum_sound h₁ h₂ hs
      | exact Shape.product_sound h₁ h₂ hs
      | exact Shape.remainder_sound h₁ h₂ hs
      | exact Shape.bits_sound h₁ h₂ hs
      | exact someNumber_sound (fun _ _ => rfl) h₁ h₂ hs
  | minus | bitNot | rounded | magnitude =>
    rcases h with _ | ⟨h₁, _ | ⟨h₂, h⟩⟩ <;> first
      | (cases hs; done)
      | exact Shape.minus_sound h₁ hs
      | exact Shape.bitNot_sound h₁ hs
      | exact Shape.rounded_sound h₁ hs
      | exact Shape.magnitude_sound h₁ hs
  | root =>
    rcases h with _ | ⟨h₁, _ | ⟨h₂, h⟩⟩ <;> first
      | (cases hs; done)
      | skip
    simp only [Op.shape] at hs
    split at hs <;> cases hs
    next hn =>
    obtain ⟨x, rfl⟩ := isNumber_has hn h₁
    exact ⟨_, rfl, .number _⟩
  | text =>
    rcases h with _ | ⟨h₁, _ | ⟨h₂, h⟩⟩ <;> first
      | (cases hs; done)
      | skip
    simp only [Op.shape] at hs
    split at hs <;> cases hs
    next hn =>
    obtain ⟨x, rfl⟩ := isNumber_has hn h₁
    refine ⟨_, rfl, .string _ ?_⟩
    have := numberUnits_short x
    rw [M.laws.strLength_eq, M.laws.strUnits_of _ this.2]
    exact this.1
  | concat =>
    simp only [Op.shape, Option.map_eq_some_iff] at hs
    obtain ⟨n, hn, rfl⟩ := hs
    obtain ⟨ts, hts, hl⟩ := strings_most h hn
    refine ⟨.str (Prim.concatAll 64 ts), by simp only [Op.value, hts, Option.map_some], .string _ ?_⟩
    rw [M.laws.strLength_eq, EcmaEngine.StringCorrect.concatAll_units]
    exact hl
  | length =>
    cases h with
    | nil => cases hs
    | cons h₁ h => cases h with
      | nil => cases h₁ with
        | string s hl => cases hs; exact ⟨_, rfl, .integer _ (liesIn_iff.2 ⟨fun _ e => by cases e; exact Int.natCast_nonneg _, fun _ e => by cases e; exact Int.ofNat_le.2 hl⟩)⟩
        | _ => cases hs
      | cons h₂ h => cases h₁ <;> cases hs
  | part =>
    cases h with
    | nil => cases hs
    | cons h₁ h => cases h with
      | nil => cases h₁ <;> cases hs
      | cons h₂ h => cases h with
        | nil => cases h₁ <;> cases h₂ <;> cases hs
        | cons h₃ h => cases h with
          | nil =>
            cases h₁ with
            | string s hl => cases h₂ with
              | integer i hi => cases h₃ with
                | integer j hj =>
                  cases hs
                  refine ⟨_, rfl, .string _ ?_⟩
                  rw [M.laws.strLength_eq] at hl ⊢
                  rw [M.laws.strUnits_sub, List.length_drop, List.length_take]
                  next l _ _ m =>
                  have first : (l.getD 0).toNat ≤ i.toNat := by
                    cases l with
                    | none => exact Nat.zero_le _
                    | some l => have := (liesIn_iff.1 hi).1 l rfl; show l.toNat ≤ _; omega
                  cases m with
                  | none => unfold mostBetween; simp only; omega
                  | some m => have := (liesIn_iff.1 hj).2 m rfl; unfold mostBetween; simp only; omega
                | _ => cases hs
              | _ => cases hs
            | _ => cases hs
          | cons h₄ h => cases h₁ <;> cases h₂ <;> cases h₃ <;> cases hs
  | toNumber =>
    cases h with
    | nil => cases hs
    | cons h₁ h => cases h with
      | nil => cases h₁ with
        | integer n hn => cases hs; exact ⟨_, rfl, numberOf_has hn (M.laws.numView_of (.int n) n rfl)⟩
        | _ => cases hs
      | cons h₂ h => cases h₁ <;> cases hs
  | toMath =>
    cases h with
    | nil => cases hs
    | cons h₁ h => cases h with
      | nil => cases h₁ with
        | whole x n hn hx => cases hs; exact ⟨.math (.int n), by simp only [Op.value, numMath_whole hx, Option.map_some], .integer n hn⟩
        | _ => cases hs
      | cons h₂ h => cases h₁ <;> cases hs
  | trim side =>
    cases h with
    | nil => cases hs
    | cons h₁ h => cases h with
      | nil =>
        cases h₁ with
        | string s hl => cases hs; exact ⟨_, rfl, .string _ (Nat.le_trans (trimmed_length side s) hl)⟩
        | _ => cases hs
      | cons h₂ h => cases h₁ <;> cases hs
  | isNaN | isWhole | less | same | truth => cases hs

theorem Shape.Has.isLanguageValue {s : Shape} {v : Value M} (h : s.Has v) (hs : s.isMarked = false) : v.isLanguageValue = true := by
  cases h <;> first | rfl | assumption | cases hs

/-! ## Terms -/

/-- An unknown that an operation gives, with the number of its Symbol, or of its mark when it is a mathematical value. -/
structure Term (S : Sorts) where
  ref : Ref
  op : Op
  args : List (Val S)
  shape : Shape

/-- What stands for a term in a run. -/
def Term.val {S : Sorts} (t : Term S) : Val S :=
  match t.shape.isMarked with
  | true => mark t.ref
  | false => .sym t.ref

/-- What is known of a mark by its shape, and for another shape what was known before. -/
def Shape.ofMark : Shape → OfMark → OfMark
  | .integer l m, _ => .integer l m
  | _, o => o

/-- What is known of a value: of an unknown its shape, and of a Number, a String or an integer what it is. -/
def Knowledge.shapeOf (K : Knowledge M.toSorts) : Value M → Option Shape
  | .sym r => K.shape r
  | .real x => (K.ofReal x).known
  | .math (.int n) => some (.integer (some n) (some n))
  | .num x => some (.ofNumber x)
  | .str s => some (.string (M.strLength s))
  | _ => none

def Knowledge.shapesOf (K : Knowledge M.toSorts) : List (Value M) → Option (List Shape)
  | [] => some []
  | v :: vs => match K.shapeOf v, K.shapesOf vs with
    | some s, some ss => some (s :: ss)
    | _, _ => none

section
variable [DecidableEq (Value M)]

/-- The same, and that the term is the value that its operation gives. -/
def Knowledge.also (K : Knowledge M.toSorts) (t : Term M.toSorts) : Knowledge M.toSorts where
  shape r := if (r : Nat) = t.ref ∧ t.shape.isMarked = false then some t.shape else K.shape r
  make op vs := if op = t.op ∧ vs = t.args then some t.val else K.make op vs
  marks r := if (r : Nat) = t.ref then t.shape.ofMark (K.marks r) else K.marks r
  unsaid := K.unsaid
  shared := K.shared
  stays := K.stays
  secret := K.secret
  origin r := if (r : Nat) = t.ref then some (t.op, t.args) else K.origin r
  is := K.is
  near := K.near

/-- Whether the Symbol or the mark of a term is new. -/
def Term.isNew (K : Knowledge M.toSorts) (t : Term M.toSorts) : Bool :=
  match t.shape with
  | .integer _ _ => !(K.marks t.ref).isKnown
  | .hidden => false
  | _ => (K.shape t.ref).isNone

/-- What is known of the value that an operation gives for some arguments: by their shapes, and of a concatenation by what was answered about its length, too. -/
def Knowledge.shapeOfTerm (K : Knowledge M.toSorts) (op : Op) (args : List (Value M)) : Option Shape :=
  match K.shapesOf args with
  | some ss => match op, op.shape ss with
    | .concat, some (.string most) => some (.string (K.mostOf args most))
    | _, s => s
  | none => none

/-- Whether a term fits what is known before it: its Symbol or its mark is new, its arguments are not, and it has the shape that its operation gives. -/
def Term.fits (K : Knowledge M.toSorts) (t : Term M.toSorts) : Bool := t.isNew K && decide (K.shapeOfTerm t.op t.args = some t.shape)

/-- What is known with some terms, one after the other, when each fits. -/
def Knowledge.withTerms (K : Knowledge M.toSorts) : List (Term M.toSorts) → Option (Knowledge M.toSorts)
  | [] => some K
  | t :: ts => match t.fits K with
    | true => (K.also t).withTerms ts
    | false => none

end

/-- The value of a term, when it is one of the language. -/
def Term.value (F : Filling M.toSorts) (t : Term M.toSorts) : Option (LanguageValue M.toSorts) := (t.op.value (t.args.map F.val)).bind Val.language?

/-- The value of a term, when its mark can stand for that. -/
def Term.thing (F : Filling M.toSorts) (t : Term M.toSorts) : Option (Thing M.toSorts) := (t.op.value (t.args.map F.val)).bind thing?

/-- The same filling, with the value of a term for its Symbol or its mark. -/
def Filling.also (F : Filling M.toSorts) (t : Term M.toSorts) : Filling M.toSorts where
  addr := F.addr
  shared := F.shared
  stays := F.stays
  addr_inj := F.addr_inj
  unknown r := if (r : Nat) = t.ref ∧ t.shape.isMarked = false then t.value F else F.unknown r
  marks r := if (r : Nat) = t.ref ∧ t.shape.isMarked = true then t.thing F else F.marks r
  unsaid := F.unsaid
  secret := F.secret

def Filling.withTerms (F : Filling M.toSorts) (ts : List (Term M.toSorts)) : Filling M.toSorts := ts.foldl Filling.also F

/-- Whether the unknowns alone say what a filling makes of a value: of an unknown, a Number, a String or a Boolean. -/
def Knowledge.settled (K : Knowledge M.toSorts) : Value M → Bool
  | .bool _ => true
  | v => (K.shapeOf v).isSome

/-- What is made has arguments of which something is known, and so has the result. -/
def Knowledge.Closed (K : Knowledge M.toSorts) : Prop := ∀ op vs v, K.make op vs = some v → (K.shapesOf vs).isSome = true ∧ K.settled v = true

variable {F G : Filling M.toSorts} {K : Knowledge M.toSorts}

theorem shapeOf_has (hF : F.Knows K) {v : Value M} {s : Shape} (h : K.shapeOf v = some s) : s.Has (F.val v) := by
  cases v with
  | sym r => exact hF.val_has (v := .sym _) h
  | real x =>
    refine hF.val_has (v := .real x) ?_
    have h : (K.ofReal x).known = some s := h
    show (K.ofReal x).shape = some s
    revert h
    cases K.ofReal x <;> first | exact id | exact nofun
  | math m => cases m <;> cases h; exact .integer _ (liesIn_self _)
  | num x => cases h; exact Shape.ofNumber_has x
  | str s => cases h; exact .string _ (Nat.le_refl _)
  | _ => cases h

theorem shapesOf_have (hF : F.Knows K) : ∀ {vs : List (Value M)} {ss : List Shape}, K.shapesOf vs = some ss → HaveShapes ss (vs.map F.val)
  | [], _, h => by cases h; exact .nil
  | v :: vs, ss, h => by
    unfold Knowledge.shapesOf at h
    split at h
    · next s ts hs hts => cases h; exact .cons (shapeOf_has hF hs) (shapesOf_have hF hts)
    · cases h

theorem settled_iff {v : Value M} : K.settled v = true ↔ (∃ b, v = .bool b) ∨ (K.shapeOf v).isSome = true := by
  cases v <;> first
    | exact ⟨fun _ => .inl ⟨_, rfl⟩, fun _ => rfl⟩
    | exact ⟨.inr, fun h => h.resolve_left nofun⟩

theorem settled_of {v : Value M} {s : Shape} (h : K.shapeOf v = some s) : K.settled v = true := settled_iff.2 (.inr (by rw [h]; rfl))

/-- Two fillings that say the same of the unknowns of `K` give the same for a value of the language of which something is known. -/
theorem shapeOf_lang (hu : ∀ r, (K.shape r).isSome = true → F.unknown r = G.unknown r) (hk : ∀ r, (K.shape r).isSome = true → F.unknown r ≠ none) {v : Value M}
    (hv : v.isLanguageValue = true) (h : K.settled v = true) : F.val v = G.val v := by
  cases v with
  | sym r =>
    have h : (K.shape r).isSome = true := h
    cases hr : F.unknown r with
    | none => exact absurd hr (hk r h)
    | some w => rw [F.val_sym_unknown hr, G.val_sym_unknown ((hu r h).symm.trans hr)]
  | bool | num | str => rfl
  | real | math => cases hv
  | _ => cases h

/-- The same for each value of which something is known, when they say the same of the marks, too. Where `K` knows nothing of the marks, nothing is asked of them. -/
theorem shapeOf_val (hu : ∀ r, (K.shape r).isSome = true → F.unknown r = G.unknown r) (hk : ∀ r, (K.shape r).isSome = true → F.unknown r ≠ none)
    (hm : ∀ r, (K.marks r).isKnown = true → F.marks r = G.marks r := by exact fun _ h => Bool.noConfusion h) {v : Value M} (h : K.settled v = true) : F.val v = G.val v := by
  cases v with
  | sym r => exact shapeOf_lang hu hk rfl h
  | real x =>
    have same : F.behind x = G.behind x := by
      have h : (K.ofReal x).isKnown = true := h
      unfold Filling.behind
      unfold Knowledge.ofReal at h
      cases hx : marked x with
      | none => rfl
      | some r => rw [hx] at h; exact hm r h
    simp only [Filling.val, same]
  | bool | num | str | math => rfl
  | _ => cases h

theorem shapesOf_map (hu : ∀ r, (K.shape r).isSome = true → F.unknown r = G.unknown r) (hk : ∀ r, (K.shape r).isSome = true → F.unknown r ≠ none)
    (hm : ∀ r, (K.marks r).isKnown = true → F.marks r = G.marks r := by exact fun _ h => Bool.noConfusion h) :
    ∀ {vs : List (Value M)}, (K.shapesOf vs).isSome = true → vs.map F.val = vs.map G.val
  | [], _ => rfl
  | v :: vs, h => by
    unfold Knowledge.shapesOf at h
    split at h
    · next s ts hs hts =>
      rw [List.map_cons, List.map_cons, shapeOf_val hu hk hm (settled_of hs), shapesOf_map hu hk hm (by rw [hts]; rfl)]
    · cases h

theorem Filling.Knows.unknown_ne (hF : F.Knows K) (r : Ref) (h : (K.shape r).isSome = true) : F.unknown r ≠ none := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨w, hw, _⟩ := hF.has r s hs
  rw [hw]; exact fun e => by cases e

section
variable [DecidableEq (Value M)]

theorem isKnown_also {t : Term M.toSorts} {r : Nat} (h : (K.marks r).isKnown = true) : ((K.also t).marks r).isKnown = true := by
  show (if r = t.ref then t.shape.ofMark (K.marks r) else K.marks r).isKnown = true
  split
  · cases t.shape <;> first | exact h | rfl
  · exact h

theorem shapeOf_also {t : Term M.toSorts} {v : Value M} (h : (K.shapeOf v).isSome = true) : ((K.also t).shapeOf v).isSome = true := by
  cases v with
  | sym r =>
    show (if _ then some t.shape else _).isSome = true
    split
    · rfl
    · exact h
  | real x =>
    have h : (K.ofReal x).isKnown = true := h
    show ((K.also t).ofReal x).isKnown = true
    unfold Knowledge.ofReal at h ⊢
    cases hx : marked x with
    | none => rw [hx] at h; exact h
    | some r => rw [hx] at h; exact isKnown_also h
  | math m => cases m <;> first | rfl | cases h
  | num | str => rfl
  | _ => cases h

theorem settled_also {t : Term M.toSorts} {v : Value M} (h : K.settled v = true) : (K.also t).settled v = true := by
  rcases settled_iff.1 h with ⟨b, rfl⟩ | h
  · rfl
  · exact settled_iff.2 (.inr (shapeOf_also h))

theorem shapesOf_also {t : Term M.toSorts} : ∀ {vs : List (Value M)}, (K.shapesOf vs).isSome = true → ((K.also t).shapesOf vs).isSome = true
  | [], _ => rfl
  | v :: vs, h => by
    unfold Knowledge.shapesOf at h
    split at h
    · next s ts hs hts =>
      have h₁ := shapeOf_also (t := t) (v := v) (by rw [hs]; rfl)
      have h₂ := shapesOf_also (t := t) (vs := vs) (by rw [hts]; rfl)
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h₁
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h₂
      unfold Knowledge.shapesOf
      rw [ha, hb]; rfl
    · cases h

omit [DecidableEq (Value M)] in
/-- A term is a value of the language with a new Symbol, or an integer with a new mark. -/
theorem Term.cases {t : Term M.toSorts} (new : t.isNew K = true) {w : Value M} (hw : t.op.value (t.args.map F.val) = some w) (has : t.shape.Has w) :
    (t.shape.isMarked = false ∧ K.shape t.ref = none ∧ ∃ l : LanguageValue M.toSorts, t.value F = some l ∧ l.val = w) ∨
      ∃ a b n, t.shape = .integer a b ∧ (K.marks t.ref).isKnown = false ∧ w = .math (.int n) ∧ liesIn a b n = true := by
  have language (hm : t.shape.isMarked = false) : ∃ l : LanguageValue M.toSorts, t.value F = some l ∧ l.val = w :=
    ⟨⟨w, has.isLanguageValue hm⟩, by rw [Term.value, hw]; exact Val.language?_eq_some.2 rfl, rfl⟩
  unfold Term.isNew at new
  cases hs : t.shape with
  | number => rw [hs] at new language; exact .inl ⟨rfl, Option.isNone_iff_eq_none.1 new, language rfl⟩
  | whole => rw [hs] at new language; exact .inl ⟨rfl, Option.isNone_iff_eq_none.1 new, language rfl⟩
  | string => rw [hs] at new language; exact .inl ⟨rfl, Option.isNone_iff_eq_none.1 new, language rfl⟩
  | integer a b =>
    rw [hs] at new has
    cases has
    next n hn => exact .inr ⟨a, b, n, rfl, by simpa using new, rfl, hn⟩
  | any => rw [hs] at new language; exact .inl ⟨rfl, Option.isNone_iff_eq_none.1 new, language rfl⟩
  | hidden => rw [hs] at new; cases new

omit [DecidableEq (Value M)] in
theorem shapeOfTerm_args {op : Op} {args : List (Value M)} {s : Shape} (h : K.shapeOfTerm op args = some s) : (K.shapesOf args).isSome = true := by
  unfold Knowledge.shapeOfTerm at h
  split at h
  · next hss => rw [hss]; rfl
  · cases h

omit [DecidableEq (Value M)] in
/-- An operation gives a value of this shape. -/
theorem shapeOfTerm_sound (hF : F.Knows K) {op : Op} {args : List (Value M)} {s : Shape} (h : K.shapeOfTerm op args = some s) : ∃ w, op.value (args.map F.val) = some w ∧ s.Has w := by
  unfold Knowledge.shapeOfTerm at h
  split at h
  case h_2 => cases h
  next ss hss =>
  split at h
  · next most hs =>
    cases h
    obtain ⟨w, hw, has⟩ := Op.shape_sound (shapesOf_have hF hss) hs
    refine ⟨w, hw, ?_⟩
    cases has with
    | string s short =>
      simp only [Op.value, Option.map_eq_some_iff] at hw
      obtain ⟨ts, hts, e⟩ := hw
      cases e
      have spelled := spells_of_strings hts
      rw [M.laws.strLength_eq, EcmaEngine.StringCorrect.concatAll_units] at short
      exact .string _ (by rw [M.laws.strLength_eq, EcmaEngine.StringCorrect.concatAll_units]; exact mostOf_sound hF spelled short)
  · exact Op.shape_sound (shapesOf_have hF hss) h

/-- spec 025 FR4: with a term that fits, its value is known from the others. -/
theorem Filling.Knows.also (hF : F.Knows K) (hK : K.Closed) {t : Term M.toSorts} (ht : t.fits K = true) : (F.also t).Knows (K.also t) ∧ (K.also t).Closed := by
  simp only [Term.fits, Bool.and_eq_true] at ht
  obtain ⟨new, ht⟩ := ht
  have hs := of_decide_eq_true ht
  obtain ⟨ss, hss⟩ := Option.isSome_iff_exists.1 (shapeOfTerm_args hs)
  obtain ⟨w, hw, has⟩ := shapeOfTerm_sound hF hs
  have kind := Term.cases new hw has
  have shape (r : Ref) : (K.also t).shape r = if (r : Nat) = t.ref ∧ t.shape.isMarked = false then some t.shape else K.shape r := rfl
  have unknown (r : Ref) : (F.also t).unknown r = if (r : Nat) = t.ref ∧ t.shape.isMarked = false then t.value F else F.unknown r := rfl
  have ofMark (r : Nat) : (K.also t).marks r = if r = t.ref then t.shape.ofMark (K.marks r) else K.marks r := rfl
  have marks (r : Nat) : (F.also t).marks r = if r = t.ref ∧ t.shape.isMarked = true then t.thing F else F.marks r := rfl
  have other (r : Ref) (h : (K.shape r).isSome = true) : F.unknown r = (F.also t).unknown r := by
    rw [unknown, ite_eq_right]
    rintro ⟨e, hm⟩
    rcases kind with ⟨_, hn, _⟩ | ⟨_, _, _, e', _⟩
    · rw [show r = t.ref from e, hn] at h; cases h
    · rw [e'] at hm; cases hm
  have otherMath (r : Nat) (h : (K.marks r).isKnown = true) : F.marks r = (F.also t).marks r := by
    rw [marks, ite_eq_right]
    rintro ⟨e, hm⟩
    rcases kind with ⟨hn, _⟩ | ⟨_, _, _, _, hn, _⟩
    · rw [hn] at hm; cases hm
    · rw [e, hn] at h; cases h
  -- what stands for the term has its value, and something is known of it
  have here : (F.also t).val t.val = w ∧ (K.also t).settled t.val = true := by
    unfold Term.val
    rcases kind with ⟨hm, _, l, hl, rfl⟩ | ⟨a, b, n, e, _, rfl, _⟩
    · rw [hm]
      refine ⟨(F.also t).val_sym_unknown ((unknown t.ref).trans ((ite_eq_left ⟨rfl, hm⟩).trans hl)), ?_⟩
      show ((K.also t).shape t.ref).isSome = true
      rw [shape, ite_eq_left ⟨rfl, hm⟩]; rfl
    · rw [e]
      refine ⟨(F.also t).val_mark (w := ⟨.math (.int n), rfl⟩) ((marks t.ref).trans ((ite_eq_left ⟨rfl, by rw [e]; rfl⟩).trans ?_)), ?_⟩
      · rw [Term.thing, hw]; rfl
      · show ((K.also t).marks t.ref).isKnown = true
        rw [ofMark, ite_eq_left rfl, e]; rfl
  have val {v : Value M} (h : K.settled v = true) : F.val v = (F.also t).val v := shapeOf_val other hF.unknown_ne otherMath h
  have vals {vs : List (Value M)} (h : (K.shapesOf vs).isSome = true) : vs.map F.val = vs.map (F.also t).val := shapesOf_map other hF.unknown_ne otherMath h
  refine ⟨⟨fun r hr => ?_, fun r s hr => ?_, fun op vs v w' hm hv => ?_, fun r => ?_, hF.unsaid, hF.shared, hF.stays, hF.secret, nofun⟩, fun op vs v hm => ?_⟩
  · by_cases c : (r : Nat) = t.ref ∧ t.shape.isMarked = false
    · rw [shape, ite_eq_left c] at hr; cases hr
    · rw [shape, ite_eq_right c] at hr
      rw [unknown, ite_eq_right c]; exact hF.known r hr
  · by_cases c : (r : Nat) = t.ref ∧ t.shape.isMarked = false
    · rw [shape, ite_eq_left c] at hr
      cases hr
      rcases kind with ⟨_, _, l, hl, rfl⟩ | ⟨_, _, _, e, _⟩
      · exact ⟨l, by rw [unknown, ite_eq_left c, hl], has⟩
      · rw [e] at c; cases c.2
    · rw [shape, ite_eq_right c] at hr
      rw [unknown, ite_eq_right c]; exact hF.has r s hr
  · have hm : (if op = t.op ∧ vs = t.args then some t.val else K.make op vs) = some v := hm
    split at hm
    · next e =>
      cases hm
      obtain ⟨rfl, rfl⟩ := e
      rw [← vals (by rw [hss]; rfl), hw] at hv
      cases hv
      exact here.1
    · have hc := hK op vs v hm
      rw [← vals hc.1] at hv
      rw [← val hc.2]
      exact hF.made op vs v w' hm hv
  · by_cases c : r = t.ref
    · subst c
      rw [ofMark, ite_eq_left rfl, marks]
      rcases kind with ⟨hm, _⟩ | ⟨a, b, n, e, _, rfl, hn⟩
      · rw [ite_eq_right (by rw [hm]; exact nofun)]
        have same : t.shape.ofMark (K.marks t.ref) = K.marks t.ref := by cases hs : t.shape <;> first | rfl | (rw [hs] at hm; cases hm)
        rw [same]; exact hF.marks t.ref
      · rw [ite_eq_left ⟨rfl, by rw [e]; rfl⟩, e]
        exact ⟨n, by rw [Term.thing, hw]; rfl, hn⟩
    · rw [ofMark, ite_eq_right c, marks, ite_eq_right fun h => c h.1]
      exact hF.marks r
  · have hm : (if op = t.op ∧ vs = t.args then some t.val else K.make op vs) = some v := hm
    split at hm
    · next e =>
      cases hm
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨shapesOf_also (by rw [hss]; rfl), here.2⟩
    · have hc := hK op vs v hm
      exact ⟨shapesOf_also hc.1, settled_also hc.2⟩

/-- spec 025 FR4: the values of the free unknowns give the values of all terms. -/
theorem Filling.Knows.withTerms : ∀ {ts : List (Term M.toSorts)} {F : Filling M.toSorts} {K K' : Knowledge M.toSorts}, F.Knows K → K.Closed → K.withTerms ts = some K' →
    (F.withTerms ts).Knows K' ∧ K'.Closed
  | [], _, _, _, hF, hK, h => by cases h; exact ⟨hF, hK⟩
  | t :: ts, F, K, K', hF, hK, h => by
    unfold Knowledge.withTerms at h
    split at h
    · next ht =>
      have next := hF.also hK ht
      exact Filling.Knows.withTerms (F := F.also t) next.1 next.2 h
    · cases h

end

theorem withTerms_addr : ∀ (ts : List (Term M.toSorts)) (F : Filling M.toSorts), (F.withTerms ts).addr = F.addr
  | [], _ => rfl
  | t :: ts, F => withTerms_addr ts (F.also t)

/-- Terms change nothing but what their own Symbols are. -/
theorem withTerms_unknown : ∀ (ts : List (Term M.toSorts)) (F : Filling M.toSorts) {r : Ref}, (∀ t ∈ ts, (r : Nat) ≠ t.ref) → (F.withTerms ts).unknown r = F.unknown r
  | [], _, _, _ => rfl
  | t :: ts, F, _, h =>
    (withTerms_unknown ts (F.also t) fun t ht => h t (List.mem_cons_of_mem _ ht)).trans (ite_eq_right fun c => h t List.mem_cons_self c.1)

/-- And what their own marks are. -/
theorem withTerms_marks : ∀ (ts : List (Term M.toSorts)) (F : Filling M.toSorts) {r : Nat}, (∀ t ∈ ts, r ≠ t.ref) → (F.withTerms ts).marks r = F.marks r
  | [], _, _, _ => rfl
  | t :: ts, F, _, h =>
    (withTerms_marks ts (F.also t) fun t ht => h t (List.mem_cons_of_mem _ ht)).trans (ite_eq_right fun c => h t List.mem_cons_self c.1)

section
variable [DecidableEq (Value M)]

/-- The value of a term is the same under two fillings that say the same of the unknowns. It has no addresses in it. -/
theorem also_same {t : Term M.toSorts} (hF : F.Knows K) (ht : t.fits K = true) (h : F.unknown = G.unknown) (hm : ∀ r, (K.marks r).isKnown = true → F.marks r = G.marks r) :
    (F.also t).unknown = (G.also t).unknown ∧ ∀ r, ((K.also t).marks r).isKnown = true → (F.also t).marks r = (G.also t).marks r := by
  have hs : (K.shapesOf t.args).isSome = true := by
    simp only [Term.fits, Bool.and_eq_true] at ht
    exact shapeOfTerm_args (of_decide_eq_true ht.2)
  have same : t.op.value (t.args.map F.val) = t.op.value (t.args.map G.val) := by rw [shapesOf_map (fun r _ => congrFun h r) hF.unknown_ne hm hs]
  constructor
  · funext r
    show (if _ then t.value F else F.unknown r) = if _ then t.value G else G.unknown r
    rw [show t.value F = t.value G from congrArg (·.bind Val.language?) same, h]
  · intro r hr
    show (if _ then t.thing F else F.marks r) = if _ then t.thing G else G.marks r
    rw [show t.thing F = t.thing G by unfold Term.thing; rw [same]]
    split
    · rfl
    · next c =>
      refine hm r ?_
      have hr : (if r = t.ref then t.shape.ofMark (K.marks r) else K.marks r).isKnown = true := hr
      split at hr
      · next e => cases hs : t.shape <;> rw [hs] at hr c <;> first | exact hr | exact absurd ⟨e, rfl⟩ c
      · exact hr

/-- So are the values of all terms. -/
theorem withTerms_alike : ∀ {ts : List (Term M.toSorts)} {F G : Filling M.toSorts} {K K' : Knowledge M.toSorts}, F.Knows K → K.Closed → K.withTerms ts = some K' →
    F.unknown = G.unknown → (∀ r, (K.marks r).isKnown = true → F.marks r = G.marks r) →
      (F.withTerms ts).unknown = (G.withTerms ts).unknown ∧ ∀ r, (K'.marks r).isKnown = true → (F.withTerms ts).marks r = (G.withTerms ts).marks r
  | [], _, _, _, _, _, _, hts, h, hm => by cases hts; exact ⟨h, hm⟩
  | t :: ts, F, G, K, K', hF, hK, hts, h, hm => by
    unfold Knowledge.withTerms at hts
    split at hts
    · next ht =>
      have next := hF.also hK ht
      have same := also_same hF ht h hm
      exact withTerms_alike (F := F.also t) (G := G.also t) next.1 next.2 hts same.1 same.2
    · cases hts

theorem withTerms_same {ts : List (Term M.toSorts)} {F G : Filling M.toSorts} {K K' : Knowledge M.toSorts} (hF : F.Knows K) (hK : K.Closed) (hts : K.withTerms ts = some K')
    (h : F.unknown = G.unknown) (hm : ∀ r, (K.marks r).isKnown = true → F.marks r = G.marks r := by exact fun _ h => Bool.noConfusion h) :
    (F.withTerms ts).unknown = (G.withTerms ts).unknown := (withTerms_alike hF hK hts h hm).1

end

/-! ## Free unknowns -/

/-- Some unknowns of which nothing is known but their shapes. -/
def Knowledge.free (us : List (Nat × Shape)) : Knowledge M.toSorts where
  shape r := (us.find? fun u => Nat.beq u.1 r).map (·.2)
  make _ _ := none

theorem free_closed (us : List (Nat × Shape)) : (Knowledge.free us : Knowledge M.toSorts).Closed := fun _ _ _ h => by cases h

/-- Whether each value of a shape has the other one. Free unknowns are values of the language, so of the others this says nothing. -/
def Shape.le : Shape → Shape → Bool
  | .number, .number | .whole _ _, .number => true
  | .whole l m, .whole l' m' => (match l', l with | none, _ => true | some a, some b => decide (a ≤ b) | some _, none => false) &&
      match m', m with | none, _ => true | some a, some b => decide (b ≤ a) | some _, none => false
  | .string n, .string m => Nat.ble n m
  | s, .any => !s.isMarked
  | _, _ => false

theorem Shape.Has.le {s s' : Shape} {v : Value M} (h : s.Has v) (hl : s.le s' = true) : s'.Has v := by
  cases h <;> cases s' <;> first
    | (cases hl; done)
    | exact .number _
    | exact .string _ (Nat.le_trans (by assumption) (by simpa only [Shape.le, Nat.ble_eq] using hl))
    | exact .any _ rfl
    | (exact .any _ (by assumption))
    | skip
  next l m x n hn hx l' m' =>
  refine .whole x n ?_ hx
  simp only [Shape.le, Bool.and_eq_true] at hl
  unfold liesIn at hn ⊢
  rw [Bool.and_eq_true] at hn ⊢
  refine ⟨?_, ?_⟩
  · have h₁ := hl.1; have h₂ := hn.1
    cases l' <;> cases l <;> simp only [decide_eq_true_eq] at h₁ h₂ ⊢ <;> first | (cases h₁; done) | omega
  · have h₁ := hl.2; have h₂ := hn.2
    cases m' <;> cases m <;> simp only [decide_eq_true_eq] at h₁ h₂ ⊢ <;> first | (cases h₁; done) | omega

/-- What the free unknowns are, from a list of values. -/
def unknownOf : List (Nat × Shape) → List (LanguageValue M.toSorts) → Ref → Option (LanguageValue M.toSorts)
  | u :: us, v :: vs, r => match Nat.beq u.1 r with
    | true => some v
    | false => unknownOf us vs r
  | _, _, _ => none

/-- Whether something is known of each value, and it is what its unknown asks for. -/
def Knowledge.valuesFit (K : Knowledge M.toSorts) : List (Nat × Shape) → List (LanguageValue M.toSorts) → Bool
  | [], [] => true
  | u :: us, v :: vs => (match K.shapeOf v.val with | some s => s.le u.2 | none => false) && K.valuesFit us vs
  | _, _ => false

/-- Each value has the shape of its unknown. -/
inductive Fit : List (Nat × Shape) → List (LanguageValue M.toSorts) → Prop where
  | nil : Fit [] []
  | cons {u : Nat × Shape} {us : List (Nat × Shape)} {v : LanguageValue M.toSorts} {vs : List (LanguageValue M.toSorts)} (h : u.2.Has v.val) (hs : Fit us vs) : Fit (u :: us) (v :: vs)

theorem valuesFit_sound (hF : F.Knows K) : ∀ {us : List (Nat × Shape)} {vs : List (LanguageValue M.toSorts)}, K.valuesFit us vs = true → Fit us (vs.map F.lang)
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | u :: us, v :: vs, h => by
    simp only [Knowledge.valuesFit, Bool.and_eq_true] at h
    refine .cons ?_ (valuesFit_sound hF h.2)
    have h₁ := h.1
    split at h₁
    · next s hs => exact (shapeOf_has hF hs).le h₁
    · cases h₁

theorem shapeOf_nothing {v : Value M} {s : Shape} (h : (Knowledge.nothing : Knowledge M.toSorts).shapeOf v = some s) : s.Has v := by
  cases v with
  | real x =>
    have h : ((Knowledge.nothing : Knowledge M.toSorts).ofReal x).known = some s := h
    have none : (Knowledge.nothing : Knowledge M.toSorts).ofReal x = .unused := by unfold Knowledge.ofReal; cases marked x <;> rfl
    rw [none] at h; cases h
  | math m => cases m <;> cases h; exact .integer _ (liesIn_self _)
  | num x => cases h; exact Shape.ofNumber_has x
  | str s => cases h; exact .string _ (Nat.le_refl _)
  | _ => cases h

theorem valuesFit_nothing : ∀ {us : List (Nat × Shape)} {vs : List (LanguageValue M.toSorts)}, (Knowledge.nothing : Knowledge M.toSorts).valuesFit us vs = true → Fit us vs
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | u :: us, v :: vs, h => by
    simp only [Knowledge.valuesFit, Bool.and_eq_true] at h
    refine .cons ?_ (valuesFit_nothing h.2)
    have h₁ := h.1
    split at h₁
    · next s hs => exact (shapeOf_nothing hs).le h₁
    · cases h₁

/-- spec 025 FR4: values of the right shapes say all that is known of free unknowns. -/
theorem free_knows {us : List (Nat × Shape)} {vs : List (LanguageValue M.toSorts)} (hu : F.unknown = unknownOf us vs) (h : Fit us vs) (nb : F.both = false := by rfl)
    (said : ∀ r s, F.unsaid r s = false := by exact fun _ _ => rfl) (alone : ∀ r, F.fixed r = false := by exact fun _ => rfl) (open_ : ∀ r, F.secret r = false := by exact fun _ => rfl) :
    F.Knows (Knowledge.free us) := by
  have shape (r : Ref) : ((Knowledge.free us : Knowledge M.toSorts).shape r = none ∧ unknownOf us vs r = none) ∨
      ∃ s w, (Knowledge.free us : Knowledge M.toSorts).shape r = some s ∧ unknownOf us vs r = some w ∧ s.Has w.val := by
    clear hu
    induction h with
    | nil => exact .inl ⟨rfl, rfl⟩
    | @cons u us v vs h _ ih =>
      simp only [Knowledge.free, List.find?_cons, unknownOf] at ih ⊢
      cases Nat.beq u.1 r with
      | true => exact .inr ⟨_, _, rfl, rfl, h⟩
      | false => exact ih
  refine ⟨fun r hr => ?_, fun r s hr => ?_, fun _ _ _ _ hm => (by cases hm), fun _ => trivial, fun r s h => (by rw [said] at h; cases h),
    fun r h => (by rw [F.shared_of_fixed (alone r)] at h; cases h), fun r h => (by rw [(Bool.or_eq_false_iff.1 (alone r)).2] at h; cases h),
    fun r h => (by rw [open_ r] at h; cases h), fun both => by rw [nb] at both; cases both⟩
  · rw [hu]
    rcases shape r with h | ⟨s, w, h, _⟩
    · exact h.2
    · rw [h] at hr; cases hr
  · rw [hu]
    rcases shape r with h | ⟨s', w, h, hw, hs⟩
    · rw [h.1] at hr; cases hr
    · rw [h] at hr; cases hr; exact ⟨w, hw, hs⟩

theorem unknownOf_map (f : LanguageValue M.toSorts → LanguageValue M.toSorts) : ∀ (us : List (Nat × Shape)) (vs : List (LanguageValue M.toSorts)) (r : Ref),
    unknownOf us (vs.map f) r = (unknownOf us vs r).map f
  | [], _, _ => by cases ‹List (LanguageValue M.toSorts)› <;> rfl
  | _ :: _, [], _ => rfl
  | u :: us, v :: vs, r => by
    simp only [List.map_cons, unknownOf]
    cases Nat.beq u.1 r with
    | true => rfl
    | false => exact unknownOf_map f us vs r

/-- Two fillings that say the same of the unknowns give the same for values of which something is known. -/
theorem values_same (hF : F.Knows K) (h : F.unknown = G.unknown) : ∀ {us : List (Nat × Shape)} {vs : List (LanguageValue M.toSorts)}, K.valuesFit us vs = true →
    vs.map F.lang = vs.map G.lang
  | [], [], _ => rfl
  | [], _ :: _, h' => by cases h'
  | _ :: _, [], h' => by cases h'
  | u :: us, v :: vs, h' => by
    simp only [Knowledge.valuesFit, Bool.and_eq_true] at h'
    rw [List.map_cons, List.map_cons, values_same hF h h'.2]
    refine congrArg (· :: _) (LanguageValue.same (shapeOf_lang (fun r _ => congrFun h r) hF.unknown_ne v.isLanguageValue ?_))
    have h₁ := h'.1
    split at h₁
    · next s hs => exact settled_of hs
    · cases h₁

end Facts
