import Facts.Shape
import Facts.Operation
import Facts.Alike

/-!
# What is known of the unknowns

`F.Knows S` says that the unknowns of `F` are the Symbols that `S` has a shape for, and that each of them has that shape, and the same of the marks. A value is
`clear` when there is no unknown in it, however deep. Where nothing is unknown, all values are clear, and `F` is a renaming of addresses (spec 025 FR3).
-/

namespace Facts

open Ecma Ecma.Machine

/-- What is known of a mark: that there is no such unknown, nothing at all, or that it is an integer, which can have a least and a greatest value. -/
inductive OfMark where
  | unused
  | anything
  | integer (least most : Option Int)
deriving DecidableEq, Repr

/-- What is known of the value of the mark, if anything is. -/
def OfMark.known : OfMark → Option Shape
  | .integer l m => some (.integer l m)
  | _ => none

/-- Whether something is known of the value of the mark. -/
def OfMark.isKnown (o : OfMark) : Bool := o.known.isSome

/-- Whether the mark `r` can be in something that has its cells below `n`. It can if something is known of it, or if its number is below `n`, too. One that is no unknown can't. -/
def OfMark.isIn (n r : Nat) : OfMark → Bool
  | .unused => false
  | .anything => Nat.blt r n
  | .integer _ _ => true

theorem OfMark.isIn_mono {n m r : Nat} (hn : n ≤ m) {o : OfMark} (h : o.isIn n r = true) : o.isIn m r = true := by
  cases o with
  | unused => cases h
  | anything => simp only [isIn, Nat.blt_eq] at h ⊢; exact Nat.lt_of_lt_of_le h hn
  | integer => rfl

/-- What is known of the unknowns: the shape of each, and which of them is the value that an operation gives for some others. `marks` says it of the marks: of one that
nobody speaks of, nothing is known. `unsaid` has the names of the properties and bindings of which the store says nothing, for the cell at each address that has any: a step that looks for
one of these is refused. `shared` are the cells that can be at one address with others: a step that changes one is refused, and so is one that compares two of them. `stays` are those that stay as they are. `secret` are
those of which nothing is said of some fields (`isSecret`): a step that looks at one of these is refused. The last three only help
to find things again, so nobody has to trust them: `origin` says which operation an unknown is the value of, for which arguments,
`is` which Number or String it is, where the answer to a question said so, and `near` which integers it was compared with last: one that is not greater, and one that is greater. -/
structure Knowledge (S : Sorts) where
  shape : Ref → Option Shape
  make : Op → List (Val S) → Option (Val S)
  marks : Nat → OfMark := fun _ => .anything
  unsaid : Ref → Option (S.Str → Bool) := fun _ => none
  shared : Option (Ref → Bool) := none
  stays : Option (Ref → Bool) := none
  secret : Option (Ref → Bool) := none
  origin : Ref → Option (Op × List (Val S)) := fun _ => none
  is : Ref → Option (Val S) := fun _ => none
  near : Val S → Option Int × Option Int := fun _ => (none, none)

/-- Nothing is unknown. -/
def Knowledge.nothing {S : Sorts} : Knowledge S := { shape := fun _ => none, make := fun _ _ => none, marks := fun _ => .unused }

/-- What is known of a real number, if it is a mark. -/
def Knowledge.ofReal {S : Sorts} (K : Knowledge S) (x : RealTerm) : OfMark :=
  match marked x with
  | some r => K.marks r
  | none => .unused

/-- Whether the store says if the cell at an address has a property or a binding with this name, and which. -/
def Knowledge.saysOf {S : Sorts} (K : Knowledge S) (r : Ref) (s : S.Str) : Bool :=
  match K.unsaid r with
  | some names => !names s
  | none => true

/-- Whether the cell at an address can be at one address with others. -/
def Knowledge.shares {S : Sorts} (K : Knowledge S) (r : Ref) : Bool :=
  match K.shared with
  | some cells => cells r
  | none => false

/-- Whether no step may change the cell at an address. -/
def Knowledge.fixes {S : Sorts} (K : Knowledge S) (r : Ref) : Bool :=
  K.shares r || match K.stays with
    | some cells => cells r
    | none => false

/-- Whether nothing is said of the secret fields of the cell at an address. -/
def Knowledge.hides {S : Sorts} (K : Knowledge S) (r : Ref) : Bool :=
  match K.secret with
  | some cells => cells r
  | none => false

/-- Whether the store says what a field of the cell at an address is. -/
def Knowledge.tellsOf {S : Sorts} (K : Knowledge S) (r : Ref) (f : Name) : Bool := !(K.hides r && isSecret f)

/-- Whether it says that of this field for every cell. -/
def Knowledge.tellsEach {S : Sorts} (K : Knowledge S) (f : Name) : Bool := K.secret.isNone || !isSecret f

/-- Whether it says what a field is of the cell that a value leads to at once. -/
def Knowledge.tellsAt {S : Sorts} (K : Knowledge S) (f : Name) (v : Val S) : Bool := K.tellsEach f || match v with
  | .record r | .obj r | .sym r => K.tellsOf r f
  | _ => true

/-- Whether steps may change every cell. -/
def Knowledge.fixesNone {S : Sorts} (K : Knowledge S) : Bool := K.shared.isNone && K.stays.isNone

/-- The same of a property key. -/
def Knowledge.saysKey {S : Sorts} (K : Knowledge S) (r : Ref) : Val S → Bool
  | .str s => K.saysOf r s
  | _ => true

/-- Whether the store says it of every name. -/
def Knowledge.saysAll {S : Sorts} (K : Knowledge S) (r : Ref) : Bool := (K.unsaid r).isNone

mutual
/-- Whether no unknown is in a value. -/
def Knowledge.clear {S : Sorts} (K : Knowledge S) : Val S → Bool
  | .sym r => (K.shape r).isNone
  | .real x => K.ofReal x == .unused
  | .completion _ v w => K.clear v && K.clear w
  | .closure _ vs | .rest vs => K.clears vs
  | .prop _ k => K.clear k
  | _ => true
def Knowledge.clears {S : Sorts} (K : Knowledge S) : List (Val S) → Bool
  | [] => true
  | v :: vs => K.clear v && K.clears vs
end

/-- Why something fails that looks at these values: for the reason of the machine where they are known, and otherwise since they aren't. -/
def Knowledge.reason {S : Sorts} (K : Knowledge S) (vs : List (Val S)) (why : Fault) : Fault :=
  match K.clears vs with
  | true => why
  | false => unknownFault

/-- What is known of a mark, as a shape. -/
def OfMark.shape : OfMark → Option Shape
  | .unused => none
  | .anything => some .hidden
  | .integer l m => some (.integer l m)

/-- What is known of a value, if it is an unknown. -/
def Knowledge.of {S : Sorts} (K : Knowledge S) : Val S → Option Shape
  | .sym r => K.shape r
  | .real x => (K.ofReal x).shape
  | _ => .none

/-- Whether it is known what kind of value something is. It isn't of an unknown that can be any value of the language, or anything at all. What the machine does by the kind of a value is only
done when this says yes. -/
def Knowledge.hasKind {S : Sorts} (K : Knowledge S) (v : Val S) : Bool :=
  match K.of v with
  | some s => s.hasKind
  | none => true

/-- Whether a value is an unknown that can be anything, also what is no value of the language. -/
def Knowledge.isHidden {S : Sorts} (K : Knowledge S) (v : Val S) : Bool :=
  match K.of v with
  | some .hidden => true
  | _ => false

/-- What comes of what is known: a result, or what would have to be known to have one, which is the value of an operation for some arguments, and `none` where no such value would help.
Only whoever looks for the terms and questions that are missing reads that, so nothing is proved of it. -/
abbrev Told (S : Sorts) (α : Type) := Except (Option (Op × List (Val S))) α

/-- A value, or the Number or String that it is known to be. -/
def Knowledge.actual {S : Sorts} (K : Knowledge S) (v : Val S) : Val S :=
  match v with
  | .sym r => match K.is r with
    | some (.num x) => match K.make (.same .value) [v, .num x] with
      | some (.bool true) => .num x
      | _ => v
    | some (.str s) => match K.make (.same .value) [v, .str s] with
      | some (.bool true) => .str s
      | _ => v
    | _ => v
  | _ => v

/-- The value of an operation, when it is known. -/
def Knowledge.valueOf {S : Sorts} (K : Knowledge S) (op : Op) (vs : List (Val S)) : Told S (Val S) :=
  match K.make op vs with
  | some v => .ok (K.actual v)
  | none => .error (some (op, vs))

/-- The answer to a question, when it is known. -/
def Knowledge.answer {S : Sorts} (K : Knowledge S) (op : Op) (vs : List (Val S)) : Told S Bool :=
  match K.make op vs with
  | some (.bool b) => .ok b
  | _ => .error (some (op, vs))

/-- Whether two values are one Symbol or one mark, so that they are the same unknown if they are one. -/
def areOne {S : Sorts} : Val S → Val S → Bool
  | .sym r, .sym s => Nat.beq r s
  | .real x, .real y => match marked x, marked y with
    | some r, some s => Nat.beq r s
    | _, _ => false
  | _, _ => false

theorem areOne_eq {S : Sorts} {v w : Val S} (h : areOne v w = true) : v = w := by
  cases v <;> cases w <;> first
    | (cases h; done)
    | exact congrArg Val.sym (Nat.eq_of_beq_eq_true h)
    | skip
  next x y =>
  simp only [areOne] at h
  cases hx : marked x <;> cases hy : marked y <;> simp only [hx, hy] at h <;> first
    | (cases h; done)
    | rw [marked_some hx, marked_some hy, Nat.eq_of_beq_eq_true h]

/-- The operation that an unknown is the value of, and its arguments. -/
def Knowledge.madeOf {S : Sorts} (K : Knowledge S) (v : Val S) : Option (Op × List (Val S)) :=
  match (match v with | .sym r => K.origin r | .real x => (marked x).bind K.origin | _ => none) with
  | some (op, vs) => match K.make op vs with
    | some w => match areOne v w with
      | true => some (op, vs)
      | false => none
    | none => none
  | none => none

theorem toOption_ok {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | error => cases h
  | ok b => cases h; rfl

variable {M : Model}

/-- What is known of a mark is so. -/
def OfMark.Says {S : Sorts} : OfMark → Option (Thing S) → Prop
  | .unused, w => w = none
  | .anything, _ => True
  | .integer least most, w => ∃ n : Int, w = some ⟨.math (.int n), rfl⟩ ∧ liesIn least most n = true

/-- What is known of the unknowns is so: of each Symbol, of each value that was made, and of each mark. -/
structure Filling.Knows (F : Filling M.toSorts) (K : Knowledge M.toSorts) : Prop where
  known : ∀ r, K.shape r = none → F.unknown r = none
  has : ∀ r s, K.shape r = some s → ∃ w, F.unknown r = some w ∧ s.Has (M := M) w.val
  made : ∀ op vs v w, K.make op vs = some v → op.value (vs.map F.val) = some w → F.val v = w
  marks : ∀ r, (K.marks r).Says (F.marks r) := by exact fun _ => trivial
  unsaid : ∀ r s, F.unsaid r s = true → K.saysOf r s = false := by exact nofun
  shared : ∀ r, F.shared r = true → K.shares r = true := by exact nofun
  stays : ∀ r, F.stays r = true → K.fixes r = true := by exact nofun
  secret : ∀ r, F.secret r = true → K.hides r = true := by exact nofun
  both : F.both = true → K = .nothing := by exact nofun

variable {F : Filling M.toSorts} {K : Knowledge M.toSorts}

theorem Filling.Pure.knows (hF : F.Pure) : F.Knows Knowledge.nothing := ⟨fun r _ => hF.unknown r, fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), hF.marks,
  fun r s h => (by rw [hF.unsaid] at h; cases h), fun r h => (by rw [hF.shared] at h; cases h), fun r h => (by rw [hF.stays] at h; cases h),
  fun r h => (by rw [hF.secret] at h; cases h), fun _ => rfl⟩

/-- Where both runs have to fail alike, nothing is unknown. -/
theorem Filling.both_knows (h : F.both = true) : F.Knows Knowledge.nothing :=
  Filling.Pure.knows ⟨(F.pure h).1, (F.pure h).2.1, (F.pure h).2.2.1, (F.pure h).2.2.2.1, (F.pure h).2.2.2.2.1, (F.pure h).2.2.2.2.2⟩

/-- A field of which something is said. -/
theorem Filling.Knows.tellsOf (hF : F.Knows K) {r : Ref} {f : Name} (h : K.tellsOf r f = true) : F.hidden r f = false := by
  cases hs : F.hidden r f with
  | false => rfl
  | true =>
    obtain ⟨hr, hf⟩ := Bool.and_eq_true_iff.1 hs
    unfold Knowledge.tellsOf at h
    rw [hF.secret r hr, hf] at h; cases h

theorem Filling.Knows.tellsEach (hF : F.Knows K) {f : Name} (h : K.tellsEach f = true) (r : Ref) : F.hidden r f = false := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · refine F.hidden_none ?_ f
    cases hs : F.secret r with
    | false => rfl
    | true => have := hF.secret r hs; unfold Knowledge.hides at this; rw [Option.isNone_iff_eq_none.1 h] at this; cases this
  · exact F.hidden_plain (by simpa only [Bool.not_eq_true'] using h) r

@[simp] theorem Knowledge.tellsEach_nothing {S : Sorts} (f : Name) : (Knowledge.nothing : Knowledge S).tellsEach f = true := rfl

@[simp] theorem Knowledge.tellsAt_nothing {S : Sorts} (f : Name) (v : Val S) : (Knowledge.nothing : Knowledge S).tellsAt f v = true := rfl

theorem Filling.Knows.tellsAt (hF : F.Knows K) {f : Name} {v : Value M} (h : K.tellsAt f v = true) {r : Ref} (hv : v = .record r ∨ v = .obj r ∨ v = .sym r) : F.hidden r f = false := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact hF.tellsEach h r
  · rcases hv with rfl | rfl | rfl <;> exact hF.tellsOf h

/-- Nothing is hidden where that is known of the cell. -/
theorem Filling.Knows.hidesNot (hF : F.Knows K) {r : Ref} (h : K.hides r = false) : F.secret r = false := by
  cases hs : F.secret r with
  | false => rfl
  | true => rw [hF.secret r hs] at h; cases h

@[simp] theorem Knowledge.tellsOf_plain {S : Sorts} (K : Knowledge S) {f : Name} (h : isSecret f = false) (r : Ref) : K.tellsOf r f = true := by
  unfold Knowledge.tellsOf; rw [h, Bool.and_false]; rfl

@[simp] theorem Knowledge.hides_nothing {S : Sorts} (r : Ref) : (Knowledge.nothing : Knowledge S).hides r = false := rfl

@[simp] theorem Knowledge.tellsOf_nothing {S : Sorts} (r : Ref) (f : Name) : (Knowledge.nothing : Knowledge S).tellsOf r f = true := rfl

/-! ## Cells that are alone -/

/-- A cell that can change: it is alone at its address. -/
theorem Filling.Knows.alone (hF : F.Knows K) {r : Ref} (h : K.shares r = false) : F.shared r = false := by
  cases hs : F.shared r with
  | false => rfl
  | true => rw [hF.shared r hs] at h; cases h

/-- A cell that may change. -/
theorem Filling.Knows.may (hF : F.Knows K) {r : Ref} (h : (!K.fixes r) = true) : F.fixed r = false := by
  have h : K.fixes r = false := by simpa only [Bool.not_eq_true'] using h
  have hs : F.shared r = false := hF.alone (Bool.or_eq_false_iff.1 h).1
  cases hk : F.stays r with
  | false => unfold Filling.fixed; rw [hs, hk]; rfl
  | true => rw [hF.stays r hk] at h; cases h

theorem Filling.Knows.mayAll (hF : F.Knows K) (h : K.fixesNone = true) (r : Ref) : F.fixed r = false := hF.may (by
  obtain ⟨hs, hk⟩ := Bool.and_eq_true_iff.1 h
  unfold Knowledge.fixes Knowledge.shares
  rw [Option.isNone_iff_eq_none.1 hs, Option.isNone_iff_eq_none.1 hk]; rfl)

theorem Filling.Knows.allAlone (hF : F.Knows K) (h : K.fixesNone = true) (r : Ref) : F.shared r = false := F.shared_of_fixed (hF.mayAll h r)

mutual
/-- Whether no cell to which a value leads at once can be at one address with others. -/
def Knowledge.alone {S : Sorts} (K : Knowledge S) : Val S → Bool
  | .sym r | .obj r | .list r | .record r | .node r _ => !K.shares r
  | .prop o k => !K.shares o && K.alone k
  | .completion _ v w => K.alone v && K.alone w
  | .closure _ vs | .rest vs => K.allAlone vs
  | _ => true
def Knowledge.allAlone {S : Sorts} (K : Knowledge S) : List (Val S) → Bool
  | [] => true
  | v :: vs => K.alone v && K.allAlone vs
end

mutual
theorem alone_nothing {S : Sorts} : ∀ v : Val S, (Knowledge.nothing : Knowledge S).alone v = true
  | .completion _ v w => by simp only [Knowledge.alone, alone_nothing v, alone_nothing w, Bool.and_self]
  | .closure _ vs | .rest vs => by simp only [Knowledge.alone, allAlone_nothing vs]
  | .prop _ k => by simp only [Knowledge.alone, alone_nothing k]; rfl
  | .sym _ | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _
  | .real _ | .charSet _ | .interval _ _ _ | .absent => rfl
theorem allAlone_nothing {S : Sorts} : ∀ vs : List (Val S), (Knowledge.nothing : Knowledge S).allAlone vs = true
  | [] => rfl
  | v :: vs => by simp only [Knowledge.allAlone, alone_nothing v, allAlone_nothing vs, Bool.and_self]
end

theorem Knowledge.allAlone_cons {S : Sorts} {K : Knowledge S} {v : Val S} {vs : List (Val S)} (h : K.allAlone (v :: vs) = true) : K.alone v = true ∧ K.allAlone vs = true := by
  simpa only [Knowledge.allAlone, Bool.and_eq_true] using h

/-- Whether the cell at an address isn't another one that can be at one address with others. -/
def Knowledge.tells {S : Sorts} (K : Knowledge S) (a b : Ref) : Bool := Nat.beq a b || !K.shares a || !K.shares b

/-- Where that is so, comparing the two says the same of the cells as they are. -/
theorem Filling.Knows.beq_addr (hF : F.Knows K) {a b : Ref} (h : K.tells a b = true) : Nat.beq (F.addr a) (F.addr b) = Nat.beq a b := by
  simp only [Knowledge.tells, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
  exact F.beq_addr (h.elim (fun h => h.imp_right fun h => .inl (hF.alone h)) fun h => .inr (.inr (hF.alone h)))

theorem tells_nothing {S : Sorts} (a b : Ref) : (Knowledge.nothing : Knowledge S).tells a b = true := by
  show (Nat.beq a b || !false || !false) = true
  simp

/-! ## What the store says -/

theorem Filling.Knows.saysOf (hF : F.Knows K) {r : Ref} {s : M.Str} (h : K.saysOf r s = true) : F.unsaid r s = false := by
  cases hb : F.unsaid r s with
  | false => rfl
  | true => rw [hF.unsaid r s hb] at h; cases h

theorem Filling.Knows.saysKey (hF : F.Knows K) {r : Ref} {v : Value M} (h : K.saysKey r v = true) {k : Key M.toSorts} (hk : v.key? = some k) : isNamed (F.unsaid r) k = false := by
  cases v <;> cases hk <;> first | rfl | exact hF.saysOf h

theorem Filling.Knows.saysAll (hF : F.Knows K) {r : Ref} (h : K.saysAll r = true) (s : M.Str) : F.unsaid r s = false :=
  hF.saysOf (by rw [Knowledge.saysOf, Option.isNone_iff_eq_none.1 h])

theorem saysKey_nothing {S : Sorts} (r : Ref) (v : Val S) : (Knowledge.nothing : Knowledge S).saysKey r v = true := by cases v <;> rfl

mutual
theorem clear_none {S : Sorts} : ∀ v : Val S, (Knowledge.nothing : Knowledge S).clear v = true
  | .completion _ v w => by simp only [Knowledge.clear, clear_none v, clear_none w, Bool.and_self]
  | .closure _ vs | .rest vs => by simp only [Knowledge.clear, clears_none vs]
  | .prop _ k => by simp only [Knowledge.clear, clear_none k]
  | .real x => by simp only [Knowledge.clear, Knowledge.ofReal]; cases marked x <;> rfl
  | .sym _ | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _
  | .charSet _ | .interval _ _ _ | .absent => rfl
theorem clears_none {S : Sorts} : ∀ vs : List (Val S), (Knowledge.nothing : Knowledge S).clears vs = true
  | [] => rfl
  | v :: vs => by simp only [Knowledge.clears, clear_none v, clears_none vs, Bool.and_self]
end

theorem reason_nothing {S : Sorts} (vs : List (Val S)) (why : Fault) : (Knowledge.nothing : Knowledge S).reason vs why = why := by unfold Knowledge.reason; rw [clears_none]

theorem both_of_reason {vs : List (Value M)} {why : Fault} (h : F.fails (K.reason vs why) = true) (is : isLimit why = false) : F.both = true := by
  unfold Knowledge.reason at h
  cases hc : K.clears vs with
  | true => rw [hc] at h; unfold Filling.fails at h; rw [is] at h; exact h
  | false => rw [hc] at h; exact h

macro_rules | `(tactic| fails_known) => `(tactic|
  (intro both; have both := both_of_reason both rfl; have known := Filling.Knows.both (by assumption) both; subst known; simp only [reason_nothing]; show_failure))

namespace Filling.Knows

theorem sym (hF : F.Knows K) {r : Ref} (h : K.shape r = none) : F.val (.sym r) = .sym (F.addr r) := F.val_sym (hF.known r h)

/-- What is known of a mark is what its real number is. -/
theorem ofReal (hF : F.Knows K) (x : RealTerm) : (K.ofReal x).Says (F.behind x) := by
  unfold Knowledge.ofReal Filling.behind
  cases marked x with
  | none => rfl
  | some r => exact hF.marks r

/-- A real number that is no mark stays what it is. -/
theorem real (hF : F.Knows K) {x : RealTerm} (h : K.ofReal x = .unused) : F.val (.real x) = .real x := F.val_real (by have := hF.ofReal x; rw [h] at this; exact this)

theorem ofReal_none (_ : F.Knows K) {x : RealTerm} (h : K.of (.real x : Value M) = none) : K.ofReal x = .unused := by
  change (K.ofReal x).shape = none at h
  revert h
  cases K.ofReal x <;> first | exact fun _ => rfl | exact nofun

theorem real_none (hF : F.Knows K) {x : RealTerm} (h : K.of (.real x : Value M) = none) : F.val (.real x) = .real x := hF.real (hF.ofReal_none h)

theorem val_has (hF : F.Knows K) {v : Value M} {s : Shape} (h : K.of v = some s) : s.Has (F.val v) := by
  cases v with
  | sym r => obtain ⟨w, hw, hs⟩ := hF.has _ _ h; rw [F.val_sym_unknown hw]; exact hs
  | real x =>
    have said := hF.ofReal x
    change (K.ofReal x).shape = some s at h
    revert said h
    generalize K.ofReal x = o
    intro said h
    cases o with
    | unused => cases h
    | anything =>
      cases h
      obtain ⟨w, e⟩ := F.val_real_thing x
      rw [e]; exact .hidden _ w.isThing
    | integer l m =>
      cases h
      obtain ⟨n, hn, hb⟩ := said
      rw [F.val_real_unknown hn]; exact .integer n hb
  | _ => cases h

theorem _root_.Facts.not_hidden {v : Value M} (h : K.hasKind v = true) : K.isHidden v = false := by
  unfold Knowledge.hasKind at h
  unfold Knowledge.isHidden
  split at h
  · next s hs => rw [hs]; cases s <;> first | rfl | cases h
  · next hs => rw [hs]

/-- A Symbol of which it is known what kind of value it is stays one, or was an unknown Number or an unknown String. -/
theorem cases (hF : F.Knows K) {r : Ref} (hk : K.hasKind (.sym r : Value M) = true) :
    F.val (.sym r) = .sym (F.addr r) ∨ (∃ x, F.val (.sym r) = (.num x : Value M)) ∨ ∃ s, F.val (.sym r) = (.str s : Value M) := by
  cases h : K.shape r with
  | none => exact .inl (hF.sym h)
  | some s =>
    have hk : (match K.shape r with | some s => s.hasKind | none => true) = true := hk
    rw [h] at hk
    obtain ⟨⟨v, hl⟩, hw, hv⟩ := hF.has r s h
    rw [F.val_sym_unknown hw]
    cases hv with
    | number x | whole x => exact .inr (.inl ⟨x, rfl⟩)
    | string s _ => exact .inr (.inr ⟨s, rfl⟩)
    | any | hidden => cases hk
    | integer => cases hl

/-- What isn't said to be hidden hides nothing. -/
theorem hides (hF : F.Knows K) {v : Value M} (hk : K.isHidden v = false) : F.hides v = false := by
  cases v with
  | real x =>
    have said := hF.ofReal x
    have hk : (match (K.ofReal x).shape with | some .hidden => true | _ => false) = false := hk
    simp only [Filling.hides]
    revert said hk
    cases K.ofReal x with
    | unused => intro said _; rw [show F.behind x = none from said]
    | anything => exact fun _ h => by cases h
    | integer l m => rintro ⟨n, hn, _⟩ _; rw [hn]
  | _ => rfl

theorem real_cases (hF : F.Knows K) {x : RealTerm} (hk : K.isHidden (.real x : Value M) = false) : F.val (.real x) = .real x ∨ ∃ m, F.val (.real x) = .math m :=
  F.real_cases (hF.hides hk)

/-- SameValue of a Number or a String says which value it is. -/
theorem eq_of_compared {v w : Value M} (hw : (∃ x, w = .num x) ∨ ∃ s, w = .str s) (h : compared .value v w = true) : v = w := by
  rcases hw with ⟨y, rfl⟩ | ⟨t, rfl⟩ <;> cases v <;> first
    | (cases h; done)
    | exact congrArg Val.num (M.laws.numView_inj _ _ ((M.laws.numIs_iff _ _).1 h))
    | exact congrArg Val.str (M.laws.strUnits_inj _ _ ((M.laws.strIs_iff _ _).1 h))

theorem actual (hF : F.Knows K) (v : Value M) : F.val (K.actual v) = F.val v := by
  have said {r : Ref} {w : Value M} (hw : (∃ x, w = .num x) ∨ ∃ s, w = .str s) (h : K.make (.same .value) [.sym r, w] = some (.bool true)) : F.val w = F.val (.sym r) := by
    have := hF.made _ _ _ _ h rfl
    have e : F.val w = w := by rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    rw [e] at this ⊢
    exact (eq_of_compared hw (Val.bool.inj this).symm).symm
  unfold Knowledge.actual
  split
  · split
    · split
      · next h => exact said (.inl ⟨_, rfl⟩) h
      · rfl
    · split
      · next h => exact said (.inr ⟨_, rfl⟩) h
      · rfl
    · rfl
  · rfl

theorem valueOf (hF : F.Knows K) {op : Op} {vs : List (Value M)} {v w : Value M} (h : K.valueOf op vs = .ok v) (hv : op.value (vs.map F.val) = some w) : F.val v = w := by
  unfold Knowledge.valueOf at h
  split at h
  · next hm => cases h; rw [hF.actual]; exact hF.made _ _ _ _ hm hv
  · cases h

theorem answer (hF : F.Knows K) {op : Op} {vs : List (Value M)} {b c : Bool} (h : K.answer op vs = .ok b) (hv : op.value (vs.map F.val) = some (.bool c)) : c = b := by
  unfold Knowledge.answer at h
  split at h
  · next hm => cases h; cases (hF.made _ _ _ _ hm hv).symm; rfl
  · cases h

/-- An unknown that an operation made has the value that the operation gives. -/
theorem madeOf (hF : F.Knows K) {v w : Value M} {op : Op} {vs : List (Value M)} (h : K.madeOf v = some (op, vs)) (hw : op.value (vs.map F.val) = some w) : F.val v = w := by
  unfold Knowledge.madeOf at h
  split at h
  case h_2 => cases h
  next op' vs' _ =>
  split at h
  case h_2 => cases h
  next u hm =>
  split at h
  case h_2 => cases h
  next hu =>
  cases h
  rw [areOne_eq hu]; exact hF.made _ _ _ _ hm hw

theorem isUnknown (hF : F.Knows K) {v : Value M} (h : K.clear v = true) : F.isUnknown v = false := by
  cases v with
  | sym r => exact F.isUnknown_sym.2 (hF.known _ (Option.isNone_iff_eq_none.1 h))
  | real x =>
    have said := hF.ofReal x
    rw [eq_of_beq h] at said
    exact F.isUnknown_real.2 said
  | _ => rfl

theorem clear_sym (_ : F.Knows K) {r : Ref} (h : K.clear (.sym r : Value M) = true) : K.shape r = none := Option.isNone_iff_eq_none.1 h

theorem clear_real (_ : F.Knows K) {x : RealTerm} (h : K.clear (.real x : Value M) = true) : K.ofReal x = .unused := eq_of_beq h

/-- Arguments without unknowns are known. -/
theorem of_clears (hF : F.Knows K) : ∀ {vs : List (Value M)}, K.clears vs = true → Known F vs
  | [], _ => fun _ h => by cases h
  | v :: vs, h => by
    simp only [Knowledge.clears, Bool.and_eq_true] at h
    exact known_cons.2 ⟨hF.isUnknown h.1, hF.of_clears h.2⟩

end Filling.Knows

theorem of_nothing {S : Sorts} (v : Val S) : (Knowledge.nothing : Knowledge S).of v = none := by
  unfold Knowledge.of
  cases v with
  | real x => simp only [Knowledge.ofReal]; cases marked x <;> rfl
  | _ => rfl

theorem hasKind_none {S : Sorts} (v : Val S) : (Knowledge.nothing : Knowledge S).hasKind v = true := by
  unfold Knowledge.hasKind Knowledge.of
  cases v with
  | real x => simp only [Knowledge.ofReal]; cases marked x <;> rfl
  | _ => rfl

theorem isHidden_none (v : Value M) : (Knowledge.nothing : Knowledge M.toSorts).isHidden v = false := not_hidden (hasKind_none v)

/-- By the kind of a value, when that is known (`hk`), where all Symbols, Numbers and Strings are treated alike, and all real numbers and mathematical values. -/
macro "by_value" v:ident hF:ident hk:ident : tactic => `(tactic| (cases $v:ident <;> first
  | rfl
  | (rcases Filling.Knows.cases $hF $hk with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl)
  | (rcases Filling.Knows.real_cases $hF (not_hidden $hk) with e | ⟨_, e⟩ <;> rw [e] <;> rfl)))

end Facts
