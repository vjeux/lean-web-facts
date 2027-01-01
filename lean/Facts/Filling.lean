import Ecma.Machine.Config
import Ecma.Machine.Step

/-!
# Unknowns, and filling them in

A run of lean-web's machine in which some values are not known: what the browser gives, or what a choice decides. Such
a value is an *unknown*: a Symbol that stands for it among the values of the machine itself, so that lean-web's own functions compute with
it as long as they only pass it on. What is no value of the language, or need not be one, has a mark in its place: a real number that no step makes (`mark`). That can be a mathematical
value, such as the length of an unknown String, or anything else that a field can hold, such as the Environment Record of a function. A `Filling` says what each unknown is, and where the
cells of the store really are.
What the machine does with the unknowns is what it does with the values that a filling puts in their place, for every
filling: that is what the modules beside this one prove, for each instruction and each primitive.
-/

namespace Facts

open Ecma Ecma.Machine

/-! ## Marks -/

/-- The mark of the unknown `r`: a function of a number, with a name that no text has. -/
def markOf (r : Nat) : RealTerm := .apply n%"#unknown" (.rational ⟨r, 1, by decide, Nat.coprime_one_right _⟩)

/-- Which unknown a real number is the mark of, if it is one. -/
def marked : RealTerm → Option Nat
  | .apply f (.rational q) => match Nat.beq f n%"#unknown", Nat.beq q.den 1, q.num with
    | true, true, .ofNat r => some r
    | _, _, _ => none
  | _ => none

theorem marked_markOf (r : Nat) : marked (markOf r) = some r := rfl

theorem marked_some {x : RealTerm} {r : Nat} (h : marked x = some r) : x = markOf r := by
  unfold marked at h
  split at h
  · next f q =>
    split at h
    · next hf hd hn =>
      cases h
      obtain rfl := Nat.eq_of_beq_eq_true hf
      exact congrArg (fun q => RealTerm.apply _ (.rational q)) (Rat.ext hn (Nat.eq_of_beq_eq_true hd))
    · cases h
  · cases h

section
variable {S : Sorts}

/-- The value that stands for the unknown `r`, when that need not be a value of the language. -/
def mark (r : Nat) : Val S := .real (markOf r)

/-- Whether a value can stand for itself: in a field, a List or a local, as something that is there. A Completion Record can't, nor an optional symbol that
isn't present. A list of values can, so one unknown can be all elements of an Array (spec 028 DEC-1). -/
def isThing : Val S → Bool
  | .absent | .completion _ _ _ | .interval _ _ _ | .prop _ _ => false
  | .node _ n => n.present
  | _ => true

theorem isThing_of {v : Val S} (h : v.isLanguageValue = true) : isThing v = true := by cases v <;> first | rfl | cases h

/-- A value that can. -/
structure Thing (S : Sorts) where
  val : Val S
  isThing : Facts.isThing val = true

/-- A value as such a one, if it is one. -/
def thing? (v : Val S) : Option (Thing S) := if h : isThing v = true then some ⟨v, h⟩ else none

/-- Whether a property key is one of some names. No Symbol is. -/
def isNamed {S : Sorts} (names : S.Str → Bool) : Key S → Bool
  | .str s => names s
  | .sym _ => false

theorem isNamed_none {S : Sorts} {names : S.Str → Bool} (h : ∀ s, names s = false) (k : Key S) : isNamed names k = false := by
  cases k with
  | str s => exact h s
  | sym => rfl

/-- The fields that a store with unknowns can leave open: what a function object has for its own code alone, and the environments of that code. -/
def isSecret (f : Name) : Bool :=
  Nat.beq f n%"Environment" || Nat.beq f n%"ECMAScriptCode" || Nat.beq f n%"FormalParameters" || Nat.beq f n%"SourceText" ||
    Nat.beq f n%"LexicalEnvironment" || Nat.beq f n%"VariableEnvironment" || Nat.beq f n%"OuterEnv"

/-- No prototype has such a name, whatever it is the prototype of. -/
theorem prototype_said (c : Name) : isSecret (c * 2 ^ 80 + n%".prototype") = false := by
  cases h : isSecret (c * 2 ^ 80 + n%".prototype") with
  | false => rfl
  | true =>
    have low : ∀ f : Nat, c * 2 ^ 80 + n%".prototype" = f → f % 2 ^ 80 = n%".prototype" % 2 ^ 80 := fun f e => by rw [← e, Nat.mul_add_mod_self_right]
    have h : c * 2 ^ 80 + n%".prototype" = n%"Environment" ∨ c * 2 ^ 80 + n%".prototype" = n%"ECMAScriptCode" ∨ c * 2 ^ 80 + n%".prototype" = n%"FormalParameters" ∨
        c * 2 ^ 80 + n%".prototype" = n%"SourceText" ∨ c * 2 ^ 80 + n%".prototype" = n%"LexicalEnvironment" ∨ c * 2 ^ 80 + n%".prototype" = n%"VariableEnvironment" ∨
        c * 2 ^ 80 + n%".prototype" = n%"OuterEnv" := by simpa [isSecret, or_assoc] using h
    rcases h with h | h | h | h | h | h | h <;> exact absurd (low _ h) (by decide)

/-- What the unknowns are, and where the cells are. A Symbol is an unknown when `unknown` says what it is: a value of the language, since that is all
that a program can get from outside, and what a property or a variable can have. `marks` says it of the marks, which can be anything that is there. -/
structure Filling (S : Sorts) where
  addr : Ref → Ref
  /-- The cells that can be at one address with others: several here are one there. Nobody changes such a cell, and a step that compares two of them is refused. Every other cell is alone
  at its address. -/
  shared : Ref → Bool := fun _ => false
  addr_inj : ∀ {a b}, addr a = addr b → a = b ∨ (shared a = true ∧ shared b = true)
  /-- The cells that stay as they are, for a piece of a run that changes nothing of what was there: a step that changes one is refused. -/
  stays : Ref → Bool := fun _ => false
  unknown : Ref → Option (LanguageValue S)
  marks : Nat → Option (Thing S) := fun _ => none
  /-- The names of which the store with unknowns says nothing, for the cell at each address: the real one can have a property or a binding with such a name, or none, whatever the store
  with unknowns has there. So the global objects of two programs with other variables are one object, as long as no step asks for these. -/
  unsaid : Ref → S.Str → Bool := fun _ _ => false
  /-- The cells of which nothing is said of the fields in `isSecret`. So two functions that do the same are one object, whatever their code is, as long as no step looks at it. -/
  secret : Ref → Bool := fun _ => false
  /-- Whether both runs have to fail alike, too, whatever the reason is. That can only be asked where nothing is an unknown, and then it holds (`Facts.Relate.step_related`). -/
  both : Bool := false
  pure : both = true → (∀ r, unknown r = none) ∧ (∀ r, marks r = none) ∧ (∀ r s, unsaid r s = false) ∧ (∀ r, shared r = false) ∧ (∀ r, stays r = false) ∧ ∀ r, secret r = false := by exact nofun

namespace Filling

variable (F : Filling S)

/-- The same filling, where nothing is said of some more names. -/
def silent (names : Ref → S.Str → Bool) : Filling S where
  addr := F.addr
  shared := F.shared
  addr_inj := F.addr_inj
  stays := F.stays
  unknown := F.unknown
  marks := F.marks
  unsaid r s := F.unsaid r s || names r s
  secret := F.secret

/-- The same filling, where some more cells keep their secret fields to themselves. -/
def keeping (cells : Ref → Bool) (nb : F.both = false) : Filling S where
  addr := F.addr
  shared := F.shared
  addr_inj := F.addr_inj
  stays := F.stays
  unknown := F.unknown
  marks := F.marks
  unsaid := F.unsaid
  secret r := F.secret r || cells r
  both := F.both
  pure h := Bool.noConfusion (h.symm.trans nb)

/-- Whether nothing is said of a field of the cell at `r`. -/
def hidden (r : Ref) (f : Name) : Bool := F.secret r && isSecret f

/-- Of every other field something is said. -/
theorem hidden_plain {f : Name} (hf : isSecret f = false) (r : Ref) : F.hidden r f = false := by unfold hidden; rw [hf, Bool.and_false]

theorem hidden_none {r : Ref} (h : F.secret r = false) (f : Name) : F.hidden r f = false := by unfold hidden; rw [h, Bool.false_and]

/-- What a real number stands for, when it is the mark of an unknown. -/
def behind (x : RealTerm) : Option (Thing S) := (marked x).bind F.marks

/-- Whether a value is an unknown. -/
def isUnknown : Val S → Bool
  | .sym r => (F.unknown r).isSome
  | .real x => (F.behind x).isSome
  | _ => false

/-- Nothing is an unknown, the store says everything, and each cell is alone at its address: the cells are at other addresses, and that is all. -/
structure Pure : Prop where
  unknown : ∀ r, F.unknown r = none
  marks : ∀ r, F.marks r = none
  unsaid : ∀ r s, F.unsaid r s = false
  shared : ∀ r, F.shared r = false
  stays : ∀ r, F.stays r = false
  secret : ∀ r, F.secret r = false

mutual
/-- A value with its unknowns filled in. -/
def val : Val S → Val S
  | .undefined => .undefined
  | .null => .null
  | .bool b => .bool b
  | .str s => .str s
  | .sym r => match F.unknown r with
    | some w => w.val
    | none => .sym (F.addr r)
  | .num n => .num n
  | .big n => .big n
  | .obj r => .obj (F.addr r)
  | .math x => .math x
  | .enum e => .enum e
  | .list r => .list (F.addr r)
  | .record r => .record (F.addr r)
  | .completion t v w => .completion t (val v) (val w)
  | .closure a vs => .closure a (vals vs)
  | .alg a => .alg a
  | .node t n => .node (F.addr t) n
  | .text s => .text s
  | .real x => match F.behind x with
    | some w => w.val
    | none => .real x
  | .charSet A => .charSet A
  | .interval a n d => .interval a n d
  | .prop o k => .prop (F.addr o) (val k)
  | .rest vs => .rest (vals vs)
  | .absent => .absent
/-- The same for each of some values. -/
def vals : List (Val S) → List (Val S)
  | [] => []
  | v :: vs => val v :: vals vs
end

theorem vals_eq : ∀ vs : List (Val S), F.vals vs = vs.map F.val
  | [] => rfl
  | v :: vs => by rw [vals, vals_eq vs, List.map_cons]

mutual
theorem silent_val (names : Ref → S.Str → Bool) : ∀ v : Val S, (F.silent names).val v = F.val v
  | .completion _ v w => by simp only [val, silent_val names v, silent_val names w]
  | .closure _ vs | .rest vs => by simp only [val, silent_vals names vs]
  | .prop _ k => by simp only [val, silent_val names k]; rfl
  | .sym _ | .real _ | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _
  | .charSet _ | .interval _ _ _ | .absent => rfl
theorem silent_vals (names : Ref → S.Str → Bool) : ∀ vs : List (Val S), (F.silent names).vals vs = F.vals vs
  | [] => rfl
  | v :: vs => by simp only [vals, silent_val names v, silent_vals names vs]
end

mutual
theorem keeping_val (cells : Ref → Bool) (nb : F.both = false) : ∀ v : Val S, (F.keeping cells nb).val v = F.val v
  | .completion _ v w => by simp only [val, keeping_val cells nb v, keeping_val cells nb w]
  | .closure _ vs | .rest vs => by simp only [val, keeping_vals cells nb vs]
  | .prop _ k => by simp only [val, keeping_val cells nb k]; rfl
  | .sym _ | .real _ | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _
  | .charSet _ | .interval _ _ _ | .absent => rfl
theorem keeping_vals (cells : Ref → Bool) (nb : F.both = false) : ∀ vs : List (Val S), (F.keeping cells nb).vals vs = F.vals vs
  | [] => rfl
  | v :: vs => by simp only [vals, keeping_val cells nb v, keeping_vals cells nb vs]
end

theorem isUnknown_sym {r : Ref} : F.isUnknown (.sym r) = false ↔ F.unknown r = none := by
  simp only [isUnknown, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

theorem val_sym {r : Ref} (h : F.unknown r = none) : F.val (.sym r) = .sym (F.addr r) := by rw [val, h]

theorem val_sym_unknown {r : Ref} {w : LanguageValue S} (h : F.unknown r = some w) : F.val (.sym r) = w.val := by rw [val, h]

theorem isUnknown_real {x : RealTerm} : F.isUnknown (.real x) = false ↔ F.behind x = none := by
  simp only [isUnknown, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

theorem val_real {x : RealTerm} (h : F.behind x = none) : F.val (.real x) = .real x := by rw [val, h]

theorem val_real_unknown {x : RealTerm} {w : Thing S} (h : F.behind x = some w) : F.val (.real x) = w.val := by rw [val, h]

/-- A number that no mark looks like stays what it is. -/
theorem val_nearPower (n : Nat) (k : Int) : F.val (.real (.nearPower n k)) = .real (.nearPower n k) := rfl

theorem val_mark {r : Nat} {w : Thing S} (h : F.marks r = some w) : F.val (mark r) = w.val := F.val_real_unknown h

/-- What a real number is, or stands for: something that is there. -/
theorem val_real_thing (x : RealTerm) : ∃ w : Thing S, F.val (.real x) = w.val := by
  cases h : F.behind x with
  | none => exact ⟨⟨.real x, rfl⟩, F.val_real h⟩
  | some w => exact ⟨w, F.val_real_unknown h⟩

/-- Whether a value is the mark of something that is no mathematical value. -/
def hides : Val S → Bool
  | .real x => match F.behind x with
    | some w => match w.val with
      | .math _ => false
      | _ => true
    | none => false
  | _ => false

theorem hides_known {v : Val S} (h : F.isUnknown v = false) : F.hides v = false := by
  cases v with
  | real x => simp only [hides, F.isUnknown_real.1 h]
  | _ => rfl

theorem both_sym (h : F.both = true) (r : Ref) : F.val (.sym r) = .sym (F.addr r) := F.val_sym ((F.pure h).1 r)

theorem both_behind (h : F.both = true) (x : RealTerm) : F.behind x = none := by
  unfold behind
  cases marked x with
  | none => rfl
  | some r => exact (F.pure h).2.1 r

theorem both_real (h : F.both = true) (x : RealTerm) : F.val (.real x) = .real x := F.val_real (F.both_behind h x)

/-- Where both runs have to fail alike, something is said of every field. -/
theorem both_hidden (h : F.both = true) (r : Ref) (f : Name) : F.hidden r f = false := F.hidden_none ((F.pure h).2.2.2.2.2 r) f

theorem both_hides (h : F.both = true) (v : Val S) : F.hides v = false := by
  cases v with
  | real x => simp only [hides, F.both_behind h]
  | _ => rfl

theorem both_isUnknown (h : F.both = true) (v : Val S) : F.isUnknown v = false := by
  cases v with
  | sym r => exact F.isUnknown_sym.2 ((F.pure h).1 r)
  | real x => exact F.isUnknown_real.2 (F.both_behind h x)
  | _ => rfl

/-- Where both runs have to fail alike, what is the same or not there is the same. -/
theorem same_or {α : Type} {x y : Option α} (h : x = y ∨ y = none) (hb : F.both = true → x = y) : x = y ∨ F.both = false ∧ y = none := by
  cases e : F.both with
  | true => exact .inl (hb e)
  | false => exact h.imp_right fun h => ⟨rfl, h⟩

/-- A real number stays one, or it is the mark of a mathematical value, if it hides nothing else. -/
theorem real_cases {x : RealTerm} (h : F.hides (.real x) = false) : F.val (.real x) = .real x ∨ ∃ m, F.val (.real x) = .math m := by
  simp only [hides] at h
  cases hx : F.behind x with
  | none => exact .inl (F.val_real hx)
  | some w =>
    rw [F.val_real_unknown hx]
    rw [hx] at h
    obtain ⟨v, hv⟩ := w
    cases v <;> first
      | exact .inr ⟨_, rfl⟩
      | cases h

/-- A value of the language stays one. -/
theorem isLanguageValue_val (v : Val S) (h : v.isLanguageValue = true) : (F.val v).isLanguageValue = true := by
  cases v <;> first
    | (cases h; done)
    | rfl
    | (rw [val]; split
       · exact LanguageValue.isLanguageValue _
       · rfl)

/-- What is there stays there. -/
theorem isThing_eq (v : Val S) : isThing (F.val v) = isThing v := by
  cases v <;> first
    | rfl
    | (obtain ⟨w, e⟩ := F.val_real_thing _; rw [e]; exact w.isThing)
    | (rw [val]; split
       · exact isThing_of (LanguageValue.isLanguageValue _)
       · rfl)

def lang (v : LanguageValue S) : LanguageValue S := ⟨F.val v.val, F.isLanguageValue_val _ v.isLanguageValue⟩

def thing (w : Thing S) : Thing S := ⟨F.val w.val, (F.isThing_eq w.val).trans w.isThing⟩

def key : Key S → Key S
  | .str s => .str s
  | .sym r => .sym (F.addr r)

def property : Property S → Property S
  | .data v w e c => .data (F.lang v) w e c
  | .accessor g s e c => .accessor (F.lang g) (F.lang s) e c

def binding : Binding S → Binding S
  | .direct v m s d => .direct (F.lang v) m s d
  | .uninitialized m s d => .uninitialized m s d
  | .indirect m n => .indirect (F.val m) n

def locals (L : Array (Val S)) : Array (Val S) := ⟨L.toList.map F.val⟩

def frame : Frame S → Frame S
  | .alg id pc L d => .alg id pc (F.locals L) d
  | .resumed c d => .resumed (F.addr c) d

def fields (fs : List (Name × Val S)) : List (Name × Val S) := fs.map fun p => (p.1, F.val p.2)

/-! ## What stays as it is -/

/-- Whether nobody may change a cell: it is to stay as it is, or others are at its address. -/
def fixed (r : Ref) : Bool := F.shared r || F.stays r

theorem shared_of_fixed {r : Ref} (h : F.fixed r = false) : F.shared r = false := (Bool.or_eq_false_iff.1 h).1

theorem Pure.fixed {F : Filling S} (h : F.Pure) (r : Ref) : F.fixed r = false := by unfold Filling.fixed; rw [h.shared, h.stays]; rfl

/-- A cell that is alone is at another address than any other one. -/
theorem addr_alone {a b : Ref} (alone : F.shared b = false) (h : F.addr a = F.addr b) : a = b :=
  (F.addr_inj h).resolve_right fun both => by rw [alone] at both; cases both.2

/-- Whether a property key is a Symbol that can be at one address with others. -/
def sharesKey : Key S → Bool
  | .str _ => false
  | .sym r => F.shared r

theorem key_inj {a b : Key S} (alone : F.sharesKey b = false) (h : F.key a = F.key b) : a = b := by
  cases a <;> cases b <;> simp only [key, Key.str.injEq, Key.sym.injEq, reduceCtorEq] at h
  · rw [h]
  · rw [F.addr_alone alone h]

/-- Two addresses are the same there when they are here, unless both can be shared. -/
theorem beq_addr {a b : Ref} (h : a = b ∨ F.shared a = false ∨ F.shared b = false) : Nat.beq (F.addr a) (F.addr b) = Nat.beq a b := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
  refine ⟨fun e => ?_, congrArg _⟩
  rcases h with h | h | h
  · exact h
  · exact (F.addr_alone h e.symm).symm
  · exact F.addr_alone h e

theorem val_absent_iff (v : Val S) : F.val v = .absent ↔ v = .absent := by
  constructor
  · intro h
    have there := F.isThing_eq v
    rw [h] at there
    cases v <;> first
      | rfl
      | (cases there; done)
      | (simp only [val] at h; cases h; done)
  · rintro rfl; rfl

theorem isAbsent_val (v : Val S) : (F.val v).isAbsent = v.isAbsent := by
  cases hv : v.isAbsent with
  | true =>
    have : v = .absent := by cases v <;> first | rfl | cases hv
    rw [this]; rfl
  | false =>
    cases h : (F.val v).isAbsent with
    | false => rfl
    | true =>
      have : F.val v = .absent := by revert h; cases F.val v <;> first | exact fun _ => rfl | exact fun h => by cases h
      rw [(F.val_absent_iff v).1 this] at hv; cases hv

theorem find?_fields (f : Name) : ∀ fs : List (Name × Val S), find? f (F.fields fs) = (find? f fs).map F.val
  | [] => rfl
  | (g, v) :: fs => by
    show find? f ((g, F.val v) :: F.fields fs) = _
    unfold find?
    split
    · rfl
    · exact find?_fields f fs

theorem fields_present : ∀ fs : List (Name × Val S), F.fields (present fs) = present (F.fields fs)
  | [] => rfl
  | (f, v) :: fs => by
    show F.fields (present ((f, v) :: fs)) = present ((f, F.val v) :: F.fields fs)
    unfold present
    rw [F.isAbsent_val]
    split
    · exact fields_present fs
    · show (f, F.val v) :: F.fields (present fs) = _; rw [fields_present fs]

theorem fields_without (f : Name) : ∀ fs : List (Name × Val S), F.fields (without f fs) = without f (F.fields fs)
  | [] => rfl
  | (g, v) :: fs => by
    show F.fields (without f ((g, v) :: fs)) = without f ((g, F.val v) :: F.fields fs)
    unfold without
    split
    · exact fields_without f fs
    · show (g, F.val v) :: F.fields (without f fs) = _; rw [fields_without f fs]

theorem fields_withField (f : Name) (v : Val S) : ∀ fs : List (Name × Val S),
    F.fields (withField f v fs) = withField f (F.val v) (F.fields fs)
  | [] => rfl
  | (g, w) :: fs => by
    show F.fields (withField f v ((g, w) :: fs)) = withField f (F.val v) ((g, F.val w) :: F.fields fs)
    unfold withField
    split
    · rfl
    · show (g, F.val w) :: F.fields (withField f v fs) = _; rw [fields_withField f v fs]

theorem fields_setIn (f : Name) (v : Val S) (fs : List (Name × Val S)) :
    F.fields (setIn f v fs) = setIn f (F.val v) (F.fields fs) := by
  unfold setIn
  rw [F.isAbsent_val]
  split
  · exact F.fields_without f fs
  · exact F.fields_withField f v fs

/-! ## Locals -/

theorem nth_map {α β : Type} (f : α → β) (d : α) : ∀ (l : List α) (i : Nat), nth (f d) (l.map f) i = f (nth d l i)
  | [], _ => rfl
  | a :: l, i => by cases i with
    | zero => rfl
    | succ i => exact nth_map f d l i

theorem setNth_map {α β : Type} (f : α → β) (a : α) : ∀ (l : List α) (i : Nat), setNth (f a) (l.map f) i = (setNth a l i).map f
  | [], _ => rfl
  | b :: l, i => by cases i with
    | zero => rfl
    | succ i => show f b :: setNth (f a) (l.map f) i = _; rw [setNth_map f a l i]; rfl

theorem local?_locals (L : Array (Val S)) (i : Nat) : local? (F.locals L) i = F.val (local? L i) :=
  nth_map F.val .absent L.toList i

theorem setLocal_locals (L : Array (Val S)) (i : Nat) (v : Val S) : setLocal (F.locals L) i (F.val v) = F.locals (setLocal L i v) :=
  congrArg Array.mk (setNth_map F.val v L.toList i)

end Filling

end

end Facts
