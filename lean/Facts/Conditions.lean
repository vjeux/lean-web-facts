import Facts.Questions
import Facts.Types

/-!
# Conditions

What a condition of the machine is made of: comparisons, and the predicates of the text (`Ecma.Notation.Pred`). `Knowledge.asks` answers a predicate as the machine does,
when no unknown is in its arguments, or in what it looks at besides them; otherwise it refuses (spec 025 FR2).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation
open EcmaEngine.ShortcutCorrect.Numbers (numIs_of_view)

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- What somebody who runs with unknowns says when nothing is known. -/
def orRefuse {α : Type} : Option α → Except Fault α
  | some a => .ok a
  | none => .error unknownFault

theorem orRefuse_ok {α : Type} {o : Option α} {a : α} (h : orRefuse o = .ok a) : o = some a := by cases o <;> cases h; rfl

theorem orRefuse_error {α : Type} {o : Option α} {why : Fault} (h : orRefuse o = .error why) : why = unknownFault := by cases o <;> cases h; rfl

theorem isPresent_eq (v : Value M) : isPresent (F.val v) = isPresent v := by
  have thing {w : Value M} (hw : isThing w = true) : isPresent w = true := by cases w <;> first | rfl | exact hw | cases hw
  cases v with
  | sym r => obtain ⟨w, e⟩ := F.val_sym_lang r; rw [e]; exact thing (isThing_of w.isLanguageValue)
  | real x => obtain ⟨w, e⟩ := F.val_real_thing x; rw [e]; exact thing w.isThing
  | _ => rfl

/-! ## Comparisons -/

/-- An order that was found is the order of the values, since no unknown has one. -/
theorem compareValues_sound {op : Compare} {v w : Value M} {b : Bool} (hb : compareValues op v w = .ok b) : compareValues op (F.val v) (F.val w) = .ok b := by
  cases v with
  | math a => cases a <;> cases w <;> first
    | exact hb
    | (cases hb; done)
    | (rename_i x; cases x <;> first | exact hb | (cases hb; done))
  | real a => cases a <;> cases w <;> first
    | exact hb
    | (cases hb; done)
    | (rename_i x; cases x <;> first | exact hb | (cases hb; done))
  | _ => cases w <;> first | exact hb | (cases hb; done)

/-- The same, where a Number beside a mathematical value counts by its value. -/
theorem compareByValue_sound {op : Compare} {v w : Value M} {b : Bool} (sv : F.hides v = false) (sw : F.hides w = false) (hb : compareByValue op v w = .ok b) :
    compareByValue op (F.val v) (F.val w) = .ok b := by
  -- by what the values are: a Number beside a real number, or the other way round, or neither
  by_cases hv : ∃ x y, v = .num x ∧ w = .real y
  · obtain ⟨x, y, rfl, rfl⟩ := hv
    have is (w : Value M) (hw : (∃ y, w = .real y) ∨ ∃ m, w = .math m) :
        compareByValue op (.num x) w = match extendedValue x with | some a => compareValues op (.math a) w | none => .ok (op == .ne) := by
      rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (simp only [compareByValue, isMathematical]; cases extendedValue x <;> rfl)
    rw [is _ (.inl ⟨y, rfl⟩)] at hb
    show compareByValue op (.num x) (F.val (.real y)) = _
    rw [is _ ((F.real_cases sw).imp (fun e => ⟨y, e⟩) id)]
    revert hb
    cases extendedValue x with
    | none => exact id
    | some a => exact compareValues_sound (F := F) (v := .math a)
  by_cases hw : ∃ x y, v = .real y ∧ w = .num x
  · obtain ⟨x, y, rfl, rfl⟩ := hw
    have is (v : Value M) (hv : (∃ y, v = .real y) ∨ ∃ m, v = .math m) :
        compareByValue op v (.num x) = match extendedValue x with | some a => compareValues op v (.math a) | none => .ok (op == .ne) := by
      rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (simp only [compareByValue, isMathematical]; cases extendedValue x <;> rfl)
    rw [is _ (.inl ⟨y, rfl⟩)] at hb
    show compareByValue op (F.val (.real y)) (.num x) = _
    rw [is _ ((F.real_cases sv).imp (fun e => ⟨y, e⟩) id)]
    revert hb
    cases extendedValue x with
    | none => exact id
    | some a => exact compareValues_sound (F := F) (v := .real y) (w := .math a)
  cases v with
  | num x => cases w <;> first | exact hb | (cases hb; done) | exact absurd ⟨_, _, rfl, rfl⟩ hv
  | real y => cases w <;> first
    | (cases hb; done)
    | exact absurd ⟨_, _, rfl, rfl⟩ hw
    | (cases y <;> first | exact hb | (cases hb; done))
    | (rename_i z; cases y <;> cases z <;> first | exact hb | (cases hb; done))
  | math a => cases a <;> cases w <;> first
    | exact hb
    | (cases hb; done)
    | (rename_i z; cases z <;> first | exact hb | (cases hb; done))
  | _ => cases w <;> first | exact hb | (cases hb; done)

/-! ## The same answer -/

/-- When the first gives an answer, the second gives the same one. Where both runs have to fail alike, the second has none if the first has none, for the same reason. -/
structure SameAnswer (F : Filling M.toSorts) (x y : Except Fault Bool) : Prop where
  ok : ∀ b, x = .ok b → y = .ok b
  error : ∀ why, F.fails why = true → x = .error why → y = .error why

theorem SameAnswer.of_eq {x y : Except Fault Bool} (h : y = x) : SameAnswer F x y := ⟨fun _ hb => h.trans hb, fun _ _ hx => h.trans hx⟩

theorem SameAnswer.fails {why : Fault} {y : Except Fault Bool} (h : F.fails why = true → y.FailsWith why := by fails) : SameAnswer F (.error why) y :=
  ⟨fun _ e => (by cases e), fun _ both e => by cases e; exact Except.failsWith_eq (h both)⟩

/-- `cases` on what the first side looks at in the arguments, up to `n` values one after the other. What is left are the arguments for which it has an answer
that comes from the store, from an address or from the calls. -/
macro "by_arguments" n:num : tactic => `(tactic| (
  show SameAnswer _ _ _
  peel $n
  all_goals try first
    | exact .of_eq rfl
    | exact .fails (by fails)))
/-- The same for all that it looks at. -/
macro "by_arguments" : tactic => `(tactic| by_arguments 12)

/-! ## Questions about bindings, properties and fields -/

/-- Whether the store says something of a binding, for an Environment Record and a name. -/
def Knowledge.saysBinding (K : Knowledge M.toSorts) : List (Value M) → Bool
  | [.str n, .record env] | [.record env, .str n] => K.saysOf env n
  | _ => true

theorem bindingIs_same (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {f : Binding M.toSorts → Bool} (hf : ∀ b, f (F.binding b) = f b) (vs : List (Value M))
    (hs : K.saysBinding vs = true) : SameAnswer F (bindingIs f vs σ) (bindingIs f (vs.map F.val) τ) := by
  have there (env : Ref) (n : M.Str) (hs : K.saysOf env n = true) : SameAnswer F (match M.binding σ env n with | some b => .ok (f b) | none => .error (.stuck n%"no such binding"))
      (match M.binding τ (F.addr env) n with | some b => .ok (f b) | none => .error (.stuck n%"no such binding")) := by
    rw [h.binding env n hR (hF.saysOf hs)]
    cases M.binding σ env n with
    | none => exact .of_eq rfl
    | some b => exact .of_eq (congrArg Except.ok (hf b))
  by_arguments
  all_goals exact there _ _ hs

/-- Whether the store says something of a property. -/
def Knowledge.saysProperties (K : Knowledge M.toSorts) : List (Value M) → Bool
  | [.prop o k] => K.saysKey o k
  | _ => true

theorem propertyIs_same (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {f : Property M.toSorts → Bool} (hf : ∀ p, f (F.property p) = f p) {vs : List (Value M)}
    (hc : K.clears vs = true) (hs : K.saysProperties vs = true) : SameAnswer F (propertyIs f vs σ) (propertyIs f (vs.map F.val) τ) := by
  by_arguments 3
  next o k =>
  show SameAnswer F _ (match Prim.propertyOf τ (F.addr o) (F.val k) with | some p => .ok (f p) | none => .error (.stuck n%"no such property"))
  rw [propertyOf_eq h hF hR o (show K.clear k = true from (K.clears_cons hc).1) hs]
  show SameAnswer F (match Prim.propertyOf σ o k with | some p => .ok (f p) | none => .error (.stuck n%"no such property")) _
  cases Prim.propertyOf σ o k with
  | none => exact .of_eq rfl
  | some p => exact .of_eq (congrArg Except.ok (hf p))

/-- Whether it is known if the implementation has the fields of a Record. -/
def Knowledge.knowsAsked (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) : Bool := !K.isHidden (M.field σ r Prim.askedBy)

theorem knowsAsked_sound (hF : F.Knows K) {r : Ref} (hk : K.knowsAsked σ r = true) : F.hides (M.field σ r Prim.askedBy) = false :=
  hF.hides (by simpa only [Knowledge.knowsAsked, Bool.not_eq_true'] using hk)

theorem allFieldsOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {r : Ref} (hk : K.knowsAsked σ r = true) (hn : F.secret r = false) :
    Prim.allFieldsOf τ (F.addr r) = (Prim.allFieldsOf σ r).map F.fields := by
  have seen := knowsAsked_sound hF hk
  unfold Prim.allFieldsOf
  rw [h.plain r _ hR, h.fields r hR hn]
  revert seen
  generalize M.field σ r Prim.askedBy = v
  intro seen
  by_kind v seen

theorem hasField_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {r : Ref} (hk : K.knowsAsked σ r = true) (f : Name) (hn : F.hidden r f = false) :
    Prim.hasField τ (F.addr r) f = Prim.hasField σ r f := by
  have seen := knowsAsked_sound hF hk
  unfold Prim.hasField
  rw [h.field r f hR hn, h.plain r Prim.askedBy hR]
  refine (there_eq (match F.val (M.field σ r Prim.askedBy) with | .enum record => .error (.unsupported record) | _ => .ok false : Except Fault Bool) (fun _ => .ok true) _).trans ?_
  cases M.field σ r f <;> first
    | rfl
    | skip
  revert seen
  generalize M.field σ r Prim.askedBy = w
  intro seen
  by_kind w seen

theorem isFullyPopulated_eq (h : Fills M F R) (hR : R σ τ) (d : Ref) : isFullyPopulated τ (F.addr d) = isFullyPopulated σ d := by
  simp only [notSecret, isFullyPopulated, h.said d _ hR, isThere_eq]

theorem allConfigurable_eq (h : Fills M F R) (hR : R σ τ) (o : Ref) (hs : ∀ s, F.unsaid o s = false) : ∀ ks : List (Key M.toSorts), allConfigurable τ (F.addr o) (ks.map F.key) = allConfigurable σ o ks
  | [] => rfl
  | k :: ks => by
    simp only [List.map_cons, allConfigurable, h.prop o k hR (isNamed_none hs k)]
    cases M.prop σ o k with
    | none => rfl
    | some p => simp only [Option.map_some, allConfigurable_eq h hR o hs ks]; cases p <;> rfl

theorem fieldName_eq (hF : F.Knows K) {n : Value M} (hn : K.clear n = true) : Prim.fieldName (F.val n) = Prim.fieldName n := by
  cases n with
  | sym r => rw [hF.sym (hF.clear_sym hn)]; rfl
  | real x => rw [hF.real (hF.clear_real hn)]
  | _ => rfl

/-- Whether what the implementation says of a field of a Record that it has (`Prim.askedBy`) is no unknown that can be anything. -/
def Knowledge.knowsAnswer (K : Knowledge M.toSorts) (σ : M.Store) (record f : Name) : Bool :=
  match M.implementation record [.enum f] σ with
  | some (.ok (v, _)) => !K.isHidden v
  | _ => true

/-- Whether the implementation has a field that isn't in the Record itself. -/
theorem hasAskedField_same (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {record f : Name} (hk : K.knowsAnswer σ record f = true) :
    SameAnswer F (Prim.hasAskedField record f σ) (Prim.hasAskedField record f τ) := by
  have ha : AnswerFilled F R (M.implementation record [.enum f] σ) (M.implementation record [.enum f] τ) :=
    h.implementation record [.enum f] hR (fun v hv => by rw [List.mem_singleton.1 hv]; rfl) fun v hv r e => by rw [List.mem_singleton.1 hv] at e; cases e
  unfold Prim.hasAskedField
  unfold Knowledge.knowsAnswer at hk
  revert ha hk
  generalize M.implementation record [.enum f] σ = x, M.implementation record [.enum f] τ = y
  intro hk ha
  cases ha with
  | none | error => exact .of_eq rfl
  | @ok v => cases v with
    | sym r =>
      obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
      rw [e]
      cases w <;> first
        | (cases hw; done)
        | exact .of_eq rfl
    | real x =>
      rcases hF.real_cases (x := x) (by simpa only [Bool.not_eq_true'] using hk) with e | ⟨_, e⟩ <;> rw [e] <;> exact .of_eq rfl
    | _ => exact .of_eq rfl

/-- Whether it is known if a Record has the field that a value names. -/
def Knowledge.knowsNamed (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) (n : Value M) : Bool :=
  match Prim.fieldName n with
  | some f => K.tellsOf r f && match M.field σ r f, M.field σ r Prim.askedBy with
    | .absent, .enum record => K.knowsAnswer σ record f
    | .absent, w => !K.isHidden w
    | _, _ => true
  | none => true

theorem hasFieldNamed_same (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {r : Ref} {n : Value M} (hn : K.clear n = true) (hk : K.knowsNamed σ r n = true) :
    SameAnswer F (Prim.hasFieldNamed σ r n) (Prim.hasFieldNamed τ (F.addr r) (F.val n)) := by
  unfold Knowledge.knowsNamed at hk
  unfold Prim.hasFieldNamed
  rw [fieldName_eq hF hn]
  revert hk
  cases Prim.fieldName n with
  | none => exact fun _ => .of_eq rfl
  | some f =>
    intro hk
    obtain ⟨hn, hk⟩ := Bool.and_eq_true_iff.1 hk
    simp only [h.field r f hR (hF.tellsOf hn), h.plain r Prim.askedBy hR]
    revert hk
    generalize M.field σ r f = v, M.field σ r Prim.askedBy = w
    have there {v : Value M} (hv : v ≠ .absent) (τ : M.Store) : (match v, F.val w with | .absent, .enum record => Prim.hasAskedField record f τ | v, _ => .ok (!v.isAbsent)) = .ok true := by
      cases v <;> first | rfl | exact absurd rfl hv
    cases v with
    | absent => cases w with
      | enum record => exact fun hk => hasAskedField_same h hF hR hk
      | sym r => intro _; obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r; rw [e]; cases w <;> first | (cases hw; done) | exact .of_eq rfl
      | real x =>
        intro hk
        rcases hF.real_cases (x := x) (by simpa only [Bool.not_eq_true'] using hk) with e | ⟨_, e⟩ <;> rw [e] <;> exact .of_eq rfl
      | _ => exact fun _ => .of_eq rfl
    | sym r => exact fun _ => .of_eq (there (fun e => by have := F.isThing_eq (.sym r); rw [e] at this; cases this) τ)
    | real x => exact fun _ => .of_eq (there (fun e => by have := F.isThing_eq (.real x); rw [e] at this; cases this) τ)
    | _ => exact fun _ => .of_eq rfl

/-- What a function object is known by, when that is found. -/
theorem algorithmOf_some (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {f : Ref} (hk : K.isHidden (M.field σ f n%"Behaviour") = false) {a : Name} (ha : Prim.algorithmOf σ f = some a) :
    Prim.algorithmOf τ (F.addr f) = some a := by
  have seen := hF.hides hk
  unfold Prim.algorithmOf at ha ⊢
  rw [h.plain f _ hR, h.plain f _ hR]
  have called : (match M.field σ f n%"Call" with | .alg a => some a | _ => none) = some a → (match F.val (M.field σ f n%"Call") with | .alg a => some a | _ => none) = some a := by
    cases M.field σ f n%"Call" <;> first | exact id | exact nofun
  revert ha seen
  generalize M.field σ f n%"Behaviour" = v
  intro ha seen
  cases v <;> first
    | exact ha
    | exact called ha
    | (obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang _
       rw [e]
       cases w <;> first
         | (cases hw; done)
         | exact called ha)
    | (rcases F.real_cases seen with e | ⟨_, e⟩ <;> rw [e] <;> exact called ha)

/-! ## Questions about Parse Nodes and texts -/

theorem names_or : ∀ vs : List (Value M), Prim.names (vs.map F.val) = Prim.names vs ∨ F.both = false ∧ Prim.names vs = none
  | [] => .inl rfl
  | v :: vs => by
    cases v with
    | enum x =>
      simp only [List.map_cons, Filling.val, Prim.names]
      rcases names_or vs with ih | ⟨nb, ih⟩ <;> rw [ih]
      · exact .inl rfl
      · exact .inr ⟨nb, rfl⟩
    | sym r => exact F.same_or (.inr rfl) fun both => by rw [List.map_cons, F.both_sym both]; rfl
    | real x => exact F.same_or (.inr rfl) fun both => by rw [List.map_cons, F.both_real both]; rfl
    | _ => exact .inl rfl

theorem hasUseStrict_same (h : Fills M F R) (hR : R σ τ) (t : Ref) (n : ParseNode) : SameAnswer F (hasUseStrict σ t n) (hasUseStrict τ (F.addr t) n) := by
  unfold hasUseStrict
  rw [h.plain t _ hR]
  cases M.field σ t n%"Text" <;> first
    | exact .of_eq rfl
    | exact .fails

theorem aroundIs_same (h : Fills M F R) (hR : R σ τ) (t : Ref) (n : ParseNode) (f : List ParseNode → Bool) : SameAnswer F (aroundIs σ t n f) (aroundIs τ (F.addr t) n f) := by
  unfold aroundIs
  rcases around_or h hR t n with e | ⟨nb, e⟩ <;> rw [e]
  · exact .of_eq rfl
  · exact .fails

theorem aroundIsAny_same (h : Fills M F R) (hR : R σ τ) (t : Ref) (n : ParseNode) (r : Ref) (f : List Name → List ParseNode → Bool) :
    SameAnswer F (aroundIsAny σ t n r f) (aroundIsAny τ (F.addr t) n (F.addr r) f) := by
  unfold aroundIsAny
  rw [h.elems r hR]
  rcases names_or (F := F) (M.elems σ r) with e | ⟨nb, e⟩ <;> rw [e]
  · cases Prim.names (M.elems σ r) with
    | none => exact .of_eq rfl
    | some nts => exact aroundIs_same h hR t n _
  · exact .fails

/-- What has code points in it is no unknown. -/
theorem codePointsVal_sound (h : Fills M F R) (hR : R σ τ) {v : Value M} {cs : List Nat} (hv : Prim.codePointsVal σ v = some cs) :
    Prim.codePointsVal τ (F.val v) = some cs := by
  rcases codePointsVal_or h hR v with e | ⟨-, e⟩
  · exact e.trans hv
  · rw [e] at hv; cases hv

theorem characterNumbers_sound (h : Fills M F R) (hR : R σ τ) {v : Value M} {cs : List Nat} (hv : Prim.characterNumbers σ v = some cs) :
    Prim.characterNumbers τ (F.val v) = some cs := by
  rcases characterNumbers_or h hR v with e | ⟨-, e⟩
  · exact e.trans hv
  · rw [e] at hv; cases hv

theorem codePointsIn_or (h : Fills M F R) (hR : R σ τ) : ∀ vs : List (Value M), codePointsIn τ (vs.map F.val) = codePointsIn σ vs ∨ F.both = false ∧ codePointsIn σ vs = none
  | [] => .inl rfl
  | v :: vs => by
    simp only [List.map_cons, codePointsIn]
    rcases characterNumbers_or h hR v with e | ⟨nb, e⟩ <;> rw [e]
    · rcases codePointsIn_or h hR vs with e | ⟨nb, e⟩ <;> rw [e]
      · exact .inl rfl
      · exact .inr ⟨nb, by cases Prim.characterNumbers σ v <;> rfl⟩
    · exact .inr ⟨nb, rfl⟩

theorem codePointsIn_sound (h : Fills M F R) (hR : R σ τ) {vs : List (Value M)} {cs : List Nat} (hc : codePointsIn σ vs = some cs) :
    codePointsIn τ (vs.map F.val) = some cs := by
  rcases codePointsIn_or h hR vs with e | ⟨_, e⟩
  · rw [e, hc]
  · rw [e] at hc; cases hc

/-- Whether the elements of a value are known, if it is a List, and the text, if it is a Parse Node. -/
def Knowledge.clearElems (K : Knowledge M.toSorts) (σ : M.Store) : Value M → Bool
  | .list r => K.clears (M.elems σ r)
  | .node t _ => !K.isHidden (M.field σ t n%"Text")
  | _ => true

theorem canonicalValue_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {p v : Value M} (hp : K.clear p = true) (hv : K.clear v = true) (ep : K.clearElems σ p = true)
    (ev : K.clearElems σ v = true) : Prim.canonicalValue τ (F.val p) (F.val v) = Prim.canonicalValue σ p v := by
  have known {v : Value M} (hv : K.clearElems σ v = true) (r : Ref) (e : v = .list r) : Known F (M.elems σ r) := by subst e; exact hF.of_clears hv
  have seen {v : Value M} (hv : K.clearElems σ v = true) (t : Ref) (n : ParseNode) (e : v = .node t n) : F.hides (M.field σ t n%"Text") = false := by
    subst e; exact hF.hides (by simpa only [Knowledge.clearElems, Bool.not_eq_true'] using hv)
  simp only [Prim.canonicalValue, Prim.nameOf, codePointsVal_eq h hR (hF.isUnknown hp) (known ep) (seen ep), codePointsVal_eq h hR (hF.isUnknown hv) (known ev) (seen ev)]

/-- A Boolean, if a value is one. -/
def bool? : Value M → Option Bool
  | .bool b => some b
  | _ => none

theorem bool?_some {v : Value M} {b : Bool} (hb : bool? v = some b) : bool? (F.val v) = some b := by cases v <;> first | exact hb | cases hb

/-- The flags of a RegExp Record are Booleans, and where one is an unknown, none is found. -/
theorem flagsOf_sound (h : Fills M F R) (hR : R σ τ) {r : Ref} {p : Bool × Bool} (hp : Prim.flagsOf σ r = some p) : Prim.flagsOf τ (F.addr r) = some p := by
  have of (σ : M.Store) (r : Ref) : Prim.flagsOf σ r =
      match bool? (M.field σ r n%"Unicode"), bool? (M.field σ r n%"UnicodeSets"), bool? (M.field σ r n%"IgnoreCase") with
      | some u, some v, some i => some (u || v, i)
      | _, _, _ => none := by
    unfold Prim.flagsOf
    generalize M.field σ r n%"Unicode" = a, M.field σ r n%"UnicodeSets" = b, M.field σ r n%"IgnoreCase" = c
    cases a <;> try rfl
    cases b <;> try rfl
    cases c <;> rfl
  simp only [notSecret, of, h.said r _ hR] at hp ⊢
  split at hp
  · next hu hv hi => rw [bool?_some hu, bool?_some hv, bool?_some hi]; exact hp
  · cases hp

/-! ## Questions about the calls -/

theorem isRunning_eq (a : AlgId) : ∀ fs : List (Frame M.toSorts), isRunning a (fs.map F.frame) = isRunning a fs
  | [] => rfl
  | .resumed c d :: fs => isRunning_eq a fs
  | .alg id pc L d :: fs => by simp only [List.map_cons, Filling.frame, isRunning, isRunning_eq a fs]

theorem isSortingFor_eq (of : Name → Bool) : ∀ fs : List (Frame M.toSorts), isSortingFor of (fs.map F.frame) = isSortingFor of fs
  | [] => rfl
  | f :: fs => by
    have ih := isSortingFor_eq of fs
    simp only [List.map_cons, isSortingFor, ih]
    cases f with
    | resumed c d => rfl
    | alg id pc L d => cases fs with
      | nil => rfl
      | cons g gs => cases g <;> rfl

/-- Whether it is known what kind of value a parameter has, in an activation of the algorithm `a`. -/
def Knowledge.knowsSays (K : Knowledge M.toSorts) (P : Machine.Program) (a x : Name) (f : Frame M.toSorts) : Bool :=
  match f with
  | .alg id .. => match Nat.beq id a with
    | true => K.hasKind (aliasOf P x f)
    | false => true
  | .resumed .. => true

theorem says_eq (hF : F.Knows K) {P : Machine.Program} {a x : Name} (name : Option Name) {f : Frame M.toSorts} (hk : K.knowsSays P a x f = true) :
    says P a x name (F.frame f) = says P a x name f := by
  unfold says
  rw [aliasOf_frame]
  cases f with
  | resumed c d => rfl
  | alg id pc L d =>
    simp only [Filling.frame]
    simp only [Knowledge.knowsSays] at hk
    revert hk
    generalize aliasOf P x (.alg id pc L d) = v
    cases Nat.beq id a with
    | false => exact fun _ => rfl
    | true => intro hk; by_value v hF hk

/-- The same of the call of PerformEval whose text is being parsed. -/
def Knowledge.knowsDirect (K : Knowledge M.toSorts) (P : Machine.Program) : List (Frame M.toSorts) → Bool
  | .alg id _ _ _ :: caller :: _ => match Nat.beq id n%"ParseText" with
    | true => K.knowsSays P n%"PerformEval" n%"direct" caller
    | false => true
  | _ => true

theorem isDirectEval_eq (hF : F.Knows K) {P : Machine.Program} {fs : List (Frame M.toSorts)} (hk : K.knowsDirect P fs = true) : isDirectEval P (fs.map F.frame) = isDirectEval P fs := by
  rcases fs with _ | ⟨f, _ | ⟨g, fs⟩⟩
  · rfl
  · cases f <;> rfl
  · cases f with
    | resumed c d => rfl
    | alg id pc L d =>
      show (match Nat.beq id n%"ParseText" with | true => says P n%"PerformEval" n%"direct" (some n%"direct-eval") (F.frame g) | false => false) =
        match Nat.beq id n%"ParseText" with | true => says P n%"PerformEval" n%"direct" (some n%"direct-eval") g | false => false
      have hk : (match Nat.beq id n%"ParseText" with | true => K.knowsSays P n%"PerformEval" n%"direct" g | false => true) = true := hk
      revert hk
      cases Nat.beq id n%"ParseText" with
      | false => exact fun _ => rfl
      | true => exact fun hk => says_eq hF _ hk

/-- Whether a value is the object at an address. -/
def isObjectAt (o : Ref) : Value M → Bool
  | .obj r => Nat.beq r o
  | _ => false

/-- Whether the object that a value is isn't another one that can be at the same address as this one (`Filling.shared`). -/
def Knowledge.tellsObject (K : Knowledge M.toSorts) (o : Ref) : Value M → Bool
  | .obj r => K.tells r o
  | _ => true

/-- The same of a Record. -/
def Knowledge.tellsRecord (K : Knowledge M.toSorts) (e : Ref) : Value M → Bool
  | .record r => K.tells r e
  | _ => true

/-- Whether a value is the Record at an address. -/
def isRecordAt (e : Ref) : Value M → Bool
  | .record r => Nat.beq r e
  | _ => false

theorem isObjectAt_eq (hF : F.Knows K) (o : Ref) {v : Value M} (hk : K.hasKind v = true) (ht : K.tellsObject o v = true) : isObjectAt (F.addr o) (F.val v) = isObjectAt o v := by
  cases v with
  | obj r => exact hF.beq_addr ht
  | sym r => rcases hF.cases hk with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | real x => by_real (hF.hides (not_hidden hk))
  | _ => rfl

theorem isRecordAt_eq (hF : F.Knows K) (e : Ref) {v : Value M} (hk : K.isHidden v = false) (ht : K.tellsRecord e v = true) : isRecordAt (F.addr e) (F.val v) = isRecordAt e v := by
  cases v with
  | record r => exact hF.beq_addr ht
  | sym r => by_unknown
  | real x => by_real (hF.hides hk)
  | _ => rfl

/-- Whether it is known, of each call that joins the elements of an object, whether it is the one at `o`. -/
def Knowledge.knowsJoined (K : Knowledge M.toSorts) (P : Machine.Program) (o : Ref) (fs : List (Frame M.toSorts)) : Bool :=
  fs.all fun f => (K.knowsSays P n%"%Array.prototype.join%" n%"O" f && K.knowsSays P n%"%Array.prototype.toLocaleString%" n%"array" f) &&
    (K.tellsObject o (aliasOf P n%"O" f) && K.tellsObject o (aliasOf P n%"array" f))

theorem any_eq {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.any f = l.any g
  | [], _ => rfl
  | a :: l, h => by simp only [List.any_cons, h a (.head _), any_eq fun b hb => h b (.tail _ hb)]

theorem isBeingJoined_eq (hF : F.Knows K) {P : Machine.Program} (o : Ref) {fs : List (Frame M.toSorts)} (hk : K.knowsJoined P o fs = true) :
    isBeingJoined P (F.addr o) (fs.map F.frame) = isBeingJoined P o fs := by
  have of (o : Ref) (fs : List (Frame M.toSorts)) : isBeingJoined P o fs = fs.any fun f => match f with
      | .alg id .. => match Nat.beq id n%"%Array.prototype.join%", Nat.beq id n%"%Array.prototype.toLocaleString%" with
        | true, _ => isObjectAt o (aliasOf P n%"O" f)
        | _, true => isObjectAt o (aliasOf P n%"array" f)
        | _, _ => false
      | .resumed .. => false := by
    unfold isBeingJoined
    congr 1
    funext f
    cases f with
    | resumed c d => rfl
    | alg id pc L d => simp only; cases Nat.beq id n%"%Array.prototype.join%" <;> cases Nat.beq id n%"%Array.prototype.toLocaleString%" <;> rfl
  rw [of, of, List.any_map]
  refine any_eq fun f hf => ?_
  obtain ⟨hk, ht⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 hk f hf)
  have hk := Bool.and_eq_true_iff.1 hk
  have ht := Bool.and_eq_true_iff.1 ht
  simp only [Function.comp, aliasOf_frame]
  cases f with
  | resumed c d => rfl
  | alg id pc L d =>
    simp only [Knowledge.knowsSays] at hk
    simp only [Filling.frame]
    revert hk
    cases Nat.beq id n%"%Array.prototype.join%" with
    | true => exact fun hk => isObjectAt_eq hF o hk.1 ht.1
    | false => cases Nat.beq id n%"%Array.prototype.toLocaleString%" with
      | true => exact fun hk => isObjectAt_eq hF o hk.2 ht.2
      | false => exact fun _ => rfl

/-! ## The predicates of the text -/

/-- Whether it is known of each literal in the first column of a table, up to the one that is the same as a value, whether it is that. -/
def Knowledge.knowsRows (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (byValue : Bool) (v : Value M) : List (Lit × Lit) → Bool
  | [] => true
  | (k, _) :: rows => K.saysLiteral k && match Prim.literal E σ k with
    | .ok w => match K.sameIn byValue v w with
      | some true => true
      | some false => K.knowsRows E σ byValue v rows
      | none => false
    | .error _ => true

/-- Whether no unknown is in what a predicate looks at beside its arguments: in the store, in a table, or in what the implementation answers. -/
def Knowledge.clearBehind (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) : Pred → List (Value M) → Bool
  | .hasDuplicates, .list r :: _ => K.clears (M.elems σ r) && K.allAlone (M.elems σ r)
  | .sameNode, [v, w] => K.tellsApart v w
  | .isWithin, [.node t _, .node t' _] => K.tells t t'
  | .isInTable, .enum table :: v :: more => match E.prog.tables.find? table with
    | some rows => K.knowsRows E σ (!more.isEmpty) v rows
    | none => true
  | .isPropertyValue, [p, v] => K.clearElems σ p && K.clearElems σ v
  | .isPrimaryTimeZone, [.str s] => match M.implementation n%"primaryTimeZone" [.str s] σ with
    | some (.ok (v, _)) => K.clear v
    | _ => true
  | .hasOnlyUtc, [] => match M.implementation n%"hasOnlyUtc" [] σ with
    | some (.ok (v, _)) => K.hasKind v
    | _ => true
  | .hasNoFields, [.record d] => !K.hides d && K.knowsAsked σ d
  | .hasSlotNamed, [.obj o, .enum f] => K.tellsOf o f
  | .hasSlotsOf, [.obj o, .enum k] => match E.prog.slots.find? k with
    | some fs => fs.all (K.tellsOf o)
    | none => true
  | .hasFieldNamed, [.record r, n] => K.knowsNamed σ r n
  | .isDirectEval, [] => K.knowsDirect E.prog E.callers
  | .isBeingJoined, [.obj o] => K.knowsJoined E.prog o E.callers
  | .isForCatchClause, [.record e] => E.callers.all fun f => !K.isHidden (aliasOf E.prog n%"catchEnv" f) && K.tellsRecord e (aliasOf E.prog n%"catchEnv" f)
  | .isIntrinsicName, [.str s] => K.tellsEach (Prim.nameOfUnits 0 (M.strUnits s)) && K.knowsIntrinsics E σ
  | .keepsPrefix, [.obj f] => !K.isHidden (M.field σ f n%"Behaviour")
  | .isUninitialized, vs | .isMutable, vs | .isStrictBinding, vs | .isDeletable, vs | .isIndirect, vs | .hasBinding, vs => K.saysBinding vs
  | .isDataProperty, vs | .isAccessorProperty, vs => K.saysProperties vs
  | .hasOwnProperty, [.obj o, k] => K.saysKey o k
  | .hasNoOwnProperties, [.obj o] | .allConfigurable, [.obj o] => K.saysAll o
  | _, _ => true

/-- What a predicate says of an unknown, when that is known: whether an object has a property with that name, whether a Number is finite, how a String begins, and that the text of a
Number has no other characters than such texts have. -/
def Knowledge.asksUnknown (K : Knowledge M.toSorts) (σ : M.Store) (p : Pred) (vs : List (Value M)) : Told M.toSorts Bool :=
  match p, vs with
  | .hasOwnProperty, [.obj o, v] => match K.isText v && K.saysAll o with
    | true => K.isKey v (M.propKeys σ o)
    | false => .error none
  | .isFinite, [v] => match K.isNumber v with
    | true => (K.isOneOf v [.num M.numNaN, .num (M.numOf .posInf), .num (M.numOf .negInf)]).map not
    | false => .error none
  | .startsWith, [v, .str t] => match K.isText v, K.beginsWith (K.partsOf v) (M.strUnits t) with
    | true, some b => .ok b
    | _, _ => .error none
  | .hasCodePointsOtherThan, [v, .list r] => match K.textOf v, codePointsIn σ (M.elems σ r) with
    | some _, some allowed => match numberCharacters.all fun u => allowed.any (Nat.beq u) with
      | true => .ok false
      | false => .error none
    | _, _ => .error none
  | _, _ => .error none

/-- What a predicate says, when that is so whatever the unknowns are. -/
def Knowledge.asks (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (p : Pred) (vs : List (Value M)) : Except Fault Bool :=
  match K.clears vs && K.clearBehind E σ p vs with
  | true => predicate E σ p vs
  | false => orRefuse (K.asksUnknown σ p vs).toOption

theorem anySame_eq (hF : F.Knows K) (b : Bool) {v : Value M} (hv : K.clear v = true) (ha : K.alone v = true) : ∀ {vs : List (Value M)}, K.clears vs = true →
    (vs.map F.val).any (sameIn b (F.val v)) = vs.any (sameIn b v)
  | [], _ => rfl
  | w :: ws, h => by
    have h := K.clears_cons h
    simp only [List.map_cons, List.any_cons, sameIn_eq hF b v w hv h.1 (tellsApart_of_alone ha w), anySame_eq hF b hv ha h.2]

theorem hasDuplicatesByValue_eq (hF : F.Knows K) : ∀ {vs : List (Value M)}, K.clears vs = true → K.allAlone vs = true →
    hasDuplicates isSameByValue (vs.map F.val) = hasDuplicates isSameByValue vs
  | [], _, _ => rfl
  | v :: vs, h, ha => by
    have h := K.clears_cons h
    have ha := K.allAlone_cons ha
    have this : (vs.map F.val).any (isSameByValue (F.val v)) = vs.any (isSameByValue v) := anySame_eq hF true h.1 ha.1 h.2
    simp only [List.map_cons, hasDuplicates, hasDuplicatesByValue_eq hF h.2 ha.2, this]

theorem isInRows_same (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {byValue : Bool} {v : Value M} : ∀ {rows : List (Lit × Lit)},
    K.knowsRows E σ byValue v rows = true → SameAnswer F (Prim.isInRows E (sameIn byValue v) σ rows) (Prim.isInRows (F.env E) (sameIn byValue (F.val v)) τ rows)
  | [], _ => .of_eq rfl
  | (k, _) :: rows, hk => by
    unfold Knowledge.knowsRows at hk
    obtain ⟨hs, hk⟩ := Bool.and_eq_true_iff.1 hk
    have same : K.literal E σ k = Prim.literal E σ k := by unfold Knowledge.literal; rw [hs]
    unfold Prim.isInRows
    cases hl : Prim.literal E σ k with
    | error => rw [← same] at hl; exact .fails fun fails => by rw [literal_fails h hF hR hl fails]; failed
    | ok w =>
      rw [hl] at hk
      rw [literal_ok h hF hR (same.trans hl)]
      simp only
      cases hs : K.sameIn byValue v w with
      | none => simp only [hs] at hk; cases hk
      | some b =>
        rw [Knowledge.sameIn_sound hF hs, Knowledge.sameIn_here hs]
        cases b with
        | true => exact .of_eq rfl
        | false => simp only [hs] at hk; exact isInRows_same h hF hR hk

/-- A predicate says of the arguments what it says of them with the unknowns filled in. -/
abbrev AsksAlike (F : Filling M.toSorts) (E : Env M) (σ τ : M.Store) (p : Pred) (vs : List (Value M)) : Prop :=
  SameAnswer F (predicate E σ p vs) (predicate (F.env E) τ p (vs.map F.val))

namespace Preds
variable (vs : List (Value M))

/-! ### By the arguments and the calls -/

theorem isIntegerIndex (hF : F.Knows K) (hc : K.clears vs = true) : AsksAlike F E σ τ .isIntegerIndex vs := by
  by_arguments
  next v =>
  cases v with
  | sym r => rw [List.map_cons, hF.sym (hF.clear_sym (K.clears_cons hc).1)]; exact .of_eq rfl
  | real x => rw [List.map_cons, hF.real (hF.clear_real (K.clears_cons hc).1)]; exact .of_eq rfl
  | _ => exact .of_eq rfl

theorem sameNode (hF : F.Knows K) (hc : K.clears vs = true) (hs : K.clearBehind E σ .sameNode vs = true) : AsksAlike F E σ τ .sameNode vs := by
  by_arguments
  next v w => exact .of_eq (congrArg Except.ok (isSame_eq hF v w (K.clears_cons hc).1 (K.clears_cons (K.clears_cons hc).2).1 hs))

theorem isWithin (hF : F.Knows K) (hs : K.clearBehind E σ .isWithin vs = true) : AsksAlike F E σ τ .isWithin vs := by
  by_arguments
  next t n t' m => exact .of_eq (congrArg (fun b => Except.ok (b && n.isWithin m)) (hF.beq_addr hs))

theorem contextStackEmpty : AsksAlike F E σ τ .contextStackEmpty vs := by
  by_arguments
  exact .of_eq (congrArg Except.ok List.isEmpty_map)

theorem isForParseJSON : AsksAlike F E σ τ .isForParseJSON vs := by
  by_arguments
  exact .of_eq (congrArg Except.ok (isRunning_eq _ _))

theorem isSortingTypedArray : AsksAlike F E σ τ .isSortingTypedArray vs := by
  by_arguments
  exact .of_eq (congrArg Except.ok (isSortingFor_eq _ _))

theorem isSortingCopy : AsksAlike F E σ τ .isSortingCopy vs := by
  by_arguments
  exact .of_eq (congrArg Except.ok (isSortingFor_eq _ _))

theorem isDirectEval (hF : F.Knows K) (hs : K.clearBehind E σ .isDirectEval vs = true) : AsksAlike F E σ τ .isDirectEval vs := by
  by_arguments
  exact .of_eq (congrArg Except.ok (isDirectEval_eq hF hs))

theorem isBeingJoined (hF : F.Knows K) (hs : K.clearBehind E σ .isBeingJoined vs = true) : AsksAlike F E σ τ .isBeingJoined vs := by
  by_arguments
  exact .of_eq (congrArg Except.ok (isBeingJoined_eq hF _ hs))

theorem isForCatchClause (hF : F.Knows K) (hs : K.clearBehind E σ .isForCatchClause vs = true) : AsksAlike F E σ τ .isForCatchClause vs := by
  by_arguments
  next r =>
  refine .of_eq (congrArg Except.ok ?_)
  show (E.callers.map F.frame).any (fun f => isRecordAt (F.addr r) (aliasOf E.prog n%"catchEnv" f)) = E.callers.any fun f => isRecordAt r (aliasOf E.prog n%"catchEnv" f)
  rw [List.any_map]
  refine any_eq fun f hf => ?_
  simp only [Function.comp, aliasOf_frame]
  have said := List.all_eq_true.1 (show (E.callers.all fun f => !K.isHidden (aliasOf E.prog n%"catchEnv" f) && K.tellsRecord r (aliasOf E.prog n%"catchEnv" f)) = true from hs) f hf
  obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.1 said
  exact isRecordAt_eq hF r (by simpa only [Bool.not_eq_true'] using hh) ht

/-! ### By the store -/

variable (h : Fills M F R) (hR : R σ τ)
include h hR

theorem isFullyPopulated : AsksAlike F E σ τ .isFullyPopulated vs := by
  by_arguments
  exact .of_eq (congrArg Except.ok (isFullyPopulated_eq h hR _))

theorem isEmpty : AsksAlike F E σ τ .isEmpty vs := by
  by_arguments
  exact .of_eq (congrArg (fun n => Except.ok (Nat.beq n 0)) (h.length _ hR))

theorem hasUseStrictDirective : AsksAlike F E σ τ .hasUseStrictDirective vs := by
  by_arguments
  exact hasUseStrict_same h hR _ _

theorem isInstanceOf : AsksAlike F E σ τ .isInstanceOf vs := by
  by_arguments
  next t s a b =>
  show SameAnswer F (match Prim.textOf σ t (.term a b) with | some u => .ok (M.strIs u s) | none => badTest)
    (match Prim.textOf τ (F.addr t) (.term a b) with | some u => .ok (M.strIs u s) | none => badTest)
  rcases textOf_or h hR t (.term a b) with e | ⟨nb, e⟩ <;> rw [e]
  · exact .of_eq rfl
  · exact .fails

theorem hasCodePointsOtherThan : AsksAlike F E σ τ .hasCodePointsOtherThan vs := by
  by_arguments 4
  next v r =>
  show SameAnswer F
    (match Prim.characterNumbers σ v, codePointsIn σ (M.elems σ r) with
      | some cs, some allowed => .ok (cs.any fun c => !allowed.any (Nat.beq c)) | _, _ => badTest)
    (match Prim.characterNumbers τ (F.val v), codePointsIn τ (M.elems τ (F.addr r)) with
      | some cs, some allowed => .ok (cs.any fun c => !allowed.any (Nat.beq c)) | _, _ => badTest)
  rw [h.elems r hR]
  rcases characterNumbers_or h hR v with e | ⟨nb, e⟩ <;> rw [e]
  · rcases codePointsIn_or h hR (M.elems σ r) with e | ⟨nb, e⟩ <;> rw [e]
    · exact .of_eq rfl
    · cases Prim.characterNumbers σ v <;> exact .fails
  · exact .fails

theorem hasRepeatedCodePoint : AsksAlike F E σ τ .hasRepeatedCodePoint vs := by
  by_arguments 2
  next v =>
  show SameAnswer F (match Prim.characterNumbers σ v with | some cs => .ok (hasRepeated cs) | none => badTest)
    (match Prim.characterNumbers τ (F.val v) with | some cs => .ok (hasRepeated cs) | none => badTest)
  rcases characterNumbers_or h hR v with e | ⟨nb, e⟩ <;> rw [e]
  · exact .of_eq rfl
  · exact .fails

theorem isSingleCodePoint : AsksAlike F E σ τ .isSingleCodePoint vs := by
  by_arguments 6
  next v c =>
  show SameAnswer F (match Prim.codePointsVal σ v with | some [d] => .ok (Nat.beq c d) | some _ => .ok false | none => badTest)
    (match Prim.codePointsVal τ (F.val v) with | some [d] => .ok (Nat.beq c d) | some _ => .ok false | none => badTest)
  rcases codePointsVal_or h hR v with e | ⟨nb, e⟩ <;> rw [e]
  · exact .of_eq rfl
  · exact .fails

theorem isJsonText : AsksAlike F E σ τ .isJsonText vs := by
  by_arguments 2
  next v =>
  show SameAnswer F (match Prim.codePointsVal σ v with | some cs => isMatchedBy E cs n%"JSONText" | none => badTest)
    (match Prim.codePointsVal τ (F.val v) with | some cs => isMatchedBy E cs n%"JSONText" | none => badTest)
  rcases codePointsVal_or h hR v with e | ⟨nb, e⟩ <;> rw [e]
  · exact .of_eq rfl
  · exact .fails

theorem isValidUtf8 : AsksAlike F E σ τ .isValidUtf8 vs := by
  by_arguments
  next r =>
  show SameAnswer F (match Prim.unitsOfVals (M.elems σ r) with | some octets => .ok (Prim.decodeOctets octets).isSome | none => badTest)
    (match Prim.unitsOfVals (M.elems τ (F.addr r)) with | some octets => .ok (Prim.decodeOctets octets).isSome | none => badTest)
  rw [h.elems r hR]
  rcases unitsOfVals_or (F := F) (M.elems σ r) with e | ⟨nb, e⟩ <;> rw [e]
  · exact .of_eq rfl
  · exact .fails

theorem isNestedWithin : AsksAlike F E σ τ .isNestedWithin vs := by
  by_arguments
  exact aroundIsAny_same h hR _ _ _ _

theorem isContainedWithin : AsksAlike F E σ τ .isContainedWithin vs := by
  by_arguments
  exact aroundIsAny_same h hR _ _ _ _

theorem isBodyOf : AsksAlike F E σ τ .isBodyOf vs := by
  by_arguments
  exact aroundIs_same h hR _ _ _

variable (hF : F.Knows K)
include hF

theorem hasSlotNamed (hs : K.clearBehind E σ .hasSlotNamed vs = true) : AsksAlike F E σ τ .hasSlotNamed vs := by
  by_arguments
  next r f => exact .of_eq (congrArg Except.ok (show isThere (M.field τ (F.addr r) f) = isThere (M.field σ r f) by rw [h.field r f hR (hF.tellsOf hs), isThere_eq]))

theorem hasSlotsOf (hs : K.clearBehind E σ .hasSlotsOf vs = true) : AsksAlike F E σ τ .hasSlotsOf vs := by
  by_arguments
  next r k =>
  have hs : (match E.prog.slots.find? k with | some fs => fs.all (K.tellsOf r) | none => true) = true := hs
  show SameAnswer F (match E.prog.slots.find? k with | some fs => .ok (fs.all fun f => isThere (M.field σ r f)) | none => .error (.unsupported k))
    (match E.prog.slots.find? k with | some fs => .ok (fs.all fun f => isThere (M.field τ (F.addr r) f)) | none => .error (.unsupported k))
  revert hs
  cases E.prog.slots.find? k with
  | none => exact fun _ => .of_eq rfl
  | some fs => exact fun hs => .of_eq (congrArg Except.ok (all_eq fun f hf => by rw [h.field r f hR (hF.tellsOf (List.all_eq_true.1 hs f hf)), isThere_eq]))

theorem hasBinding (hs : K.clearBehind E σ .hasBinding vs = true) : AsksAlike F E σ τ .hasBinding vs := by
  by_arguments
  next env n =>
    exact .of_eq (congrArg Except.ok (show (M.binding τ (F.addr env) n).isSome = (M.binding σ env n).isSome by rw [h.binding env n hR (hF.saysOf hs), Option.isSome_map]))

theorem hasNoOwnProperties (hs : K.clearBehind E σ .hasNoOwnProperties vs = true) : AsksAlike F E σ τ .hasNoOwnProperties vs := by
  by_arguments
  next r =>
    exact .of_eq (congrArg Except.ok (show (M.propKeys τ (F.addr r)).isEmpty = (M.propKeys σ r).isEmpty by rw [h.propKeys r hR (hF.saysAll hs), List.isEmpty_map]))

theorem allConfigurable (hs : K.clearBehind E σ .allConfigurable vs = true) : AsksAlike F E σ τ .allConfigurable vs := by
  by_arguments
  next r =>
  refine .of_eq (congrArg Except.ok ?_)
  show Machine.allConfigurable τ (F.addr r) (M.propKeys τ (F.addr r)) = _
  rw [h.propKeys r hR (hF.saysAll hs)]
  exact allConfigurable_eq h hR r (hF.saysAll hs) _

theorem hasDuplicates (hc : K.clearBehind E σ .hasDuplicates vs = true) : AsksAlike F E σ τ .hasDuplicates vs := by
  by_arguments
  next r =>
    refine .of_eq ?_
    show Except.ok (Machine.hasDuplicates isSame (M.elems τ (F.addr r))) = Except.ok (Machine.hasDuplicates isSame (M.elems σ r))
    obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 hc
    rw [h.elems r hR, hasDuplicates_eq hF hc ha]
  next r _ _ =>
    refine .of_eq ?_
    show Except.ok (Machine.hasDuplicates isSameByValue (M.elems τ (F.addr r))) = Except.ok (Machine.hasDuplicates isSameByValue (M.elems σ r))
    obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 hc
    rw [h.elems r hR, hasDuplicatesByValue_eq hF hc ha]

theorem hasNoFields (hs : K.clearBehind E σ .hasNoFields vs = true) : AsksAlike F E σ τ .hasNoFields vs := by
  by_arguments
  next d =>
  refine .of_eq ?_
  show (Prim.allFieldsOf τ (F.addr d)).map (·.isEmpty) = (Prim.allFieldsOf σ d).map (·.isEmpty)
  obtain ⟨hn, hs⟩ := Bool.and_eq_true_iff.1 hs
  rw [allFieldsOf_eq h hF hR hs (hF.hidesNot (by simpa only [Bool.not_eq_true'] using hn))]
  cases Prim.allFieldsOf σ d with
  | error e => rfl
  | ok fs => exact congrArg Except.ok List.isEmpty_map

theorem hasOwnProperty (hc : K.clears vs = true) (hs : K.clearBehind E σ .hasOwnProperty vs = true) : AsksAlike F E σ τ .hasOwnProperty vs := by
  by_arguments 4
  next o k =>
  refine .of_eq ?_
  show (match (F.val k).key? with | some k => .ok (M.prop τ (F.addr o) k).isSome | none => badTest : Except Fault Bool) =
    match k.key? with | some k => .ok (M.prop σ o k).isSome | none => badTest
  rw [hF.key? (K.clears_cons (K.clears_cons hc).2).1]
  cases hk : k.key? with
  | none => rfl
  | some k => exact congrArg Except.ok (show (M.prop τ (F.addr o) (F.key k)).isSome = (M.prop σ o k).isSome by rw [h.prop o k hR (hF.saysKey hs hk), Option.isSome_map])

theorem hasFieldNamed (hc : K.clears vs = true) (hs : K.clearBehind E σ .hasFieldNamed vs = true) : AsksAlike F E σ τ .hasFieldNamed vs := by
  by_arguments 4
  next r n => exact hasFieldNamed_same h hF hR (K.clears_cons (K.clears_cons hc).2).1 hs

theorem hasOnlyUtc (hs : K.clearBehind E σ .hasOnlyUtc vs = true) : AsksAlike F E σ τ .hasOnlyUtc vs := by
  by_arguments
  have ha : AnswerFilled F R (M.implementation n%"hasOnlyUtc" [] σ) (M.implementation n%"hasOnlyUtc" [] τ) := h.implementation _ [] hR (fun _ hv => by cases hv) fun _ hv => by cases hv
  refine .of_eq ?_
  show Except.ok (match M.implementation n%"hasOnlyUtc" [] τ with | some (.ok (.bool b, _)) => b | _ => true) =
    Except.ok (match M.implementation n%"hasOnlyUtc" [] σ with | some (.ok (.bool b, _)) => b | _ => true)
  have hs : (match M.implementation n%"hasOnlyUtc" [] σ with | some (.ok (v, _)) => K.hasKind v | _ => true) = true := hs
  revert ha hs
  generalize M.implementation n%"hasOnlyUtc" [] σ = x, M.implementation n%"hasOnlyUtc" [] τ = y
  intro ha hs
  cases ha with
  | none | error => rfl
  | @ok v => have hk : K.hasKind v = true := hs; by_value v hF hk

theorem isPrimaryTimeZone (hs : K.clearBehind E σ .isPrimaryTimeZone vs = true) : AsksAlike F E σ τ .isPrimaryTimeZone vs := by
  by_arguments
  next s =>
  have ha : AnswerFilled F R (M.implementation n%"primaryTimeZone" [.str s] σ) (M.implementation n%"primaryTimeZone" [.str s] τ) :=
    h.implementation _ [.str s] hR (fun v hv => by rw [List.mem_singleton.1 hv]; rfl) fun v hv r e => by rw [List.mem_singleton.1 hv] at e; cases e
  refine .of_eq ?_
  show Except.ok (match M.implementation n%"primaryTimeZone" [.str s] τ with | some (.ok (.str primary, _)) => M.strIs s primary | _ => M.strIs s (M.strLit u%"UTC")) =
    Except.ok (match M.implementation n%"primaryTimeZone" [.str s] σ with | some (.ok (.str primary, _)) => M.strIs s primary | _ => M.strIs s (M.strLit u%"UTC"))
  have hs : (match M.implementation n%"primaryTimeZone" [.str s] σ with | some (.ok (v, _)) => K.clear v | _ => true) = true := hs
  revert ha hs
  generalize M.implementation n%"primaryTimeZone" [.str s] σ = x, M.implementation n%"primaryTimeZone" [.str s] τ = y
  intro ha hs
  cases ha with
  | none | error => rfl
  | @ok v => cases v with
    | sym r => rw [hF.sym (hF.clear_sym hs)]
    | real x => rw [hF.real (hF.clear_real hs)]
    | _ => rfl

theorem isPropertyValue (hc : K.clears vs = true) (hs : K.clearBehind E σ .isPropertyValue vs = true) : AsksAlike F E σ τ .isPropertyValue vs := by
  by_arguments
  next p v =>
  obtain ⟨ep, ev⟩ := Bool.and_eq_true_iff.1 (show (K.clearElems σ p && K.clearElems σ v) = true from hs)
  exact .of_eq (congrArg (fun o : Option Name => Except.ok o.isSome) (canonicalValue_eq h hF hR (K.clears_cons hc).1 (K.clears_cons (K.clears_cons hc).2).1 ep ev))

theorem isInTable (hs : K.clearBehind E σ .isInTable vs = true) : AsksAlike F E σ τ .isInTable vs := by
  by_arguments
  next t v more =>
  show SameAnswer F (match E.prog.tables.find? t with | some rows => Prim.isInRows E (sameIn (!more.isEmpty) v) σ rows | none => .error (.unsupported t))
    (match E.prog.tables.find? t with | some rows => Prim.isInRows (F.env E) (sameIn (!(more.map F.val).isEmpty) (F.val v)) τ rows | none => .error (.unsupported t))
  rw [List.isEmpty_map]
  have hs : (match E.prog.tables.find? t with | some rows => K.knowsRows E σ (!more.isEmpty) v rows | none => true) = true := hs
  revert hs
  cases E.prog.tables.find? t with
  | none => exact fun _ => .of_eq rfl
  | some rows => exact fun hs => isInRows_same h hF hR hs

theorem keepsPrefix (hs : K.clearBehind E σ .keepsPrefix vs = true) : AsksAlike F E σ τ .keepsPrefix vs := by
  by_arguments
  next r =>
  show SameAnswer F (match Prim.algorithmOf σ r with | some a => .ok (M.keepsPrefix a) | none => badTest)
    (match Prim.algorithmOf τ (F.addr r) with | some a => .ok (M.keepsPrefix a) | none => badTest)
  cases ha : Prim.algorithmOf σ r with
  | none => exact .fails
  | some a => rw [algorithmOf_some h hF hR (Bool.not_eq_true' _ |>.mp hs) ha]; exact .of_eq rfl

omit hF in
theorem hasCanonical : AsksAlike F E σ τ .hasCanonical vs := by
  by_arguments
  next A r c =>
  show SameAnswer F (match Prim.flagsOf σ r with | some (u, i) => .ok (Prim.hasCanonical M.unicode u i A.chars c) | none => badTest)
    (match Prim.flagsOf τ (F.addr r) with | some (u, i) => .ok (Prim.hasCanonical M.unicode u i A.chars c) | none => badTest)
  cases hp : Prim.flagsOf σ r with
  | none => exact .fails
  | some p => rw [flagsOf_sound h hR hp]; exact .of_eq rfl

theorem isIntrinsicName (hs : K.clearBehind E σ .isIntrinsicName vs = true) : AsksAlike F E σ τ .isIntrinsicName vs := by
  by_arguments
  next s =>
  refine .of_eq (congrArg Except.ok ?_)
  show (Prim.intrinsic (F.env E) (Prim.nameOfUnits 0 (M.strUnits s)) τ).isSome = _
  obtain ⟨hn, hs⟩ := Bool.and_eq_true_iff.1 hs
  rw [intrinsic_eq h hF hR hs _ (hF.tellsEach hn), Option.isSome_map]

end Preds

/-- A Number is finite when it is neither *NaN* nor an infinity (§6.1.6.1). -/
theorem finite_answer (x : M.Number) : (match M.numView x with | .real _ | .negZero => .ok true | _ => .ok false : Except Fault Bool) =
    .ok !isAmong (.num x) [.num M.numNaN, .num (M.numOf .posInf), .num (M.numOf .negInf)] := by
  have inf := M.laws.numView_of_inf
  have same (y : M.Number) : isSame (.num x : Value M) (.num y) = M.numIs x y := rfl
  generalize hx : M.numView x = v
  simp only [isAmong, same, numIs_of_view hx M.laws.numView_nan, numIs_of_view hx inf.1, numIs_of_view hx inf.2]
  cases v <;> rfl

/-- What is said of a predicate about an unknown is so. -/
theorem asksUnknown_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {p : Pred} {vs : List (Value M)} {b : Bool} (hb : K.asksUnknown σ p vs = .ok b) :
    predicate (F.env E) τ p (vs.map F.val) = .ok b := by
  unfold Knowledge.asksUnknown at hb
  split at hb
  · next o v =>
    split at hb
    · next ht =>
      obtain ⟨ht, says⟩ := Bool.and_eq_true_iff.1 ht
      obtain ⟨s, hs⟩ := isText_sound hF ht
      rw [List.map_cons, List.map_cons, List.map_nil, hs]
      show Except.ok (M.prop τ (F.addr o) (.str s)).isSome = _
      rw [M.laws.prop_isSome, h.propKeys o hR (hF.saysAll says), isKey_sound hF hs hb]
    · cases hb
  · next v =>
    split at hb
    · next hn =>
      obtain ⟨x, hx⟩ := isNumber_sound hF hn
      obtain ⟨c, hc, rfl⟩ : ∃ c, K.isOneOf v [.num M.numNaN, .num (M.numOf .posInf), .num (M.numOf .negInf)] = .ok c ∧ (!c) = b := by
        cases hc : K.isOneOf v [.num M.numNaN, .num (M.numOf .posInf), .num (M.numOf .negInf)] with
        | error => rw [hc] at hb; cases hb
        | ok c => rw [hc] at hb; cases hb; exact ⟨c, rfl, rfl⟩
      have said := isOneOf_sound hF hc
      rw [hx] at said
      rw [List.map_cons, List.map_nil, hx, ← said]
      exact finite_answer x
    · cases hb
  · next v t =>
    split at hb
    · next ht hs =>
      cases hb
      obtain ⟨s, hv⟩ := isText_sound hF ht
      have spelled : Spells [F.val v] (M.strUnits s) := by rw [hv, ← List.append_nil (M.strUnits s)]; exact .cons s .nil
      rw [List.map_cons, List.map_cons, List.map_nil, hv]
      exact congrArg Except.ok ((startsWith_eq s t).trans (beginsWith_sound hF (partsOf_spells hF spelled) hs))
    · cases hb
  · next v r =>
    split at hb
    · next w allowed ht hc =>
      split at hb
      · next all =>
        cases hb
        obtain ⟨x, _, hx⟩ := textOf_sound hF ht
        rw [List.map_cons, List.map_cons, List.map_nil, hx]
        show (match Prim.characterNumbers τ (.str (M.strOfUnits (numberUnits x))), codePointsIn τ (M.elems τ (F.addr r)) with
          | some cps, some allowed => Except.ok (cps.any fun cp => !allowed.any (Nat.beq cp))
          | _, _ => badTest) = _
        rw [h.elems r hR, codePointsIn_sound h hR hc]
        show Except.ok ((M.strUnits (M.strOfUnits (numberUnits x))).any fun cp => !allowed.any (Nat.beq cp)) = _
        rw [M.laws.strUnits_of _ (numberUnits_short x).2]
        refine congrArg Except.ok (List.any_eq_false.2 fun u hu => ?_)
        rw [List.all_eq_true.1 all u (numberUnits_characters x u hu)]
        decide
      · cases hb
    · cases hb
  · cases hb

/-! ### Where nothing is unknown, every check says yes -/

section
variable (E : Env M) (σ : M.Store)

theorem knowsAsked_nothing (r : Ref) : (Knowledge.nothing : Knowledge M.toSorts).knowsAsked σ r = true := by rw [Knowledge.knowsAsked, isHidden_none]; rfl

theorem knowsSays_nothing (P : Machine.Program) (a x : Name) (f : Frame M.toSorts) : (Knowledge.nothing : Knowledge M.toSorts).knowsSays P a x f = true := by
  unfold Knowledge.knowsSays
  split
  · split <;> first | exact hasKind_none _ | rfl
  · rfl

theorem knowsAnswer_nothing (record f : Name) : (Knowledge.nothing : Knowledge M.toSorts).knowsAnswer σ record f = true := by
  unfold Knowledge.knowsAnswer
  split <;> first | (rw [isHidden_none]; rfl) | rfl

theorem knowsNamed_nothing (r : Ref) (n : Value M) : (Knowledge.nothing : Knowledge M.toSorts).knowsNamed σ r n = true := by
  unfold Knowledge.knowsNamed
  split
  · rw [Knowledge.tellsOf_nothing, Bool.true_and]
    split <;> first | exact knowsAnswer_nothing σ _ _ | (rw [isHidden_none]; rfl) | rfl
  · rfl

theorem clearElems_nothing (v : Value M) : (Knowledge.nothing : Knowledge M.toSorts).clearElems σ v = true := by
  unfold Knowledge.clearElems
  split <;> first | exact clears_none _ | (rw [isHidden_none]; rfl) | rfl

theorem knowsRows_nothing (byValue : Bool) (v : Value M) : ∀ rows : List (Lit × Lit), (Knowledge.nothing : Knowledge M.toSorts).knowsRows E σ byValue v rows = true
  | [] => rfl
  | (l, _) :: rows => by
    unfold Knowledge.knowsRows
    rw [show (Knowledge.nothing : Knowledge M.toSorts).saysLiteral l = true by cases l <;> rfl, Bool.true_and]
    cases Prim.literal E σ l with
    | error => rfl
    | ok w =>
      simp only [sameIn_nothing]
      cases sameIn byValue v w with
      | true => rfl
      | false => exact knowsRows_nothing byValue v rows

theorem tellsObject_nothing (o : Ref) (v : Value M) : (Knowledge.nothing : Knowledge M.toSorts).tellsObject o v = true := by
  unfold Knowledge.tellsObject; split <;> first | exact tells_nothing _ _ | rfl

theorem tellsRecord_nothing (e : Ref) (v : Value M) : (Knowledge.nothing : Knowledge M.toSorts).tellsRecord e v = true := by
  unfold Knowledge.tellsRecord; split <;> first | exact tells_nothing _ _ | rfl

theorem clearBehind_nothing (p : Pred) (vs : List (Value M)) : (Knowledge.nothing : Knowledge M.toSorts).clearBehind E σ p vs = true := by
  unfold Knowledge.clearBehind
  split
  · rw [clears_none, allAlone_nothing]; rfl
  · exact tellsApart_nothing _ _
  · exact tells_nothing _ _
  · split <;> first | exact knowsRows_nothing E σ _ _ _ | rfl
  · rw [clearElems_nothing, clearElems_nothing]; rfl
  · split <;> first | exact clear_none _ | rfl
  · split <;> first | exact hasKind_none _ | rfl
  · rw [Knowledge.hides_nothing, knowsAsked_nothing]; rfl
  · rfl
  · split <;> first | rfl | exact List.all_eq_true.2 fun _ _ => rfl
  · exact knowsNamed_nothing σ _ _
  · unfold Knowledge.knowsDirect
    split
    · split <;> first | exact knowsSays_nothing _ _ _ _ | rfl
    · rfl
  · exact List.all_eq_true.2 fun _ _ => by rw [knowsSays_nothing, knowsSays_nothing, tellsObject_nothing, tellsObject_nothing]; rfl
  · exact List.all_eq_true.2 fun _ _ => by rw [isHidden_none, tellsRecord_nothing]; rfl
  · rw [Knowledge.tellsEach_nothing, Bool.true_and]; exact knowsIntrinsics_nothing E σ
  · rw [isHidden_none]; rfl
  all_goals first
    | rfl
    | exact saysKey_nothing _ _
    | (unfold Knowledge.saysBinding; split <;> rfl)
    | (unfold Knowledge.saysProperties; split <;> first | exact saysKey_nothing _ _ | rfl)

end

/-- spec 025 FR2: what is said of a predicate is so, whatever the unknowns are and wherever the cells are. Where nothing is unknown, it has an answer for the machine when it has one
here. -/
theorem Knowledge.asks_same (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (p : Pred) (vs : List (Value M)) :
    SameAnswer F (K.asks E σ p vs) (predicate (F.env E) τ p (vs.map F.val)) := by
  unfold Knowledge.asks
  split
  case h_2 hn =>
    refine ⟨fun b hb => asksUnknown_sound h hF hR (toOption_ok (orRefuse_ok hb)), fun _ both he => ?_⟩
    obtain rfl := orRefuse_error he
    rw [hF.both both, clears_none, clearBehind_nothing] at hn; cases hn
  next ha =>
  simp only [Bool.and_eq_true] at ha
  obtain ⟨hc, hs⟩ := ha
  show AsksAlike F E σ τ p vs
  cases p with
  -- by the arguments alone
  | isFinite | isEven | isOdd | hasAtMostDigits | sameCodeUnits | isStrictModeCode | productionMatches | hasParameter | isMatchedBy | startsWith | startsWithDigits | isReached | has
  | isDeleteError | startsBefore | hasOnlyCharacters | hasOnlyOneCharacter | canCreateDataBlock | canCreateSharedDataBlock | hasDateTimeString | isSuspended | hostSupports
  | hostIsBrowser | implementationDecides => by_arguments
  -- turned into code by lowering
  | isReservedWord | hasDuplicateProto | duplicatesAreFunctions | hasPrivateNameConflict | areReplaceable | isInCriticalSection => by_arguments
  | isIntegerIndex => exact Preds.isIntegerIndex vs hF hc
  | sameNode => exact Preds.sameNode vs hF hc hs
  | isWithin => exact Preds.isWithin vs hF hs
  | contextStackEmpty => exact Preds.contextStackEmpty vs
  | isForParseJSON => exact Preds.isForParseJSON vs
  | isSortingTypedArray => exact Preds.isSortingTypedArray vs
  | isSortingCopy => exact Preds.isSortingCopy vs
  | isDirectEval => exact Preds.isDirectEval vs hF hs
  | isBeingJoined => exact Preds.isBeingJoined vs hF hs
  | isForCatchClause => exact Preds.isForCatchClause vs hF hs
  | isDataProperty | isAccessorProperty => exact propertyIs_same h hF hR (fun p => by cases p <;> rfl) hc hs
  | isUninitialized | isMutable | isStrictBinding | isDeletable | isIndirect => exact bindingIs_same h hF hR (fun b => by cases b <;> rfl) vs hs
  | hasBinding => exact Preds.hasBinding vs h hR hF hs
  | isFullyPopulated => exact Preds.isFullyPopulated vs h hR
  | isEmpty => exact Preds.isEmpty vs h hR
  | hasUseStrictDirective => exact Preds.hasUseStrictDirective vs h hR
  | isInstanceOf => exact Preds.isInstanceOf vs h hR
  | hasCodePointsOtherThan => exact Preds.hasCodePointsOtherThan vs h hR
  | hasRepeatedCodePoint => exact Preds.hasRepeatedCodePoint vs h hR
  | isSingleCodePoint => exact Preds.isSingleCodePoint vs h hR
  | isJsonText => exact Preds.isJsonText vs h hR
  | isValidUtf8 => exact Preds.isValidUtf8 vs h hR
  | isNestedWithin => exact Preds.isNestedWithin vs h hR
  | isContainedWithin => exact Preds.isContainedWithin vs h hR
  | isBodyOf => exact Preds.isBodyOf vs h hR
  | hasSlotNamed => exact Preds.hasSlotNamed vs h hR hF hs
  | hasSlotsOf => exact Preds.hasSlotsOf vs h hR hF hs
  | hasNoOwnProperties => exact Preds.hasNoOwnProperties vs h hR hF hs
  | allConfigurable => exact Preds.allConfigurable vs h hR hF hs
  | hasDuplicates => exact Preds.hasDuplicates vs h hR hF hs
  | hasNoFields => exact Preds.hasNoFields vs h hR hF hs
  | hasOwnProperty => exact Preds.hasOwnProperty vs h hR hF hc hs
  | hasFieldNamed => exact Preds.hasFieldNamed vs h hR hF hc hs
  | hasOnlyUtc => exact Preds.hasOnlyUtc vs h hR hF hs
  | isPrimaryTimeZone => exact Preds.isPrimaryTimeZone vs h hR hF hs
  | isPropertyValue => exact Preds.isPropertyValue vs h hR hF hc hs
  | isInTable => exact Preds.isInTable vs h hR hF hs
  | keepsPrefix => exact Preds.keepsPrefix vs h hR hF hs
  | hasCanonical => exact Preds.hasCanonical vs h hR
  | isIntrinsicName => exact Preds.isIntrinsicName vs h hR hF hs

theorem Knowledge.asks_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {p : Pred} {vs : List (Value M)} {b : Bool} (hb : K.asks E σ p vs = .ok b) :
    predicate (F.env E) τ p (vs.map F.val) = .ok b := (Knowledge.asks_same h hF hR p vs).ok b hb

end Facts
