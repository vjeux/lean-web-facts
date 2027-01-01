import Facts.Knows
import Facts.Records
import Facts.Simple

/-!
# Whether two values are the same

Under a filling, two values without unknowns are the same exactly when they were (§5.2.8). An unknown Number is another value than any String or object
(`Knowledge.same`). And a primitive whose arguments have no unknowns in them does what it did (spec 020 FR2, FR8).
-/

namespace Facts

open Ecma Ecma.Machine

section
variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts}

theorem Knowledge.clear_completion {t : Name} {v w : Value M} (h : K.clear (.completion t v w) = true) : K.clear v = true ∧ K.clear w = true := by
  simpa only [Knowledge.clear, Bool.and_eq_true] using h

theorem Knowledge.clears_cons {v : Value M} {vs : List (Value M)} (h : K.clears (v :: vs) = true) : K.clear v = true ∧ K.clears vs = true := by
  simpa only [Knowledge.clears, Bool.and_eq_true] using h

theorem Filling.Knows.key? (hF : F.Knows K) {v : Value M} (h : K.clear v = true) : (F.val v).key? = v.key?.map F.key := by
  cases v <;> first
    | rfl
    | (rw [hF.sym (hF.clear_sym h)]; rfl)
    | (rw [hF.real (hF.clear_real h)]; rfl)

theorem visit_eq {v : Value M} {o : Option (Value M × Value M)} (h : v.visit = some o) :
    (F.val v).visit = some (o.map fun p => (F.val p.1, F.val p.2)) := by
  cases v with
  | rest vs => cases vs <;> cases h <;> rfl
  | interval a n d => cases n <;> cases h <;> rfl
  | _ => cases h

theorem visit_none {v : Value M} (both : F.both = true) (h : v.visit = none) : (F.val v).visit = none := by
  cases v with
  | rest vs => cases vs <;> cases h
  | interval a n d => cases n <;> cases h
  | sym r => rw [F.both_sym both]; rfl
  | real x => rw [F.both_real both]; rfl
  | _ => rfl

/-- A value of the language stays one. What is none can be a mark that stands for one. -/
theorem Filling.language? {S : Sorts} (F : Filling S) {v : Val S} {w : LanguageValue S} (h : v.language? = some w) : (F.val v).language? = some (F.lang w) := by
  obtain rfl := Val.language?_eq_some.1 h
  exact Val.language?_eq_some.2 rfl

theorem Filling.language?_both {S : Sorts} (F : Filling S) (both : F.both = true) (v : Val S) : (F.val v).language? = v.language?.map F.lang := by
  cases hv : v.language? with
  | some w => exact F.language? hv
  | none => cases v <;> first
    | rfl
    | (cases hv; done)
    | (rw [F.both_real both]; rfl)

variable {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## The same value (§5.2.8)

Two cells that are at one address there are two objects here, and one there. So whether two values are the same says something only where no two such cells are compared. -/

/-- Whether two property keys aren't two Symbols that can be at one address (`Filling.shared`). -/
def Knowledge.tellsKeys {S : Sorts} (K : Knowledge S) : Val S → Val S → Bool
  | .sym a, .sym b => K.tells a b
  | _, _ => true

mutual
/-- Whether two values don't lead to two different cells that can be at one address. -/
def Knowledge.tellsApart {S : Sorts} (K : Knowledge S) : Val S → Val S → Bool
  | .sym a, .sym b | .obj a, .obj b | .list a, .list b | .record a, .record b | .node a _, .node b _ => K.tells a b
  | .prop o k, .prop o' k' => K.tells o o' && K.tellsKeys k k'
  | .completion _ v w, .completion _ v' w' => K.tellsApart v v' && K.tellsApart w w'
  | .closure _ vs, .closure _ ws => K.allApart vs ws
  | _, _ => true
/-- The same of the values of two lists, each with the one at its place. -/
def Knowledge.allApart {S : Sorts} (K : Knowledge S) : List (Val S) → List (Val S) → Bool
  | v :: vs, w :: ws => K.tellsApart v w && K.allApart vs ws
  | _, _ => true
end

theorem tells_of_alone {S : Sorts} {K : Knowledge S} {a : Ref} (h : (!K.shares a) = true) (b : Ref) : K.tells a b = true := by
  unfold Knowledge.tells; rw [h, Bool.or_true]; rfl

mutual
/-- A value that leads to no such cell can be compared with any other. -/
theorem tellsApart_of_alone {S : Sorts} {K : Knowledge S} : ∀ {v : Val S}, K.alone v = true → ∀ w : Val S, K.tellsApart v w = true
  | .sym a, h, w | .obj a, h, w | .list a, h, w | .record a, h, w | .node a _, h, w => by
    cases w <;> first | rfl | exact tells_of_alone h _
  | .prop o k, h, w => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 (show (!K.shares o && K.alone k) = true from h)
    cases w <;> first
      | rfl
      | (next o' k' =>
         show (K.tells o o' && K.tellsKeys k k') = true
         rw [tells_of_alone h₁, Bool.true_and]
         cases k <;> first | rfl | (cases k' <;> first | rfl | exact tells_of_alone h₂ _))
  | .completion _ v w, h, x => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 (show (K.alone v && K.alone w) = true from h)
    cases x <;> first
      | rfl
      | (show (K.tellsApart v _ && K.tellsApart w _) = true; rw [tellsApart_of_alone h₁, tellsApart_of_alone h₂]; rfl)
  | .closure _ vs, h, x => by
    cases x <;> first
      | rfl
      | exact allApart_of_alone (show K.allAlone vs = true from h) _
  | .undefined, _, w | .null, _, w | .bool _, _, w | .str _, _, w | .num _, _, w | .big _, _, w | .math _, _, w | .enum _, _, w | .alg _, _, w | .text _, _, w | .real _, _, w
  | .charSet _, _, w | .interval _ _ _, _, w | .rest _, _, w | .absent, _, w => by cases w <;> rfl
theorem allApart_of_alone {S : Sorts} {K : Knowledge S} : ∀ {vs : List (Val S)}, K.allAlone vs = true → ∀ ws : List (Val S), K.allApart vs ws = true
  | [], _, _ => by unfold Knowledge.allApart; rfl
  | _ :: _, _, [] => by unfold Knowledge.allApart; rfl
  | v :: vs, h, w :: ws => by
    obtain ⟨h₁, h₂⟩ := K.allAlone_cons h
    unfold Knowledge.allApart
    rw [tellsApart_of_alone h₁, allApart_of_alone h₂]; rfl
end

theorem tellsApart_nothing {S : Sorts} (v w : Val S) : (Knowledge.nothing : Knowledge S).tellsApart v w = true := tellsApart_of_alone (alone_nothing v) w

/-- Whether two property keys are the same, as `isSameFlat` asks it of two properties. -/
def sameKeys : Value M → Value M → Bool
  | .str a, .str b => M.strIs a b
  | .sym a, .sym b => Nat.beq a b
  | _, _ => false

theorem isSameFlat_prop (o o' : Ref) (k k' : Value M) : isSameFlat (.prop o k) (.prop o' k') = (Nat.beq o o' && sameKeys k k') := by
  cases k <;> cases k' <;> first
    | rfl
    | exact (Bool.and_false _).symm

/-- A property is no value of another kind. -/
theorem isSameFlat_other (o : Ref) (k w : Value M) (h : ∀ o' k', w ≠ .prop o' k') : isSameFlat (.prop o k) w = false := by
  cases k <;> cases w <;> first
    | rfl
    | exact absurd rfl (h _ _)

theorem sameKeys_eq (hF : F.Knows K) (k k' : Value M) (hk : K.clear k = true) (hk' : K.clear k' = true)
    (ha : K.tellsKeys k k' = true) : sameKeys (F.val k) (F.val k') = sameKeys k k' := by
  have hs := fun r (h : K.clear (.sym r : Value M) = true) => hF.sym (hF.clear_sym h)
  have hx := fun x (h : K.clear (.real x : Value M) = true) => hF.real (hF.clear_real h)
  cases k with
  | sym r =>
    rw [hs r hk]
    cases k' with
    | sym r' => rw [hs r' hk']; exact hF.beq_addr ha
    | real x => rw [hx x hk']; rfl
    | _ => rfl
  | real x =>
    rw [hx x hk]
    cases k' with
    | sym r' => rw [hs r' hk']; rfl
    | real y => rw [hx y hk']
    | _ => rfl
  | _ => cases k' with
    | sym r' => rw [hs r' hk']; rfl
    | real x => rw [hx x hk']; rfl
    | _ => rfl

theorem isSameFlat_eq (hF : F.Knows K) (v w : Value M) (hv : K.clear v = true) (hw : K.clear w = true) (ha : K.tellsApart v w = true) :
    isSameFlat (F.val v) (F.val w) = isSameFlat v w := by
  have hb {a b : Ref} (h : K.tells a b = true) := hF.beq_addr h
  have hs := fun r (h : K.clear (.sym r : Value M) = true) => hF.sym (hF.clear_sym h)
  have hx := fun x (h : K.clear (.real x : Value M) = true) => hF.real (hF.clear_real h)
  cases v with
  | prop o k => cases w with
    | prop o' k' =>
      show isSameFlat (.prop (F.addr o) (F.val k)) (.prop (F.addr o') (F.val k')) = _
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 ha
      rw [isSameFlat_prop, isSameFlat_prop, hb h₁, sameKeys_eq hF k k' hv hw h₂]
    | sym r => rw [hs r hw]; exact (isSameFlat_other _ _ _ (fun _ _ h => by cases h)).trans (isSameFlat_other _ _ _ (fun _ _ h => by cases h)).symm
    | real x => rw [hx x hw]; exact (isSameFlat_other _ _ _ (fun _ _ h => by cases h)).trans (isSameFlat_other _ _ _ (fun _ _ h => by cases h)).symm
    | _ => exact (isSameFlat_other _ _ _ (fun _ _ h => by cases h)).trans (isSameFlat_other _ _ _ (fun _ _ h => by cases h)).symm
  | sym r => rw [hs r hv]; cases w <;> first | rfl | (rw [hs _ hw]; exact hb ha) | (rw [hx _ hw]; rfl)
  | real x => rw [hx x hv]; cases w <;> first | rfl | (rw [hs _ hw]; rfl) | (rw [hx _ hw])
  | _ =>
    cases w <;> first
      | rfl
      | exact hb ha
      | exact congrArg (· && _) (hb ha)
      | (rw [hs _ hw]; rfl)
      | (rw [hx _ hw]; rfl)

mutual
theorem isSameDeep_eq (hF : F.Knows K) : ∀ v w : Value M, K.clear v = true → K.clear w = true → K.tellsApart v w = true → isSameDeep (F.val v) (F.val w) = isSameDeep v w
  | .completion t v w, x, hv, hx, ha => by
    have hv := K.clear_completion hv
    cases x with
    | completion t' v' w' =>
      have hx := K.clear_completion hx
      have ha := Bool.and_eq_true_iff.1 (show (K.tellsApart v v' && K.tellsApart w w') = true from ha)
      simp only [Filling.val, isSameDeep, isSameDeep_eq hF v v' hv.1 hx.1 ha.1, isSameDeep_eq hF w w' hv.2 hx.2 ha.2]
    | sym r => rw [hF.sym (hF.clear_sym hx)]; rfl
    | real x => rw [hF.real (hF.clear_real hx)]; rfl
    | _ => rfl
  | .closure a vs, x, hv, hx, ha => by
    cases x with
    | closure b ws => simp only [Filling.val, isSameDeep, areSameDeep_eq hF vs ws hv hx ha]
    | sym r => rw [hF.sym (hF.clear_sym hx)]; rfl
    | real x => rw [hF.real (hF.clear_real hx)]; rfl
    | _ => rfl
  | .undefined, x, hv, hx, ha | .null, x, hv, hx, ha | .bool _, x, hv, hx, ha | .str _, x, hv, hx, ha | .num _, x, hv, hx, ha | .big _, x, hv, hx, ha | .obj _, x, hv, hx, ha
  | .math _, x, hv, hx, ha | .enum _, x, hv, hx, ha | .list _, x, hv, hx, ha | .record _, x, hv, hx, ha | .alg _, x, hv, hx, ha | .node _ _, x, hv, hx, ha
  | .text _, x, hv, hx, ha | .charSet _, x, hv, hx, ha | .interval _ _ _, x, hv, hx, ha | .prop _ _, x, hv, hx, ha | .rest _, x, hv, hx, ha | .absent, x, hv, hx, ha => by
    exact isSameFlat_eq hF _ x hv hx ha
  | .sym r, x, hv, hx, ha => by
    have := isSameFlat_eq hF (.sym r) x hv hx ha
    rw [hF.sym (hF.clear_sym hv)] at this ⊢
    exact this
  | .real y, x, hv, hx, ha => by
    have := isSameFlat_eq hF (.real y) x hv hx ha
    rw [hF.real (hF.clear_real hv)] at this ⊢
    exact this
theorem areSameDeep_eq (hF : F.Knows K) : ∀ vs ws : List (Value M), K.clears vs = true → K.clears ws = true → K.allApart vs ws = true →
    areSameDeep (F.vals vs) (F.vals ws) = areSameDeep vs ws
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | v :: vs, w :: ws, hv, hw, ha => by
    have hv := K.clears_cons hv
    have hw := K.clears_cons hw
    unfold Knowledge.allApart at ha
    have ha := Bool.and_eq_true_iff.1 ha
    simp only [Filling.vals, areSameDeep, isSameDeep_eq hF v w hv.1 hw.1 ha.1, areSameDeep_eq hF vs ws hv.2 hw.2 ha.2]
end

theorem isSame_eq (hF : F.Knows K) (v w : Value M) (hv : K.clear v = true) (hw : K.clear w = true) (ha : K.tellsApart v w = true) :
    isSame (F.val v) (F.val w) = isSame v w := by
  cases v with
  | completion t a b => exact isSameDeep_eq hF (.completion t a b) w hv hw ha
  | closure a vs => exact isSameDeep_eq hF (.closure a vs) w hv hw ha
  | sym r => have := isSameFlat_eq hF (.sym r) w hv hw ha; rw [hF.sym (hF.clear_sym hv)] at this ⊢; exact this
  | real x => have := isSameFlat_eq hF (.real x) w hv hw ha; rw [hF.real (hF.clear_real hv)] at this ⊢; exact this
  | _ => exact isSameFlat_eq hF _ w hv hw ha

/-- Whether an unknown of a shape is another value than one that has no unknowns in it. -/
def Knowledge.differ {S : Sorts} (K : Knowledge S) (s : Shape) (w : Val S) : Bool := K.clear w && s.differs w

/-- Whether a value is a closure, whatever is in it. -/
def isClosure {S : Sorts} : Val S → Bool
  | .closure _ _ => true
  | _ => false

theorem isClosure_val (hF : F.Knows K) {v : Value M} (h : K.of v = none) : isClosure (F.val v) = isClosure v := by
  cases v with
  | sym r => rw [hF.sym h]; rfl
  | real x => rw [hF.real_none h]
  | _ => rfl

/-- A closure is no other kind of value. -/
theorem isSame_closure {v w : Value M} (h : isClosure v ≠ isClosure w) : isSame v w = false := by
  cases v <;> cases w <;> first
    | exact absurd rfl h
    | rfl
    | (next k _ _ => cases k <;> rfl)

/-- Whether two values are the same, when that is so whatever the unknowns are, and wherever the cells are. -/
def Knowledge.same (K : Knowledge M.toSorts) (v w : Value M) : Option Bool :=
  match K.clear v && K.clear w && K.tellsApart v w with
  | true => some (isSame v w)
  | false => match K.of v, K.of w with
    | some s, none => match K.differ s w with | true => some false | false => none
    | none, some s => match K.differ s v with | true => some false | false => none
    | none, none => match isClosure v == isClosure w with | true => none | false => some false
    | some _, some _ => none

theorem Shape.differs_val (hF : F.Knows K) {s : Shape} {w : Value M} (h : K.differ s w = true) : s.differs (F.val w) = true := by
  simp only [Knowledge.differ, Bool.and_eq_true] at h
  obtain ⟨hc, hd⟩ := h
  cases w <;> first
    | (rw [hF.sym (hF.clear_sym hc)]; cases s <;> first | rfl | exact hd)
    | (rw [hF.real (hF.clear_real hc)]; exact hd)
    | (cases s <;> first | rfl | (cases hd; done))

theorem Knowledge.same_sound (hF : F.Knows K) {v w : Value M} {b : Bool} (h : K.same v w = some b) : isSame (F.val v) (F.val w) = b := by
  unfold Knowledge.same at h
  split at h
  · next hc =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    cases h; exact isSame_eq hF v w hc.1.1 hc.1.2 hc.2
  · split at h
    · next s hs _ =>
      split at h
      · next hd => cases h; exact (Shape.differs_sound (hF.val_has hs) (Shape.differs_val hF hd)).1
      · cases h
    · next s _ hs =>
      split at h
      · next hd => cases h; exact (Shape.differs_sound (hF.val_has hs) (Shape.differs_val hF hd)).2
      · cases h
    · next hv hw =>
      split at h
      · cases h
      · next hc => cases h; exact isSame_closure (by rw [isClosure_val hF hv, isClosure_val hF hw]; exact ne_of_beq_false hc)
    · cases h

/-- The Symbol that stands for an unknown is no value that is known. -/
theorem isSame_unknown {v w : Value M} {s : Shape} (hv : K.of v = some s) (hw : K.clear w = true) : isSame v w = false ∧ isSame w v = false := by
  cases v with
  | sym r =>
    cases w with
    | sym r' =>
      have hn : r ≠ r' := by
        rintro rfl
        rw [Knowledge.clear, show K.shape r = some s from hv] at hw
        cases hw
      exact ⟨Bool.eq_false_iff.2 fun h => hn (Nat.eq_of_beq_eq_true h), Bool.eq_false_iff.2 fun h => hn (Nat.eq_of_beq_eq_true h).symm⟩
    | prop o k => cases k <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | real x =>
    cases w with
    | real y =>
      have hn : x ≠ y := by
        rintro rfl
        have hw : K.ofReal x = .unused := eq_of_beq hw
        have hv : (K.ofReal x).shape = some s := hv
        rw [hw] at hv; cases hv
      exact ⟨decide_eq_false hn, decide_eq_false (Ne.symm hn)⟩
    | prop o k => cases k <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | _ => cases hv

/-- What is so whatever the unknowns are is also what the machine says of the Symbols that stand for them. -/
theorem Knowledge.same_here {v w : Value M} {b : Bool} (h : K.same v w = some b) : isSame v w = b := by
  unfold Knowledge.same at h
  split at h
  · cases h; rfl
  · split at h
    · next hs _ =>
      split at h
      · next hd => cases h; exact (isSame_unknown hs (Bool.and_eq_true_iff.1 hd).1).1
      · cases h
    · next hs =>
      split at h
      · next hd => cases h; exact (isSame_unknown hs (Bool.and_eq_true_iff.1 hd).1).2
      · cases h
    · split at h
      · cases h
      · next hc => cases h; exact isSame_closure (ne_of_beq_false hc)
    · cases h

theorem any_same (hF : F.Knows K) {v : Value M} (hv : K.clear v = true) (ha : K.alone v = true) : ∀ {vs : List (Value M)}, K.clears vs = true →
    (vs.map F.val).any (isSame (F.val v)) = vs.any (isSame v)
  | [], _ => rfl
  | w :: ws, h => by
    have h := K.clears_cons h
    simp only [List.map_cons, List.any_cons, isSame_eq hF v w hv h.1 (tellsApart_of_alone ha w), any_same hF hv ha h.2]

theorem hasDuplicates_eq (hF : F.Knows K) : ∀ {vs : List (Value M)}, K.clears vs = true → K.allAlone vs = true → hasDuplicates isSame (vs.map F.val) = hasDuplicates isSame vs
  | [], _, _ => rfl
  | v :: vs, h, ha => by
    have h := K.clears_cons h
    have ha := K.allAlone_cons ha
    simp only [List.map_cons, hasDuplicates, any_same hF h.1 ha.1 h.2, hasDuplicates_eq hF h.2 ha.2]

/-! ## Primitives, when no argument is unknown -/

/-- A primitive does with the unknowns filled in what it did, when there are none in its arguments. -/
def Carries (p : Env M → List (Value M) → M.Store → Res M (Value M)) : Prop :=
  ∀ {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} (_ : Fills M F R) (_ : F.Knows K) {E : Env M} {σ τ : M.Store} (_ : R σ τ)
    (args : List (Value M)), K.clears args = true → Alike F R F.val (p E args σ) (p (F.env E) (args.map F.val) τ)

theorem Follows.carries {p : Env M → List (Value M) → M.Store → Res M (Value M)} (h : Follows p) : Carries p :=
  fun hs hF _ _ _ hR args hc => h hs hR args (hF.of_clears hc)

/-- What has to be checked before a primitive runs, besides that no unknown is in its arguments. -/
abbrev Check (M : Model) : Type := Knowledge M.toSorts → Env M → List (Value M) → M.Store → Bool

/-- The same for a primitive that compares or reads what is in the store: it does with the unknowns filled in what it did, when `check` says that no unknown matters there. -/
def CarriesIf (check : Check M) (p : Env M → List (Value M) → M.Store → Res M (Value M)) : Prop :=
  ∀ {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} (_ : Fills M F R) (_ : F.Knows K) {E : Env M} {σ τ : M.Store} (_ : R σ τ)
    (args : List (Value M)), K.clears args = true → check K E args σ = true → Alike F R F.val (p E args σ) (p (F.env E) (args.map F.val) τ)

/-- Where nothing else matters, nothing else is checked. -/
theorem Carries.always {p : Env M → List (Value M) → M.Store → Res M (Value M)} (h : Carries p) : CarriesIf (fun _ _ _ _ => true) p :=
  fun hs hF _ _ _ hR args hc _ => h hs hF hR args hc

/-- Whether the operator of the expression that is being evaluated is known. -/
def knowsOperator : Check M := fun K E _ _ => !K.isHidden (operatorOf E)

theorem FollowsOperator.carries {p : Env M → List (Value M) → M.Store → Res M (Value M)} (h : FollowsOperator p) : CarriesIf knowsOperator p :=
  fun hs hF _ _ _ hR args hc ho => h hs hR args (hF.of_clears hc) (hF.hides (by simpa only [knowsOperator, Bool.not_eq_true'] using ho))

/-- What a run with unknowns does in the place of a primitive. -/
abbrev Stand (M : Model) : Type := Knowledge M.toSorts → Env M → List (Value M) → M.Store → Res M (Value M)

/-- What stands for a primitive in a run with unknowns gives what the primitive gives with any values in their place, or refuses. -/
def StandsFor (run : Stand M) (p : Env M → List (Value M) → M.Store → Res M (Value M)) : Prop :=
  ∀ {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} (_ : Fills M F R) (_ : F.Knows K) {E : Env M} {σ τ : M.Store} (_ : R σ τ)
    (args : List (Value M)), Alike F R F.val (run K E args σ) (p (F.env E) (args.map F.val) τ)

/-- The primitive itself, when no unknown is in its arguments and a check says yes. -/
def itself (check : Check M) (p : Env M → List (Value M) → M.Store → Res M (Value M)) : Stand M := fun K E args σ =>
  match K.clears args && check K E args σ with
  | true => p E args σ
  | false => .fail unknownFault σ

/-- The check says yes where nothing is unknown, as it must: then nothing is refused. -/
theorem CarriesIf.stands {check : Check M} {p : Env M → List (Value M) → M.Store → Res M (Value M)} (h : CarriesIf check p) (always : ∀ E args σ, check .nothing E args σ = true) :
    StandsFor (itself check p) p := by
  intro F K R hs hF E σ τ hR args
  unfold itself
  split
  · next hc => rw [Bool.and_eq_true] at hc; exact h hs hF hR args hc.1 hc.2
  · next hc => exact .fail fun both => by rw [hF.both both, clears_none, always] at hc; cases hc

theorem propertyOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (o : Ref) {k : Value M} (hk : K.clear k = true) (hs : K.saysKey o k = true) :
    Prim.propertyOf τ (F.addr o) (F.val k) = (Prim.propertyOf σ o k).map F.property := by
  unfold Prim.propertyOf
  rw [hF.key? hk]
  cases hk' : k.key? with
  | none => rfl
  | some k => exact h.prop o k hR (hF.saysKey hs hk')

theorem attributeOf_eq (p : Property M.toSorts) (a : Name) : Prim.attributeOf (F.property p) a = (Prim.attributeOf p a).map F.val := by
  cases p <;>
    (simp only [Filling.property, Prim.attributeOf]
     repeat' split
     all_goals rfl)

end

/-- Whether the store says something of the property. -/
def saysProperty {M : Model} : Check M := fun K _ args _ => match args with
  | .prop o k :: _ => K.saysKey o k
  | _ => true

namespace Prims
variable {M : Model}

theorem attributeValue : CarriesIf (M := M) saysProperty Prim.attributeValue := by
  intro F K R h hF E σ τ hR args hc hs
  rcases args with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · exact .fail
  · cases v <;> exact .fail
  · cases v with
    | prop o k => cases w with
      | enum a =>
        simp only [List.map_cons, List.map_nil, Filling.val, Prim.attributeValue, propertyOf_eq h hF hR o (show K.clear k = true from (K.clears_cons hc).1) hs]
        cases Prim.propertyOf σ o k with
        | none => exact .fail
        | some p =>
          simp only [Option.map_some, attributeOf_eq]
          cases Prim.attributeOf p a with
          | none => exact .fail
          | some v => exact .ok hR
      | _ => exact .fail
    | _ => exact .fail
  · cases v <;> first | exact .fail | (cases w <;> exact .fail)

end Prims

end Facts
