import Facts.Same

/-!
# What a value is

Whether a value is of a type, a kind or a schema, and what a literal of the standard is, doesn't depend on where the cells are (spec 020 FR2). Of an unknown,
its shape has the answer, or nobody does (spec 025 FR3).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- What is there, as a result: something is there in the place of an unknown, too. -/
theorem there_eq {α : Type} (none : α) (some : Value M → α) (v : Value M) :
    (match F.val v with | .absent => none | w => some w) = match v with | .absent => none | w => some (F.val w) := by
  cases v with
  | sym r => show _ = some (F.val (.sym r)); by_unknown
  | real x => show _ = some (F.val (.real x)); by_thing
  | _ => rfl

theorem isThere_eq (v : Value M) : isThere (F.val v) = isThere v := there_eq false (fun _ => true) v

/-- A field is one of those that a Record has, or it is absent. -/
theorem find?_among {α : Type} {f : Name} : ∀ {fs : List (Name × α)} {v : α}, Ecma.find? f fs = some v → ∃ p ∈ fs, Nat.beq f p.1 = true ∧ p.2 = v
  | [], _, h => by cases h
  | (_, _) :: _, _, h => by
    unfold Ecma.find? at h
    split at h
    · next hf => cases h; exact ⟨_, .head _, hf, rfl⟩
    · obtain ⟨p, hp, hf, e⟩ := find?_among h
      exact ⟨p, .tail _ hp, hf, e⟩

theorem field_among (σ : M.Store) (r : Ref) (f : Name) : M.field σ r f = .absent ∨ ∃ p ∈ M.fields σ r, Nat.beq f p.1 = true ∧ p.2 = M.field σ r f := by
  rw [M.laws.fields_eq]
  cases h : Ecma.find? f (M.fields σ r) with
  | none => exact .inl rfl
  | some v => exact .inr (find?_among h)

/-! ## Internal slots and methods -/

theorem methodOf_val (E : Env M) (k m : Name) : F.val (Prim.methodOf E k m) = Prim.methodOf E k m := by
  unfold Prim.methodOf
  split
  · split <;> rfl
  · rfl

theorem internalMethodOf_eq (h : Fills M F R) (hR : R σ τ) (r : Ref) (m : Name) (hm : F.hidden r m = false) :
    internalMethodOf (F.env E) τ (F.addr r) m = F.val (internalMethodOf E σ r m) := by
  unfold internalMethodOf
  rw [h.field r m hR hm]
  refine (there_eq (Prim.methodOf (F.env E) n%"ordinary object" m) (fun w => w) _).trans ?_
  cases M.field σ r m <;> first
    | rfl
    | exact (methodOf_val E _ m).symm

theorem hasSlot_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (f : Name) {v : Value M} (hk : K.hasKind v = true) (hf : ∀ r, v = .obj r → F.hidden r f = false) :
    hasSlot τ f (F.val v) = hasSlot σ f v := by
  cases v with
  | obj r => simp only [Filling.val, hasSlot, h.field r f hR (hf r rfl), isThere_eq]
  | sym r => rcases hF.cases hk with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | real x => by_real (hF.hides (not_hidden hk))
  | _ => rfl

theorem hasInternalMethod_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (m : Name) {v : Value M} (hk : K.hasKind v = true) (hm : ∀ r, F.hidden r m = false) :
    hasInternalMethod (F.env E) τ m (F.val v) = hasInternalMethod E σ m v := by
  cases v with
  | obj r => simp only [Filling.val, hasInternalMethod, internalMethodOf_eq h hR r m (hm r), isThere_eq]
  | sym r => rcases hF.cases hk with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | real x => by_real (hF.hides (not_hidden hk))
  | _ => rfl

theorem hasMethodOf_eq (h : Fills M F R) (hR : R σ τ) (k : Name) {m : Name} {r : Ref} (hm : F.hides (M.field σ r m) = false) (hn : F.hidden r m = false) :
    hasMethodOf (F.env E) τ k m (F.addr r) = hasMethodOf E σ k m r := by
  have seen : F.hides (internalMethodOf E σ r m) = false := by
    unfold internalMethodOf
    revert hm
    cases M.field σ r m <;> first
      | exact id
      | (intro _; simp only; unfold Prim.methodOf; split <;> first | rfl | (split <;> rfl))
  unfold hasMethodOf
  rw [internalMethodOf_eq h hR r m hn]
  revert seen
  generalize internalMethodOf E σ r m = v
  intro seen
  by_kind v seen

/-- Whether an internal method of a kind of object has a name, or is asked for by it. -/
def isMethod (E : Env M) (m : Name) : Bool :=
  functionMethods.any (Nat.beq · m) || Nat.beq n%"SetPrototypeOf" m || match E.prog.objects.find? n%"ordinary object" with
    | some ms => ms.any fun p => Nat.beq p.1 m
    | none => false

/-- Whether no internal method of ordinary objects has the name of a secret field. -/
def methodsAreSaid (E : Env M) : Bool :=
  match E.prog.objects.find? n%"ordinary object" with
  | some ms => ms.all fun p => !isSecret p.1
  | none => true

/-- Whether no internal method of an object is hidden. -/
def Knowledge.knowsMethods (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (r : Ref) : Bool :=
  (!K.hides r || methodsAreSaid E) && (M.fields σ r).all fun p => !K.isHidden p.2 || !isMethod E p.1

/-- So something is said of each of them. -/
theorem knowsMethods_said (hF : F.Knows K) {r : Ref} (hm : K.knowsMethods E σ r = true) {m : Name} (is : isMethod E m = true) : F.hidden r m = false := by
  rcases Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 hm).1 with h | h
  · exact F.hidden_none (hF.hidesNot (by simpa only [Bool.not_eq_true'] using h)) m
  · refine F.hidden_plain ?_ r
    unfold isMethod at is
    unfold methodsAreSaid at h
    rcases Bool.or_eq_true_iff.1 is with is | is
    · rcases Bool.or_eq_true_iff.1 is with is | is
      · obtain ⟨k, hk, e⟩ := List.any_eq_true.1 is
        rw [← Nat.eq_of_beq_eq_true e]
        exact (by decide : ∀ k ∈ functionMethods, isSecret k = false) k hk
      · rw [← Nat.eq_of_beq_eq_true is]; rfl
    · cases ho : E.prog.objects.find? n%"ordinary object" with
      | none => rw [ho] at is; cases is
      | some ms =>
        rw [ho] at is h
        obtain ⟨p, hp, e⟩ := List.any_eq_true.1 is
        rw [← Nat.eq_of_beq_eq_true e]
        simpa only [Bool.not_eq_true'] using List.all_eq_true.1 h p hp

theorem knowsMethods_sound (hF : F.Knows K) {r : Ref} (hm : K.knowsMethods E σ r = true) {m : Name} (is : isMethod E m = true) : F.hides (M.field σ r m) = false := by
  rcases field_among σ r m with e | ⟨p, hp, hn, e⟩
  · rw [e]; rfl
  · have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hm).2 p hp
    rw [← Nat.eq_of_beq_eq_true hn, is, Bool.not_true, Bool.or_false, Bool.not_eq_true'] at this
    rw [← e]; exact hF.hides this

theorem all_eq {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.all f = l.all g
  | [], _ => rfl
  | a :: l, h => by simp only [List.all_cons, h a (.head _), all_eq fun b hb => h b (.tail _ hb)]

theorem functionMethods_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {r : Ref} (hm : K.knowsMethods E σ r = true) {f : (Name → Name → Bool) → (Name → Bool) → Name → Bool}
    (hf : ∀ {a b : Name → Name → Bool} {c d : Name → Bool} {m : Name}, (∀ k, a k m = b k m) → c m = d m → f a c m = f b d m) :
    functionMethods.all (f (fun k m => hasMethodOf (F.env E) τ k m (F.addr r)) fun m => isThere (internalMethodOf (F.env E) τ (F.addr r) m)) =
      functionMethods.all (f (fun k m => hasMethodOf E σ k m r) fun m => isThere (internalMethodOf E σ r m)) := by
  refine all_eq fun m hin => ?_
  have is : isMethod E m = true := by
    have : functionMethods.any (Nat.beq · m) = true := List.any_eq_true.2 ⟨m, hin, Nat.beq_refl m⟩
    unfold isMethod
    rw [this]; rfl
  have hn := knowsMethods_said hF hm is
  exact hf (fun k => hasMethodOf_eq h hR k (knowsMethods_sound hF hm is) hn) (by rw [internalMethodOf_eq h hR r m hn, isThere_eq])

theorem isMethod_ordinary {ms : List (Name × AlgId)} (ho : E.prog.objects.find? n%"ordinary object" = some ms) {p : Name × AlgId} (hp : p ∈ ms) : isMethod E p.1 = true := by
  unfold isMethod
  rw [ho, Bool.or_eq_true]
  exact .inr (List.any_eq_true.2 ⟨p, hp, Nat.beq_refl _⟩)

theorem isExotic_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (k : Name) {v : Value M} (hk : K.hasKind v = true) (hm : ∀ r, v = .obj r → K.knowsMethods E σ r = true) :
    isExotic (F.env E) τ k (F.val v) = isExotic E σ k v := by
  cases v with
  | obj r =>
    have hm := hm r rfl
    simp only [Filling.val, isExotic, F.env_prog]
    cases ho : E.prog.objects.find? n%"ordinary object" with
    | none => cases E.prog.objects.find? k <;> rfl
    | some ms => cases E.prog.objects.find? k with
      | none => rfl
      | some own =>
        show (ms.all _ && functionMethods.all _) = (ms.all _ && functionMethods.all _)
        refine congr (congrArg and (all_eq fun p hp => ?_))
          (functionMethods_eq h hF hR hm (f := fun a c m => !c m || a k m) fun ha hc => by simp only [ha, hc])
        have seen := knowsMethods_sound hF hm (isMethod_ordinary ho hp)
        simp only [hasMethodOf_eq h hR _ seen (knowsMethods_said hF hm (isMethod_ordinary ho hp))]
  | sym r => rcases hF.cases hk with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | real x => by_real (hF.hides (not_hidden hk))
  | _ => rfl

theorem isOrdinary_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {r : Ref} (hm : K.knowsMethods E σ r = true) : isOrdinary (F.env E) τ (F.addr r) = isOrdinary E σ r := by
  unfold isOrdinary
  rw [F.env_prog]
  cases ho : E.prog.objects.find? n%"ordinary object" with
  | none => rfl
  | some ms =>
    show (ms.all _ && functionMethods.all _) = (ms.all _ && functionMethods.all _)
    exact congr (congrArg and (all_eq fun p hp => hasMethodOf_eq h hR _ (knowsMethods_sound hF hm (isMethod_ordinary ho hp)) (knowsMethods_said hF hm (isMethod_ordinary ho hp))))
      (functionMethods_eq h hF hR hm (f := fun a c m => !c m || a n%"ECMAScript function object" m || a n%"built-in function object" m) fun ha hc => by simp only [ha, hc])

theorem isExtensible_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {v : Value M} (hk : K.hasKind v = true) (he : ∀ r, v = .obj r → K.hasKind (M.field σ r n%"Extensible") = true) :
    isExtensible τ (F.val v) = isExtensible σ v := by
  cases v with
  | obj r =>
    have he := he r rfl
    simp only [notSecret, Filling.val, isExtensible, h.said r _ hR]
    revert he
    generalize M.field σ r n%"Extensible" = w
    intro he
    by_value w hF he
  | sym r => rcases hF.cases hk with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | real x => by_real (hF.hides (not_hidden hk))
  | _ => rfl

theorem isSubschema_env (schema : Name) : ∀ (n : Nat) (k : Name), isSubschema (F.env E) schema n k = isSubschema E schema n k
  | 0, _ => rfl
  | n + 1, k => by
    unfold isSubschema
    simp only [isSubschema_env schema n]
    rfl

theorem isRecordOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (s : Name) {v : Value M} (hk : K.hasKind v = true) : isRecordOf (F.env E) τ s (F.val v) = isRecordOf E σ s v := by
  cases v with
  | record r => simp only [Filling.val, isRecordOf, h.kind r hR, isSubschema_env]
  | sym r => rcases hF.cases hk with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | real x => by_real (hF.hides (not_hidden hk))
  | _ => rfl

/-- Whether what a kind of objects depends on is known: the internal methods, or whether an object is extensible, or whether it has code. -/
def Knowledge.knowsFor (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (k : Kind) (v : Value M) : Bool :=
  match v with
  | .obj r => match k with
    | .array | .stringExotic | .argumentsExotic | .typedArray | .moduleNamespace | .proxy | .boundFunction | .immutablePrototype | .ordinaryObject => K.knowsMethods E σ r
    | .extensibleObject => K.hasKind (M.field σ r n%"Extensible")
    | .ecmaScriptFunction => K.tellsOf r n%"ECMAScriptCode"
    | .ordinaryExtensibleObject => K.knowsMethods E σ r && K.hasKind (M.field σ r n%"Extensible")
    | _ => true
  | _ => true

theorem hasKind_of {v : Value M} (hv : K.of v = none) : K.hasKind v = true := by unfold Knowledge.hasKind; rw [hv]

/-- A value that is no unknown is of the same kinds. -/
theorem isKind_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {v : Value M} (hv : K.of v = none) {k : Kind} (hk : K.knowsFor E σ k v = true) :
    isKind (F.env E) τ (F.val v) k = isKind E σ v k := by
  have hs : ∀ r, v = .sym r → F.val v = .sym (F.addr r) := by rintro r rfl; exact hF.sym hv
  have hx : ∀ x, v = .real x → F.val v = .real x := by rintro x rfl; exact hF.real_none hv
  have kind := hasKind_of hv
  have language : (F.val v).isLanguageValue = v.isLanguageValue := by
    cases v <;> first | rfl | (rw [hs _ rfl] <;> rfl) | (rw [hx _ rfl] <;> rfl)
  have methods (ho : ∀ r, v = .obj r → K.knowsFor E σ k v = K.knowsMethods E σ r) : ∀ r, v = .obj r → K.knowsMethods E σ r = true := fun r e => (ho r e).symm.trans hk
  cases k <;> simp only [isKind] <;> first
    | exact language
    | exact isRecordOf_eq h hF hR _ kind
    | exact hasInternalMethod_eq h hF hR _ kind (F.hidden_plain rfl)
    | exact hasSlot_eq h hF hR _ kind fun r _ => F.hidden_plain rfl r
    | exact hasSlot_eq h hF hR _ kind fun r e => hF.tellsOf (by rw [e] at hk; exact hk)
    | exact isExotic_eq h hF hR _ kind (methods fun _ e => by rw [e]; rfl)
    | exact isExtensible_eq h hF hR kind (fun _ e => by rw [e] at hk; exact hk)
    | (rw [isExotic_eq h hF hR _ kind (methods fun _ e => by rw [e]; rfl), hasInternalMethod_eq h hF hR _ kind (F.hidden_plain rfl)]; done)
    | (cases v <;> first
        | rfl
        | (rw [hs _ rfl] <;> rfl)
        | (rw [hx _ rfl] <;> rfl)
        | (rename_i t n; cases n <;> rfl)
        | exact isOrdinary_eq h hF hR hk
        | (have is : isMethod E n%"SetPrototypeOf" = true := by unfold isMethod; rw [show Nat.beq n%"SetPrototypeOf" n%"SetPrototypeOf" = true from rfl, Bool.or_true]; rfl
           exact hasMethodOf_eq h hR _ (knowsMethods_sound hF hk is) (knowsMethods_said hF hk is))
        | (rename_i r
           obtain ⟨hm, he⟩ := Bool.and_eq_true_iff.1 (show (K.knowsMethods E σ r && K.hasKind (M.field σ r n%"Extensible")) = true from hk)
           show (isOrdinary (F.env E) τ (F.addr r) && isExtensible τ (F.val (.obj r))) = (isOrdinary E σ r && isExtensible σ (.obj r))
           rw [isOrdinary_eq h hF hR hm, isExtensible_eq h hF hR (v := .obj r) rfl fun _ e => by cases e; exact he]))

/-! ## Literals -/

theorem realmOf_eq (h : Fills M F R) (hR : R σ τ) : Prim.realmOf (F.env E) τ = F.val (Prim.realmOf E σ) := by
  obtain ⟨P, callers, cx, ag⟩ := E
  cases cx with
  | nil => rfl
  | cons c cs => exact h.plain c _ hR

/-- Whether the intrinsic objects of the current realm are no hidden part of it. -/
def Knowledge.knowsIntrinsics (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) : Bool :=
  match Prim.realmOf E σ with
  | .record r => !K.isHidden (M.field σ r n%"Intrinsics")
  | v => !K.isHidden v

theorem intrinsic_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (hk : K.knowsIntrinsics E σ = true) (x : Name) (hn : ∀ r, F.hidden r x = false) :
    Prim.intrinsic (F.env E) x τ = (Prim.intrinsic E x σ).map F.val := by
  unfold Knowledge.knowsIntrinsics at hk
  unfold Prim.intrinsic
  rw [realmOf_eq h hR]
  revert hk
  generalize Prim.realmOf E σ = v
  intro hk
  cases v with
  | record r =>
    have hk : (!K.isHidden (M.field σ r n%"Intrinsics")) = true := hk
    simp only [notSecret, Filling.val, h.said r _ hR]
    revert hk
    generalize M.field σ r n%"Intrinsics" = w
    intro hk
    cases w with
    | record s =>
      simp only [Filling.val, h.field s x hR (hn s)]
      refine (there_eq none some _).trans ?_
      cases M.field σ s x <;> rfl
    | sym s => by_unknown
    | real x => by_real (hF.hides (v := .real x) (by simpa only [Bool.not_eq_true'] using hk))
    | _ => rfl
  | sym r => by_unknown
  | real x => by_real (hF.hides (v := .real x) (by simpa only [Bool.not_eq_true'] using hk))
  | _ => rfl

/-- An intrinsic object that is found is where it was. -/
theorem intrinsic_some (h : Fills M F R) (hR : R σ τ) {x : Name} {v : Value M} (hn : ∀ r, F.hidden r x = false) (hv : Prim.intrinsic E x σ = some v) :
    Prim.intrinsic (F.env E) x τ = some (F.val v) := by
  unfold Prim.intrinsic at hv ⊢
  rw [realmOf_eq h hR]
  revert hv
  cases Prim.realmOf E σ with
  | record r =>
    simp only [notSecret, Filling.val, h.said r _ hR]
    cases M.field σ r n%"Intrinsics" with
    | record s =>
      simp only [Filling.val, h.field s x hR (hn s)]
      refine fun hv => (there_eq none some _).trans ?_
      revert hv
      cases M.field σ s x <;> intro hv <;> first | (cases hv; done) | (cases hv; rfl)
    | _ => exact nofun
  | _ => exact nofun

/-- Whether the store says what a literal is: no intrinsic object and no Symbol has the name of a secret field. -/
def Knowledge.saysLiteral (K : Knowledge M.toSorts) : Lit → Bool
  | .intrinsic x | .symbol x => K.tellsEach x
  | _ => true

/-- The value of a literal, when the store says what it is. -/
def Knowledge.literal (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (l : Lit) : Except Fault (Value M) :=
  match K.saysLiteral l with
  | true => Prim.literal E σ l
  | false => .error unknownFault

@[simp] theorem literal_nothing (E : Env M) (σ : M.Store) (l : Lit) : (Knowledge.nothing : Knowledge M.toSorts).literal E σ l = Prim.literal E σ l := by cases l <;> rfl

/-- Whether it is known that there is no such literal, when there is none. -/
def Knowledge.knowsLiteral (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) : Lit → Bool
  | .intrinsic x => K.tellsEach x && K.knowsIntrinsics E σ
  | .symbol x => K.tellsEach x
  | _ => true

/-- A literal that has a value has that one. -/
theorem literal_ok (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {l : Lit} {v : Value M} (hv : K.literal E σ l = .ok v) : Prim.literal (F.env E) τ l = .ok (F.val v) := by
  unfold Knowledge.literal at hv
  split at hv
  case h_2 => cases hv
  next hs =>
  cases l with
  | number n => cases n with
    | infinity b => cases b <;> cases hv <;> rfl
    | _ => cases hv; rfl
  | infinity b => cases b <;> cases hv <;> rfl
  | intrinsic x =>
    simp only [Prim.literal] at hv ⊢
    split at hv
    · next hi => cases hv; rw [intrinsic_some h hR (hF.tellsEach hs) hi]
    · cases hv
  | symbol x =>
    have hf : M.field τ (F.env E).agent x = F.val (M.field σ E.agent x) := h.field _ x hR (hF.tellsEach hs _)
    simp only [Prim.literal, hf] at hv ⊢
    refine (there_eq (α := Except Fault (Value M)) (.error (.unsupported x)) .ok _).trans ?_
    revert hv
    cases M.field σ E.agent x <;> intro hv <;> first | (cases hv; done) | (cases hv; rfl)
  | _ => cases hv; rfl

/-- Where it is known that there is no such literal, the store says so. -/
theorem literal_known {l : Lit} (hk : K.knowsLiteral E σ l = true) : K.literal E σ l = Prim.literal E σ l := by
  have hs : K.saysLiteral l = true := by cases l <;> first | rfl | exact (Bool.and_eq_true_iff.1 hk).1 | exact hk
  unfold Knowledge.literal; rw [hs]

theorem literal_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {l : Lit} (hk : K.knowsLiteral E σ l = true) : Prim.literal (F.env E) τ l = (Prim.literal E σ l).map F.val := by
  cases hv : Prim.literal E σ l with
  | ok v => exact literal_ok h hF hR ((literal_known hk).trans hv)
  | error e =>
    cases l with
    | number n => cases n with
      | infinity b => cases b <;> cases hv
      | _ => cases hv
    | infinity b => cases b <;> cases hv
    | intrinsic x =>
      obtain ⟨hn, hk⟩ := Bool.and_eq_true_iff.1 hk
      simp only [Prim.literal, intrinsic_eq h hF hR hk x (hF.tellsEach hn)] at hv ⊢
      cases hi : Prim.intrinsic E x σ with
      | none => rw [hi] at hv; cases hv; rfl
      | some => rw [hi] at hv; cases hv
    | symbol x =>
      have hf : M.field τ (F.env E).agent x = F.val (M.field σ E.agent x) := h.field _ x hR (hF.tellsEach hk _)
      simp only [Prim.literal, hf] at hv ⊢
      refine (there_eq (α := Except Fault (Value M)) (.error (.unsupported x)) .ok _).trans ?_
      revert hv
      cases M.field σ E.agent x <;> intro hv <;> first | (cases hv; done) | (cases hv; rfl)
    | _ => cases hv

theorem knowsIntrinsics_nothing (E : Env M) (σ : M.Store) : (Knowledge.nothing : Knowledge M.toSorts).knowsIntrinsics E σ = true := by
  unfold Knowledge.knowsIntrinsics
  split <;> (rw [isHidden_none]; rfl)

theorem knowsLiteral_nothing (E : Env M) (σ : M.Store) (l : Lit) : (Knowledge.nothing : Knowledge M.toSorts).knowsLiteral E σ l = true := by
  cases l <;> first
    | rfl
    | (show (true && _) = true; rw [Bool.true_and]; exact knowsIntrinsics_nothing E σ)

/-- Where both runs have to fail alike, a literal has a value in both or in none. -/
theorem literal_both (h : Fills M F R) (hR : R σ τ) (both : F.both = true) (l : Lit) : Prim.literal (F.env E) τ l = (Prim.literal E σ l).map F.val :=
  literal_eq h (F.both_knows both) hR (knowsLiteral_nothing E σ l)

/-- No literal is too much for an implementation. So where the other run has to fail alike, nothing is unknown. -/
theorem literal_fails (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {l : Lit} {why : Fault} (hl : K.literal E σ l = .error why) (fails : F.fails why = true) :
    Prim.literal (F.env E) τ l = .error why := by
  have hl : Prim.literal E σ l = .error why := by
    unfold Knowledge.literal at hl
    split at hl
    · exact hl
    · next no => cases hl; rw [hF.both (Filling.both_of rfl fails)] at no; cases l <;> cases no
  have is : isLimit why = false := by
    cases l with
    | number n => cases n with
      | infinity b => cases b <;> cases hl
      | _ => cases hl
    | infinity b => cases b <;> cases hl
    | intrinsic x => simp only [Prim.literal] at hl; split at hl <;> cases hl; rfl
    | symbol x => simp only [Prim.literal] at hl; split at hl <;> cases hl; rfl
    | _ => cases hl
  rw [literal_both h hR (Filling.both_of is fails), hl]; rfl

/-! ## Values that count by their value -/

/-- What is no mathematical value is none with its unknowns filled in. Of a mark, nobody says so. -/
theorem isMathematical_false {v : Value M} (hv : isMathematical v = false) : isMathematical (F.val v) = false := by
  cases v <;> first
    | (cases hv; done)
    | rfl
    | by_unknown

theorem isMathematical_eq (hF : F.Knows K) {v : Value M} (hv : K.of v = none) : isMathematical (F.val v) = isMathematical v := by
  have hk := hasKind_of hv
  by_value v hF hk

theorem asQuantity_eq (hF : F.Knows K) {v : Value M} (hv : K.of v = none) : asQuantity (F.val v) = F.val (asQuantity v) := by
  cases v with
  | num x => simp only [Filling.val, asQuantity]; cases extendedValue x <;> rfl
  | sym r => rw [show asQuantity (.sym r : Value M) = .sym r from rfl, hF.sym hv]; rfl
  | real x => rw [show asQuantity (.real x : Value M) = .real x from rfl, hF.real_none hv]; rfl
  | _ => rfl

theorem of_quantity {v : Value M} (hv : K.of v = none) : K.of (asQuantity v) = none := by
  cases v with
  | num x => simp only [asQuantity]; cases extendedValue x <;> rfl
  | sym r => exact hv
  | real x => exact hv
  | _ => rfl

theorem of_clear {v : Value M} (hv : K.clear v = true) : K.of v = none := by
  cases v <;> first
    | rfl
    | exact Option.isNone_iff_eq_none.1 hv
    | exact congrArg OfMark.shape (eq_of_beq hv)

theorem isSameByValue_eq (hF : F.Knows K) (v w : Value M) (hv : K.clear v = true) (hw : K.clear w = true) (ha : K.tellsApart v w = true) :
    isSameByValue (F.val v) (F.val w) = isSameByValue v w := by
  have hs := isSame_eq hF v w hv hw ha
  have hq := fun r (h : K.clear (.sym r : Value M) = true) => hF.sym (hF.clear_sym h)
  have hx := fun x (h : K.clear (.real x : Value M) = true) => hF.real (hF.clear_real h)
  cases v <;> cases w <;> first
    | rfl
    | exact hs
    | (rw [hq _ hv, hq _ hw] at hs ⊢; exact hs)
    | (rw [hq _ hv, hx _ hw] at hs ⊢; exact hs)
    | (rw [hx _ hv, hq _ hw] at hs ⊢; exact hs)
    | (rw [hx _ hv, hx _ hw] at hs ⊢; exact hs)
    | (rw [hq _ hv] at hs ⊢; exact hs)
    | (rw [hq _ hw] at hs ⊢; exact hs)
    | (rw [hx _ hv] at hs ⊢; exact hs)
    | (rw [hx _ hw] at hs ⊢; exact hs)

theorem sameIn_eq (hF : F.Knows K) (b : Bool) (v w : Value M) (hv : K.clear v = true) (hw : K.clear w = true) (ha : K.tellsApart v w = true) :
    sameIn b (F.val v) (F.val w) = sameIn b v w := by
  cases b
  · exact isSame_eq hF v w hv hw ha
  · exact isSameByValue_eq hF v w hv hw ha

/-- By value makes a difference only where a mathematical value is. -/
theorem isSameByValue_other {v w : Value M} (hv : isMathematical v = false) (hw : isMathematical w = false) : isSameByValue v w = isSame v w := by
  cases v <;> first
    | (cases hv; done)
    | rfl
    | (cases w <;> first
        | (cases hw; done)
        | rfl)

/-- Whether two values are the same, by value if `byValue`, when that is so whatever the unknowns are. An unknown Number can have any mathematical value. -/
def Knowledge.sameIn (K : Knowledge M.toSorts) (byValue : Bool) (v w : Value M) : Option Bool :=
  match K.clear v && K.clear w && K.tellsApart v w, byValue && (isMathematical v || isMathematical w) with
  | true, _ => some (Machine.sameIn byValue v w)
  | false, false => K.same v w
  | false, true => none

theorem Knowledge.sameIn_sound (hF : F.Knows K) {byValue : Bool} {v w : Value M} {b : Bool} (h : K.sameIn byValue v w = some b) :
    Machine.sameIn byValue (F.val v) (F.val w) = b := by
  unfold Knowledge.sameIn at h
  split at h
  · next hc => rw [Bool.and_eq_true, Bool.and_eq_true] at hc; cases h; exact sameIn_eq hF byValue v w hc.1.1 hc.1.2 hc.2
  · next hm =>
    cases byValue with
    | false => exact Knowledge.same_sound hF h
    | true =>
      obtain ⟨hv, hw⟩ := Bool.or_eq_false_iff.1 hm
      exact (isSameByValue_other (isMathematical_false hv) (isMathematical_false hw)).trans (Knowledge.same_sound hF h)
  · cases h

/-- The machine says the same of the Symbols that stand for the unknowns. -/
theorem Knowledge.sameIn_here {byValue : Bool} {v w : Value M} {b : Bool} (h : K.sameIn byValue v w = some b) : Machine.sameIn byValue v w = b := by
  unfold Knowledge.sameIn at h
  split at h
  · cases h; rfl
  · next hm =>
    cases byValue with
    | false => exact Knowledge.same_here h
    | true =>
      obtain ⟨hv, hw⟩ := Bool.or_eq_false_iff.1 hm
      exact (isSameByValue_other hv hw).trans (Knowledge.same_here h)
  · cases h

/-- Whether a value is one of some, by value if `byValue`, when that is so whatever the unknowns are. -/
def Knowledge.amongIn (K : Knowledge M.toSorts) (byValue : Bool) (v : Value M) : List (Value M) → Option Bool
  | [] => some false
  | w :: ws => match K.sameIn byValue v w with
    | some true => some true
    | some false => K.amongIn byValue v ws
    | none => none

theorem intervalLe_eq (hF : F.Knows K) {v w : Value M} (hv : K.of v = none) (hw : K.of w = none) : intervalLe (F.val v) (F.val w) = intervalLe v w := by
  cases v <;> first
    | (rw [hF.sym hv] <;> rfl)
    | (rw [hF.real_none hv] <;> rfl)
    | (cases w <;> first
        | rfl
        | (rw [hF.sym hw] <;> rfl)
        | (rw [hF.real_none hw] <;> rfl))

/-! ## Types -/

/-- "`a` and `b`", when both have an answer. -/
def both (f : Bool → Bool → Bool) : Option Bool → Option Bool → Option Bool
  | some a, some b => some (f a b)
  | _, _ => none

theorem both_some {f : Bool → Bool → Bool} {a b : Option Bool} {c : Bool} (h : both f a b = some c) : ∃ x y, a = some x ∧ b = some y ∧ c = f x y := by
  cases a <;> cases b <;> cases h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- Whether something holds of each value, when that has an answer for each up to the first of which it doesn't hold. -/
def everyOne {α : Type} (f : α → Option Bool) : List α → Option Bool
  | [] => some true
  | a :: as => match f a with
    | some true => everyOne f as
    | r => r

theorem everyOne_some {α β : Type} {f : α → Option Bool} {g : β → Bool} {to : α → β} (hf : ∀ a b, f a = some b → g (to a) = b) : ∀ {as : List α} {b : Bool},
    everyOne f as = some b → (as.map to).all g = b
  | [], _, h => by cases h; rfl
  | a :: as, b, h => by
    unfold everyOne at h
    split at h
    · next ha => simp only [List.map_cons, List.all_cons, hf _ _ ha, everyOne_some hf h, Bool.true_and]
    · next hn =>
      cases b with
      | true => exact absurd h (hn · )
      | false => simp only [List.map_cons, List.all_cons, hf _ _ h, Bool.false_and]

/-- Whether a value is between two others, the ends of an interval: by its mathematical value if `byValue` and the interval has them. -/
def isBetween (byValue : Bool) (lo v hi : Value M) : Bool :=
  match byValue && isMathematical lo with
  | true => intervalLe lo (asQuantity v) && intervalLe (asQuantity v) hi
  | false => intervalLe lo v && intervalLe v hi

theorem isBetween_eq (hF : F.Knows K) (byValue : Bool) {lo v hi : Value M} (hl : K.of lo = none) (hv : K.of v = none) (hh : K.of hi = none) :
    isBetween byValue (F.val lo) (F.val v) (F.val hi) = isBetween byValue lo v hi := by
  simp only [isBetween, isMathematical_eq hF hl, asQuantity_eq hF hv, intervalLe_eq hF hl hv, intervalLe_eq hF hv hh, intervalLe_eq hF hl (of_quantity hv),
    intervalLe_eq hF (of_quantity hv) hh]

/-- An answer, when it is known. -/
def when (known b : Bool) : Option Bool :=
  match known with
  | true => some b
  | false => none

theorem when_some {known a b : Bool} (h : when known a = some b) : known = true ∧ a = b := by cases known <;> cases h; exact ⟨rfl, rfl⟩

mutual
/-- Whether a value is of a type (`isAIn`), when that is so whatever the unknowns are. By value, whether an unknown is an integer depends on which one it is. -/
def Knowledge.isAIn (K : Knowledge M.toSorts) (byValue : Bool) (E : Env M) (σ : M.Store) : Ty → Value M → Option Bool
  | .lit l, v => match K.literal E σ l with
    | .ok w => K.sameIn byValue v w
    | .error _ => when (K.knowsLiteral E σ l) false
  | .recordWith fs ts, v => match v with
    | .record r => K.fieldsAreIn byValue E σ r fs ts
    | v => when (!K.isHidden v) false
  | .listOf t, v => match v with
    | .list r => everyOne (fun w => K.isAIn byValue E σ t w) (M.elems σ r)
    | v => when (!K.isHidden v) false
  | .nonEmptyListOf t, v => match v with
    | .list r => match M.elems σ r with
      | [] => some false
      | ws => everyOne (fun w => K.isAIn byValue E σ t w) ws
    | v => when (!K.isHidden v) false
  | .completion k t, v => match v with
    | .completion c w _ => match isCompletionKind c k with
      | true => K.isAIn byValue E σ t w
      | false => some false
    | v => when (!K.isHidden v) false
  | .either ts, v => K.isAnyOfIn byValue E σ ts v
  | .butNot t u, v => both (fun a b => a && !b) (K.isAIn byValue E σ t v) (K.isAIn byValue E σ u v)
  | .interval t lo hi, v => match K.of v, K.literal E σ lo, K.literal E σ hi with
    | none, .ok a, .ok b => match (K.of a).isNone && (K.of b).isNone with
      | true => both (· && ·) (K.isAIn byValue E σ t v) (some (isBetween byValue a v b))
      | false => none
    | none, _, _ => both (· && ·) (K.isAIn byValue E σ t v) (when (K.knowsLiteral E σ lo && K.knowsLiteral E σ hi) false)
    | some _, _, _ => none
  | .any, _ => some true
  | .undefined, v => K.byShape .undefined v (Machine.isA E σ .undefined v)
  | .null, v => K.byShape .null v (Machine.isA E σ .null v)
  | .boolean, v => K.byShape .boolean v (Machine.isA E σ .boolean v)
  | .string, v => K.byShape .string v (Machine.isA E σ .string v)
  | .symbol, v => K.byShape .symbol v (Machine.isA E σ .symbol v)
  | .number, v => K.byShape .number v (Machine.isA E σ .number v)
  | .bigint, v => K.byShape .bigint v (Machine.isA E σ .bigint v)
  | .object, v => K.byShape .object v (Machine.isA E σ .object v)
  | .kind k, v => match byValue && isOfQuantity k, K.of v with
    | false, some s => s.isKind k
    | false, none => when (K.knowsFor E σ k v) (isKind E σ v k)
    | true, none => some (isKind E σ v k || isKind E σ (asQuantity v) k)
    | true, some _ => none
  | .record s, v => K.byShape (.record s) v (isRecordOf E σ s v)
  | .node nt, v => K.byShape (.node nt) v (Machine.isA E σ (.node nt) v)
  | .errorObject t, v => K.byShape (.errorObject t) v (hasSlot σ n%"ErrorData" v)
  | .withSlot f, v => match K.tellsAt f v with
    | true => K.byShape (.withSlot f) v (hasSlot σ f v)
    | false => none
/-- The same for one of some types. -/
def Knowledge.isAnyOfIn (K : Knowledge M.toSorts) (byValue : Bool) (E : Env M) (σ : M.Store) : List Ty → Value M → Option Bool
  | [], _ => some false
  | t :: ts, v => match K.isAIn byValue E σ t v with
    | some false => K.isAnyOfIn byValue E σ ts v
    | r => r
/-- The same for the fields of a Record. -/
def Knowledge.fieldsAreIn (K : Knowledge M.toSorts) (byValue : Bool) (E : Env M) (σ : M.Store) (r : Ref) : List Name → List Ty → Option Bool
  | f :: fs, t :: ts => match K.tellsOf r f, (M.field σ r f).isAbsent, K.isAIn byValue E σ t (M.field σ r f) with
    | false, _, _ => none
    | true, true, _ => some false
    | true, false, some true => K.fieldsAreIn byValue E σ r fs ts
    | true, false, r => r
  | [], [] => some true
  | _, _ => some false
/-- What the shape of an unknown says of a type, and of another value what is so. -/
def Knowledge.byShape (K : Knowledge M.toSorts) (t : Ty) (v : Value M) (known : Bool) : Option Bool :=
  match K.of v with
  | some s => s.isA t
  | none => some known
end

/-- The same where a Number is no mathematical value (`Machine.isA`). -/
abbrev Knowledge.isA (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (t : Ty) (v : Value M) : Option Bool := K.isAIn false E σ t v

/-- A type that doesn't ask for a quantity. -/
theorem byShape_sound (hF : F.Knows K) {byValue : Bool} {t : Ty} {v : Value M} {known b : Bool} (h : K.byShape t v known = some b)
    (ht : ∀ v, isAIn byValue (F.env E) τ t v = isAIn false (F.env E) τ t v) (hk : K.of v = none → isAIn false (F.env E) τ t (F.val v) = known) :
    isAIn byValue (F.env E) τ t (F.val v) = b := by
  rw [ht]
  unfold Knowledge.byShape at h
  split at h
  · next s hs => exact Shape.isA_sound (hF.val_has hs) _ _ h
  · next hn => cases h; exact hk hn

/-- What kind of quantity something is depends on nothing in the store. -/
theorem knowsFor_quantity {k : Kind} (hq : isOfQuantity k = true) (v : Value M) : K.knowsFor E σ k v = true := by
  cases v <;> first
    | rfl
    | (cases k <;> first | rfl | cases hq)

/-- A type of the language, of a value that is no unknown. -/
theorem of_language (hF : F.Knows K) {v : Value M} (hv : K.of v = none) (t : Ty) (ht : ∀ r, isAIn false (F.env E) τ t (.sym (F.addr r)) = isAIn false E σ t (.sym r))
    (real : ∀ x, isAIn false (F.env E) τ t (.real x) = isAIn false E σ t (.real x))
    (other : (∀ r, v ≠ .sym r) → (∀ x, v ≠ .real x) → isAIn false (F.env E) τ t (F.val v) = isAIn false E σ t v) : isAIn false (F.env E) τ t (F.val v) = isAIn false E σ t v := by
  by_cases hs : ∃ r, v = .sym r
  · obtain ⟨r, rfl⟩ := hs; rw [hF.sym hv]; exact ht r
  · by_cases hx : ∃ x, v = .real x
    · obtain ⟨x, rfl⟩ := hx; rw [hF.real_none hv]; exact real x
    · exact other (fun r e => hs ⟨r, e⟩) fun x e => hx ⟨x, e⟩

mutual
/-- spec 025 FR2: what `Knowledge.isAIn` says is so, whatever the unknowns are and wherever the cells are. -/
theorem Knowledge.isAIn_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {byValue : Bool} : ∀ {t : Ty} {v : Value M} {b : Bool},
    K.isAIn byValue E σ t v = some b → Machine.isAIn byValue (F.env E) τ t (F.val v) = b
  | .any, _, _, hb => by simp only [Knowledge.isAIn] at hb; cases hb; rfl
  | .undefined, v, _, hb | .null, v, _, hb | .boolean, v, _, hb | .string, v, _, hb | .symbol, v, _, hb | .number, v, _, hb | .bigint, v, _, hb
  | .object, v, _, hb | .node _, v, _, hb => by
    simp only [Knowledge.isAIn] at hb
    exact byShape_sound hF hb (fun _ => rfl) fun hv => of_language hF hv _ (fun _ => rfl) (fun _ => rfl) fun hs hx => by
      cases v <;> first | rfl | exact absurd rfl (hs _) | exact absurd rfl (hx _)
  | .kind k, v, b, hb => by
    simp only [Knowledge.isAIn] at hb
    split at hb
    · next s hq hs => simp only [Machine.isAIn, hq]; exact Shape.isKind_sound (hF.val_has hs) _ _ hb
    · next hq hv =>
      obtain ⟨hk, rfl⟩ := when_some hb
      simp only [Machine.isAIn, hq]; exact isKind_eq h hF hR hv hk
    · next hq hv =>
      cases hb
      have hq' := (Bool.and_eq_true_iff.1 hq).2
      simp only [Machine.isAIn, hq, asQuantity_eq hF hv, isKind_eq h hF hR hv (knowsFor_quantity hq' v), isKind_eq h hF hR (of_quantity hv) (knowsFor_quantity hq' _)]
    · cases hb
  | .record s, v, _, hb => by
    simp only [Knowledge.isAIn] at hb
    exact byShape_sound hF hb (fun _ => rfl) fun hv => isRecordOf_eq h hF hR s (hasKind_of hv)
  | .errorObject _, v, _, hb => by
    simp only [Knowledge.isAIn] at hb
    exact byShape_sound hF hb (fun _ => rfl) fun hv => hasSlot_eq h hF hR _ (hasKind_of hv) fun r _ => F.hidden_plain rfl r
  | .withSlot _, v, _, hb => by
    simp only [Knowledge.isAIn] at hb
    split at hb
    case h_2 => cases hb
    next hs => exact byShape_sound hF hb (fun _ => rfl) fun hv => hasSlot_eq h hF hR _ (hasKind_of hv) fun r e => hF.tellsAt hs (.inr (.inl e))
  | .lit l, v, b, hb => by
    simp only [Knowledge.isAIn] at hb
    simp only [Machine.isAIn]
    split at hb
    · next w hw => rw [literal_ok h hF hR hw]; exact Knowledge.sameIn_sound hF hb
    · next hw => obtain ⟨hk, rfl⟩ := when_some hb; rw [literal_known hk] at hw; rw [literal_eq h hF hR hk, hw]; rfl
  | .recordWith fs ts, v, b, hb => by
    simp only [Knowledge.isAIn] at hb
    split at hb
    · next r => exact Knowledge.fieldsAreIn_sound h hF hR r hb
    · next hv =>
      obtain ⟨hk, rfl⟩ := when_some hb
      have hk := hF.hides (Bool.not_eq_true' _ |>.mp hk)
      cases v <;> first
        | exact absurd rfl (hv _)
        | rfl
        | by_unknown
        | by_real hk
  | .listOf t, v, b, hb => by
    simp only [Knowledge.isAIn] at hb
    split at hb
    · next r =>
      simp only [Filling.val, Machine.isAIn, h.elems r hR]
      exact everyOne_some (g := fun w => Machine.isAIn byValue (F.env E) τ t w) (fun w b hw => Knowledge.isAIn_sound h hF hR hw) hb
    · next hv =>
      obtain ⟨hk, rfl⟩ := when_some hb
      have hk := hF.hides (Bool.not_eq_true' _ |>.mp hk)
      cases v <;> first
        | exact absurd rfl (hv _)
        | rfl
        | by_unknown
        | by_real hk
  | .nonEmptyListOf t, v, b, hb => by
    simp only [Knowledge.isAIn] at hb
    split at hb
    · next r =>
      simp only [Filling.val, Machine.isAIn, h.elems r hR]
      split at hb
      · next he => cases hb; rw [he]; rfl
      · next ws he =>
        have := everyOne_some (g := fun w => Machine.isAIn byValue (F.env E) τ t w) (to := F.val) (fun w b hw => Knowledge.isAIn_sound h hF hR hw) hb
        revert this he
        cases M.elems σ r with
        | nil => intro he; exact absurd rfl he
        | cons w ws => intro _ this; exact this
    · next hv =>
      obtain ⟨hk, rfl⟩ := when_some hb
      have hk := hF.hides (Bool.not_eq_true' _ |>.mp hk)
      cases v <;> first
        | exact absurd rfl (hv _)
        | rfl
        | by_unknown
        | by_real hk
  | .completion k t, v, b, hb => by
    simp only [Knowledge.isAIn] at hb
    split at hb
    · next c w x =>
      simp only [Filling.val, Machine.isAIn]
      split at hb
      · next hc => rw [hc, Bool.true_and]; exact Knowledge.isAIn_sound h hF hR hb
      · next hc => cases hb; rw [hc, Bool.false_and]
    · next hv =>
      obtain ⟨hk, rfl⟩ := when_some hb
      have hk := hF.hides (Bool.not_eq_true' _ |>.mp hk)
      cases v <;> first
        | exact absurd rfl (hv _ _ _)
        | rfl
        | by_unknown
        | by_real hk
  | .either ts, v, b, hb => by simp only [Knowledge.isAIn] at hb; simp only [Machine.isAIn]; exact Knowledge.isAnyOfIn_sound h hF hR hb
  | .butNot t u, v, b, hb => by
    simp only [Knowledge.isAIn] at hb
    obtain ⟨x, y, hx, hy, rfl⟩ := both_some hb
    simp only [Machine.isAIn, Knowledge.isAIn_sound h hF hR hx, Knowledge.isAIn_sound h hF hR hy]
  | .interval t lo hi, v, b, hb => by
    simp only [Knowledge.isAIn] at hb
    simp only [Machine.isAIn]
    split at hb
    · next a c hv ha hc =>
      rw [literal_ok h hF hR ha, literal_ok h hF hR hc]
      split at hb
      · next hn =>
        rw [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none] at hn
        obtain ⟨x, y, hx, hy, rfl⟩ := both_some hb
        cases hy
        rw [Knowledge.isAIn_sound h hF hR hx, ← isBetween_eq hF byValue hn.1 hv hn.2]
        rfl
      · cases hb
    · next hn _ hne =>
      obtain ⟨x, y, hx, hy, rfl⟩ := both_some hb
      obtain ⟨hk, rfl⟩ := when_some hy
      obtain ⟨hk₁, hk₂⟩ := Bool.and_eq_true_iff.1 hk
      rw [Knowledge.isAIn_sound h hF hR hx, literal_eq h hF hR hk₁, literal_eq h hF hR hk₂]
      refine congrArg (x && ·) ?_
      cases ha : Prim.literal E σ lo with
      | error => rfl
      | ok a => cases hc : Prim.literal E σ hi with
        | error => rfl
        | ok c => exact absurd ((literal_known hk₂).trans hc) (hne a c ((literal_known hk₁).trans ha))
    · cases hb
theorem Knowledge.isAnyOfIn_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {byValue : Bool} : ∀ {ts : List Ty} {v : Value M} {b : Bool},
    K.isAnyOfIn byValue E σ ts v = some b → Machine.isAnyOfIn byValue (F.env E) τ ts (F.val v) = b
  | [], _, _, hb => by simp only [Knowledge.isAnyOfIn] at hb; cases hb; rfl
  | t :: ts, v, b, hb => by
    simp only [Knowledge.isAnyOfIn] at hb
    simp only [Machine.isAnyOfIn]
    split at hb
    · next ht => rw [Knowledge.isAIn_sound h hF hR ht]; exact Knowledge.isAnyOfIn_sound h hF hR hb
    · next hn =>
      cases b with
      | true => rw [Knowledge.isAIn_sound h hF hR hb]
      | false => exact absurd hb hn
theorem Knowledge.fieldsAreIn_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {byValue : Bool} (r : Ref) : ∀ {fs : List Name} {ts : List Ty} {b : Bool},
    K.fieldsAreIn byValue E σ r fs ts = some b → Machine.fieldsAreIn byValue (F.env E) τ (F.addr r) fs ts = b
  | [], [], _, hb => by simp only [Knowledge.fieldsAreIn] at hb; cases hb; rfl
  | [], _ :: _, _, hb => by simp only [Knowledge.fieldsAreIn] at hb; cases hb; rfl
  | _ :: _, [], _, hb => by simp only [Knowledge.fieldsAreIn] at hb; cases hb; rfl
  | f :: fs, t :: ts, b, hb => by
    have cons (E : Env M) (σ : M.Store) (r : Ref) : Machine.fieldsAreIn byValue E σ r (f :: fs) (t :: ts) =
        (!(M.field σ r f).isAbsent && (Machine.isAIn byValue E σ t (M.field σ r f) && Machine.fieldsAreIn byValue E σ r fs ts)) := by
      rw [Machine.fieldsAreIn]
      generalize M.field σ r f = v
      cases v <;> first
        | rfl
        | (simp only [Val.isAbsent, Bool.not_false, Bool.true_and]
           split <;> simp only [*, Bool.true_and, Bool.false_and])
    simp only [Knowledge.fieldsAreIn] at hb
    split at hb
    · cases hb
    · next hf ha => cases hb; rw [cons, h.field r f hR (hF.tellsOf hf), F.isAbsent_val, ha]; rfl
    · next hf ha ht => rw [cons, h.field r f hR (hF.tellsOf hf), F.isAbsent_val, ha, Knowledge.isAIn_sound h hF hR ht, Knowledge.fieldsAreIn_sound h hF hR r hb]; rfl
    · next hf ha hn =>
      rw [cons, h.field r f hR (hF.tellsOf hf), F.isAbsent_val]
      cases b with
      | true => exact absurd hb hn
      | false => rw [ha, Knowledge.isAIn_sound h hF hR hb]; rfl
end

/-- spec 025 FR2: the same where a Number is no mathematical value. -/
theorem Knowledge.isA_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {t : Ty} {v : Value M} {b : Bool} (hb : K.isA E σ t v = some b) :
    Machine.isA (F.env E) τ t (F.val v) = b := Knowledge.isAIn_sound h hF hR hb

/-! ## Where nothing is unknown, each question has its answer -/

theorem sameIn_nothing (byValue : Bool) (v w : Value M) : (Knowledge.nothing : Knowledge M.toSorts).sameIn byValue v w = some (sameIn byValue v w) := by
  simp only [Knowledge.sameIn, clear_none, tellsApart_nothing, Bool.and_self]

theorem amongIn_nothing (byValue : Bool) (v : Value M) : ∀ ws : List (Value M), ((Knowledge.nothing : Knowledge M.toSorts).amongIn byValue v ws).isSome = true
  | [] => rfl
  | w :: ws => by
    simp only [Knowledge.amongIn, sameIn_nothing]
    cases sameIn byValue v w with
    | true => rfl
    | false => exact amongIn_nothing byValue v ws

theorem knowsMethods_nothing (r : Ref) : (Knowledge.nothing : Knowledge M.toSorts).knowsMethods E σ r = true :=
  Bool.and_eq_true_iff.2 ⟨rfl, List.all_eq_true.2 fun p _ => by rw [isHidden_none]; rfl⟩

theorem knowsFor_nothing (k : Kind) (v : Value M) : (Knowledge.nothing : Knowledge M.toSorts).knowsFor E σ k v = true := by
  unfold Knowledge.knowsFor
  split
  · split <;> first | rfl | simp only [knowsMethods_nothing, hasKind_none, Bool.and_self]
  · rfl

theorem everyOne_isSome {f : Value M → Option Bool} (hf : ∀ v, (f v).isSome = true) : ∀ vs : List (Value M), (everyOne f vs).isSome = true
  | [] => rfl
  | v :: vs => by
    unfold everyOne
    have := hf v
    cases hv : f v with
    | none => rw [hv] at this; cases this
    | some b => cases b with
      | true => exact everyOne_isSome hf vs
      | false => rfl

theorem both_isSome {f : Bool → Bool → Bool} {x y : Option Bool} (hx : x.isSome = true) (hy : y.isSome = true) : (both f x y).isSome = true := by
  cases x <;> cases y <;> first | rfl | (cases hx; done) | (cases hy; done)

theorem byShape_nothing (t : Ty) (v : Value M) (known : Bool) : (Knowledge.nothing : Knowledge M.toSorts).byShape t v known = some known := by
  unfold Knowledge.byShape; rw [of_nothing]

mutual
theorem isAIn_nothing (byValue : Bool) : ∀ (t : Ty) (v : Value M), ((Knowledge.nothing : Knowledge M.toSorts).isAIn byValue E σ t v).isSome = true
  | .any, _ => by simp only [Knowledge.isAIn]; rfl
  | .undefined, _ | .null, _ | .boolean, _ | .string, _ | .symbol, _ | .number, _ | .bigint, _ | .object, _ | .node _, _ | .record _, _ | .errorObject _, _
  | .withSlot _, _ => by simp only [Knowledge.isAIn, Knowledge.tellsAt_nothing, byShape_nothing]; rfl
  | .kind k, v => by
    simp only [Knowledge.isAIn, of_nothing, knowsFor_nothing]
    cases byValue && isOfQuantity k <;> rfl
  | .lit l, v => by
    simp only [Knowledge.isAIn]
    split
    · rw [sameIn_nothing]; rfl
    · rw [knowsLiteral_nothing]; rfl
  | .recordWith fs ts, v => by
    simp only [Knowledge.isAIn]
    split
    · exact fieldsAreIn_nothing byValue _ fs ts
    · rw [isHidden_none]; rfl
  | .listOf t, v => by
    simp only [Knowledge.isAIn]
    split
    · exact everyOne_isSome (fun w => isAIn_nothing byValue t w) _
    · rw [isHidden_none]; rfl
  | .nonEmptyListOf t, v => by
    simp only [Knowledge.isAIn]
    split
    · split
      · rfl
      · exact everyOne_isSome (fun w => isAIn_nothing byValue t w) _
    · rw [isHidden_none]; rfl
  | .completion k t, v => by
    simp only [Knowledge.isAIn]
    split
    · split
      · exact isAIn_nothing byValue t _
      · rfl
    · rw [isHidden_none]; rfl
  | .either ts, v => by simp only [Knowledge.isAIn]; exact isAnyOfIn_nothing byValue ts v
  | .butNot t u, v => by simp only [Knowledge.isAIn]; exact both_isSome (isAIn_nothing byValue t v) (isAIn_nothing byValue u v)
  | .interval t lo hi, v => by
    simp only [Knowledge.isAIn, of_nothing]
    split
    · exact both_isSome (isAIn_nothing byValue t v) rfl
    · rw [knowsLiteral_nothing, knowsLiteral_nothing]; exact both_isSome (isAIn_nothing byValue t v) rfl
    · next h => cases h
theorem isAnyOfIn_nothing (byValue : Bool) : ∀ (ts : List Ty) (v : Value M), ((Knowledge.nothing : Knowledge M.toSorts).isAnyOfIn byValue E σ ts v).isSome = true
  | [], _ => by simp only [Knowledge.isAnyOfIn]; rfl
  | t :: ts, v => by
    simp only [Knowledge.isAnyOfIn]
    split
    · exact isAnyOfIn_nothing byValue ts v
    · exact isAIn_nothing byValue t v
theorem fieldsAreIn_nothing (byValue : Bool) (r : Ref) : ∀ (fs : List Name) (ts : List Ty), ((Knowledge.nothing : Knowledge M.toSorts).fieldsAreIn byValue E σ r fs ts).isSome = true
  | [], [] => by simp only [Knowledge.fieldsAreIn]; rfl
  | [], _ :: _ => by simp only [Knowledge.fieldsAreIn]; rfl
  | _ :: _, [] => by simp only [Knowledge.fieldsAreIn]; rfl
  | f :: fs, t :: ts => by
    simp only [Knowledge.fieldsAreIn]
    split
    · next no => cases no
    · rfl
    · exact fieldsAreIn_nothing byValue r fs ts
    · exact isAIn_nothing byValue t _
end

end Facts
