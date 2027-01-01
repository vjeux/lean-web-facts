import Facts.Collecting
import Facts.Events
import Facts.Frames
import Facts.Realms

/-!
# Actions

The step primitives that change the store (spec 020 FR2). `Knowledge.act` does one where some values are not known. It does what the machine does when no unknown is in what the action
looks at, which is the key of a property, the elements of a List in which a value is looked for, or a number that the machine itself keeps, and when it is known of each attribute in a
Property Descriptor what kind of value it is. Otherwise it refuses (spec 025 FR2).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- Whether it is known what kind of values the attributes are that a Property Descriptor has. -/
def Knowledge.knowsAttributes (K : Knowledge M.toSorts) (σ : M.Store) : Value M → Bool
  | .record d => [n%"Writable", n%"Enumerable", n%"Configurable"].all fun f => K.hasKind (M.field σ d f)
  | _ => true

/-- Whether what an action looks at is known: the key of a property, its attributes, whether there is such a property or binding, and each element of a List in which it looks for a value, up to the one that is the same; how many
execution contexts there are; and where an event of the memory has its place, and which bytes it touches. -/
def Knowledge.clearFor (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (cx : List Ref) : Action → List (Value M) → Bool
  | .createDataProperty, k :: more | .createAccessorProperty, k :: more | .replaceWithData, k :: more => K.clear k && more.all (K.knowsAttributes σ)
  | .setAttributes, [k, .obj o, .record d] => K.clear k && K.saysKey o k && K.knowsAttributes σ (.record d)
  | .setFieldNamed, [.obj r, n, _] | .setFieldNamed, [.record r, n, _] => match Prim.fieldName n with
    | some f => K.tellsOf r f
    | none => true
  | .setComponent, [.record r, .enum f, _] | .removeField, [.record r, .enum f] => K.tellsOf r f
  | .setBoundValue, .record env :: .str n :: _ | .recordInitialized, .record env :: .str n :: _ => K.saysOf env n
  | .replaceWithAccessor, k :: _ | .removeOwnProperty, k :: _ => K.clear k
  | .remove, v :: .list r :: more | .replace, v :: .list r :: _ :: more => (K.amongIn (!more.isEmpty) v (M.elems σ r)).isSome
  | .pushContext, _ | .restoreContext, _ | .removeContext, _ | .discardResources, _ => K.clearDepth σ cx
  | .addEvent, [.record e, .list events] => match M.field σ E.agent n%"EventsRecord" with
    | .record record => K.clearAdd σ record events e
    | _ => true
  | .addSynchronization, .list pair :: _ => match M.field σ E.agent n%"EventsRecord", M.elem σ pair 0 with
    | .record record, some (.record s) => K.clear (M.field σ record n%"Seen") && K.clearEvent σ s
    | _, _ => true
  | _, _ => true

/-- Whether the context on top of the stack may change, and the one below it is alone at its address: no step looks at another one. -/
def Knowledge.topAlone (K : Knowledge M.toSorts) : List Ref → Bool
  | c :: d :: _ => !K.fixes c && !K.shares d
  | [c] => !K.fixes c
  | [] => true

theorem topAlone_nothing (cx : List Ref) : (Knowledge.nothing : Knowledge M.toSorts).topAlone cx = true := by unfold Knowledge.topAlone; split <;> rfl

theorem topAlone_head (hF : F.Knows K) {c : Ref} {cx : List Ref} (h : K.topAlone (c :: cx) = true) : F.fixed c = false := by
  cases cx with
  | nil => exact hF.may h
  | cons d cx => exact hF.may (Bool.and_eq_true_iff.1 h).1

/-- Whether the cell that an action changes may change (`Filling.fixed`), and alone at its address is a Symbol that gets to be the key of a property. -/
def Knowledge.mayChange (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (cx : List Ref) : Action → List (Value M) → Bool
  | .append, _ :: .list r :: _ | .appendAll, _ :: .list r :: _ | .prepend, _ :: .list r :: _ | .insertAt, _ :: .list r :: _ | .remove, _ :: .list r :: _ | .replace, _ :: .list r :: _
  | .removeFirst, .list r :: _ | .removeLast, .list r :: _ | .sortByKey, .list r :: _ | .setMethodsOf, .obj r :: _ | .setInternalMethod, .obj r :: _ | .setFieldNamed, .obj r :: _
  | .setFieldNamed, .record r :: _ | .removeField, .record r :: _ | .createMutable, .record r :: _ | .createImmutable, .record r :: _ | .setBoundValue, .record r :: _
  | .removeBinding, .record r :: _ | .createIndirect, .record r :: _ | .pushContext, .record r :: _ | .setComponent, .record r :: _ | .setResumption, .record r :: _
  | .replaceEvaluation, .node r _ :: _ | .zeroBytes, .record r :: _ | .storeBytes, _ :: .record r :: _ | .removeOwnProperty, _ :: .obj r :: _ => !K.fixes r
  | .createDataProperty, k :: .obj r :: _ | .createAccessorProperty, k :: .obj r :: _ | .replaceWithAccessor, k :: .obj r :: _ | .replaceWithData, k :: .obj r :: _
  | .setAttributes, k :: .obj r :: _ => !K.fixes r && K.alone k
  | .restoreContext, _ | .removeContext, _ | .discardResources, _ => K.topAlone cx
  | .addSynchronization, _ :: .list r :: _ => !K.fixes r && match M.field σ E.agent n%"EventsRecord" with
    | .record record => !K.fixes record
    | _ => true
  | _, _ => true

theorem mayChange_nothing (E : Env M) (σ : M.Store) (cx : List Ref) (a : Action) (vs : List (Value M)) : (Knowledge.nothing : Knowledge M.toSorts).mayChange E σ cx a vs = true := by
  unfold Knowledge.mayChange
  split <;> first
    | rfl
    | (rw [alone_nothing]; rfl)
    | exact topAlone_nothing cx
    | (split <;> rfl)

/-- A property key that is alone. -/
theorem Filling.Knows.mayKey (hF : F.Knows K) {v : Value M} (h : K.alone v = true) {k : Key M.toSorts} (hk : v.key? = some k) : F.sharesKey k = false := by
  cases v <;> cases hk <;> first | rfl | exact hF.alone (by simpa only [Knowledge.alone, Bool.not_eq_true'] using h)

/-- An action does with the unknowns filled in what it did, when what it compares is known, and what it changes is alone. -/
def ActsAlike (a : Action) : Prop :=
  ∀ {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} (_ : Fills M F R) (_ : F.Knows K) {E : Env M} {σ τ : M.Store} (_ : R σ τ)
    (vs : List (Value M)) (cx : List Ref), K.clearFor E σ cx a vs = true → K.mayChange E σ cx a vs = true → AlikeA F R (Act.run a E vs σ cx) (Act.run a (F.env E) (vs.map F.val) τ (cx.map F.addr))

/-- Where nothing is unknown, all of it is known. -/
theorem clearFor_nothing (E : Env M) (σ : M.Store) (cx : List Ref) (a : Action) (vs : List (Value M)) : (Knowledge.nothing : Knowledge M.toSorts).clearFor E σ cx a vs = true := by
  have attributes (v : Value M) : (Knowledge.nothing : Knowledge M.toSorts).knowsAttributes σ v = true := by
    unfold Knowledge.knowsAttributes
    split
    · exact List.all_eq_true.2 fun _ _ => hasKind_none _
    · rfl
  have depth : (Knowledge.nothing : Knowledge M.toSorts).clearDepth σ cx = true := by
    unfold Knowledge.clearDepth
    split <;> first | exact clear_none _ | rfl
  unfold Knowledge.clearFor
  split <;> first
    | rfl
    | exact clear_none _
    | exact depth
    | exact amongIn_nothing _ _ _
    | (rw [clear_none, List.all_eq_true.2 fun v _ => attributes v]; rfl)
    | (rw [clear_none, saysKey_nothing, attributes]; rfl)
    | (split <;> first | rfl | exact clearAdd_nothing _ _ _ _ | (rw [clear_none, clearEvent_nothing]; rfl))

/-! ## Property Descriptors -/

/-- What kind of value each attribute is, when that is known. -/
theorem knowsAttributes_field {d : Ref} (hk : K.knowsAttributes σ (.record d) = true) :
    K.hasKind (M.field σ d n%"Writable") = true ∧ K.hasKind (M.field σ d n%"Enumerable") = true ∧ K.hasKind (M.field σ d n%"Configurable") = true := by
  simpa only [Knowledge.knowsAttributes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] using hk

theorem flag_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {d : Ref} {f : Name} (hk : K.hasKind (M.field σ d f) = true) (hn : isSecret f = false := by rfl) :
    Act.flag τ (F.addr d) f = Act.flag σ d f := by
  unfold Act.flag
  rw [h.plain d f hR hn]
  revert hk
  generalize M.field σ d f = v
  intro hk
  by_value v hF hk

/-- A value of the language that is found in a field, or the one in its place. -/
theorem fieldOr_some (h : Fills M F R) (hR : R σ τ) {d : Ref} {f : Name} {w x : LanguageValue M.toSorts} (hx : Act.fieldOr σ d f w = some x) (hn : isSecret f = false := by rfl) :
    Act.fieldOr τ (F.addr d) f (F.lang w) = some (F.lang x) := by
  unfold Act.fieldOr at hx ⊢
  rw [h.plain d f hR hn]
  revert hx
  cases M.field σ d f with
  | absent => intro hx; cases hx; rfl
  | sym r =>
    intro hx
    have hl := F.language? (v := .sym r) hx
    obtain ⟨⟨u, hu⟩, e⟩ := F.val_sym_lang r
    rw [e] at hl ⊢
    cases u <;> first
      | (cases hu; done)
      | exact hl
  | _ => intro hx; first | (cases hx; done) | exact F.language? hx

/-- Where both runs have to fail alike, a field holds something of the language in both or in none. -/
theorem fieldOr_both (h : Fills M F R) (hR : R σ τ) (both : F.both = true) (d : Ref) (f : Name) (w : LanguageValue M.toSorts) :
    Act.fieldOr τ (F.addr d) f (F.lang w) = (Act.fieldOr σ d f w).map F.lang := by
  unfold Act.fieldOr
  rw [h.field_both both d f hR]
  have said := F.language?_both both (M.field σ d f)
  revert said
  cases M.field σ d f with
  | absent => exact fun _ => rfl
  | sym r => rw [F.both_sym both]; exact id
  | real x => rw [F.both_real both]; exact id
  | _ => exact id

theorem fieldOr_undefined (h : Fills M F R) (hR : R σ τ) {d : Ref} {f : Name} {x : LanguageValue M.toSorts} (hx : Act.fieldOr σ d f .undefined = some x) (hn : isSecret f = false := by rfl) :
    Act.fieldOr τ (F.addr d) f .undefined = some (F.lang x) := fieldOr_some h hR (w := .undefined) hx hn

/-- What an attribute says when it is a Boolean, and otherwise what it was. -/
def orBool (v : Value M) (b : Bool) : Bool :=
  match v with
  | .bool b => b
  | _ => b

theorem orBool_eq (hF : F.Knows K) {v : Value M} (hk : K.hasKind v = true) (b : Bool) : orBool (F.val v) b = orBool v b := by by_value v hF hk

theorem written_data (σ : M.Store) (d : Ref) (v : LanguageValue M.toSorts) (w e c : Bool) : Act.written σ d (.data v w e c) =
    match (M.field σ d n%"Get").isAbsent && (M.field σ d n%"Set").isAbsent, Act.fieldOr σ d n%"Value" v with
    | true, some v => some (.data v (orBool (M.field σ d n%"Writable") w) (orBool (M.field σ d n%"Enumerable") e) (orBool (M.field σ d n%"Configurable") c))
    | _, _ => none := by
  simp only [Act.written]
  generalize M.field σ d n%"Get" = g, M.field σ d n%"Set" = s, Act.fieldOr σ d n%"Value" v = x
  cases g <;> try rfl
  cases s <;> try rfl
  cases x with
  | none => rfl
  | some x =>
    simp only [Val.isAbsent, Bool.and_self, Option.some.injEq, Property.data.injEq, true_and]
    exact ⟨by cases M.field σ d n%"Writable" <;> rfl, by cases M.field σ d n%"Enumerable" <;> rfl, by cases M.field σ d n%"Configurable" <;> rfl⟩

theorem written_accessor (σ : M.Store) (d : Ref) (g s : LanguageValue M.toSorts) (e c : Bool) : Act.written σ d (.accessor g s e c) =
    match (M.field σ d n%"Value").isAbsent && (M.field σ d n%"Writable").isAbsent, Act.fieldOr σ d n%"Get" g, Act.fieldOr σ d n%"Set" s with
    | true, some g, some s => some (.accessor g s (orBool (M.field σ d n%"Enumerable") e) (orBool (M.field σ d n%"Configurable") c))
    | _, _, _ => none := by
  simp only [Act.written]
  generalize M.field σ d n%"Value" = v, M.field σ d n%"Writable" = w, Act.fieldOr σ d n%"Get" g = x, Act.fieldOr σ d n%"Set" s = y
  cases v <;> try rfl
  cases w <;> try rfl
  cases x with
  | none => cases y <;> rfl
  | some x => cases y with
    | none => rfl
    | some y =>
      simp only [Val.isAbsent, Bool.and_self, Option.some.injEq, Property.accessor.injEq, true_and]
      exact ⟨by cases M.field σ d n%"Enumerable" <;> rfl, by cases M.field σ d n%"Configurable" <;> rfl⟩

theorem written_some (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {d : Ref} (hk : K.knowsAttributes σ (.record d) = true) {p q : Property M.toSorts}
    (hq : Act.written σ d p = some q) : Act.written τ (F.addr d) (F.property p) = some (F.property q) := by
  obtain ⟨hw, he, hc⟩ := knowsAttributes_field hk
  cases p with
  | data v w e c =>
    simp only [notSecret, Filling.property, written_data, h.said d _ hR, orBool_eq hF hw, orBool_eq hF he, orBool_eq hF hc, F.isAbsent_val] at hq ⊢
    split at hq
    · next ha hv => cases hq; rw [ha, fieldOr_some h hR hv]
    · cases hq
  | accessor g s e c =>
    simp only [notSecret, Filling.property, written_accessor, h.said d _ hR, orBool_eq hF he, orBool_eq hF hc, F.isAbsent_val] at hq ⊢
    split at hq
    · next ha hg hs => cases hq; rw [ha, fieldOr_some h hR hg, fieldOr_some h hR hs]
    · cases hq

theorem written_both (h : Fills M F R) (hR : R σ τ) (both : F.both = true) (d : Ref) (p : Property M.toSorts) :
    Act.written τ (F.addr d) (F.property p) = (Act.written σ d p).map F.property := by
  cases hq : Act.written σ d p with
  | some q => exact written_some h (F.both_knows both) hR (List.all_eq_true.2 fun _ _ => hasKind_none _) hq
  | none =>
    cases p with
    | data v w e c =>
      simp only [notSecret, Filling.property, written_data, h.said d _ hR, F.isAbsent_val, fieldOr_both h hR both] at hq ⊢
      generalize ((M.field σ d n%"Get").isAbsent && (M.field σ d n%"Set").isAbsent) = a, Act.fieldOr σ d n%"Value" v = x at hq ⊢
      cases a <;> cases x <;> first | rfl | (cases hq; done)
    | accessor g s e c =>
      simp only [notSecret, Filling.property, written_accessor, h.said d _ hR, F.isAbsent_val, fieldOr_both h hR both] at hq ⊢
      generalize ((M.field σ d n%"Value").isAbsent && (M.field σ d n%"Writable").isAbsent) = a, Act.fieldOr σ d n%"Get" g = x, Act.fieldOr σ d n%"Set" s = y at hq ⊢
      cases a <;> cases x <;> cases y <;> first | rfl | (cases hq; done)

/-! ## Lists -/

/-- The elements without the first one that is the same as a value, when it is known which one that is. -/
theorem without_eq (hF : F.Knows K) {byValue : Bool} {v : Value M} : ∀ {ws : List (Value M)}, (K.amongIn byValue v ws).isSome = true →
    Act.without (sameIn byValue (F.val v)) (ws.map F.val) = (Act.without (sameIn byValue v) ws).map F.val
  | [], _ => rfl
  | w :: ws, hk => by
    unfold Knowledge.amongIn at hk
    cases hs : K.sameIn byValue v w with
    | none => simp only [hs] at hk; cases hk
    | some b =>
      simp only [List.map_cons, Act.without, Knowledge.sameIn_sound hF hs, Knowledge.sameIn_here hs]
      cases b with
      | true => rfl
      | false => simp only [hs] at hk; simp only [List.map_cons, without_eq hF hk]

/-- Where that element is. -/
theorem positionIn_eq (hF : F.Knows K) {byValue : Bool} {v : Value M} : ∀ {ws : List (Value M)} (i : Nat), (K.amongIn byValue v ws).isSome = true →
    positionIn (sameIn byValue (F.val v)) i (ws.map F.val) = positionIn (sameIn byValue v) i ws
  | [], _, _ => rfl
  | w :: ws, i, hk => by
    unfold Knowledge.amongIn at hk
    cases hs : K.sameIn byValue v w with
    | none => simp only [hs] at hk; cases hk
    | some b =>
      simp only [List.map_cons, positionIn, Knowledge.sameIn_sound hF hs, Knowledge.sameIn_here hs]
      cases b with
      | true => rfl
      | false => simp only [hs] at hk; exact positionIn_eq hF (i + 1) hk

theorem inserted_map (v : Value M) : ∀ (i : Nat) (ws : List (Value M)), Act.inserted (F.val v) i (ws.map F.val) = (Act.inserted v i ws).map (List.map F.val)
  | 0, ws => rfl
  | _ + 1, [] => rfl
  | i + 1, w :: ws => by
    simp only [List.map_cons, Act.inserted, inserted_map v i ws]
    cases Act.inserted v i ws <;> rfl

/-- A key that was found is no unknown. -/
theorem keyUnits_sound (h : Fills M F R) (hR : R σ τ) {v : Value M} {k : List Nat} (hk : Act.keyUnits σ v = some k) : Act.keyUnits τ (F.val v) = some k := by
  cases v with
  | record r =>
    show (match M.field τ (F.addr r) n%"Key" with | .str s => some (M.strUnits s) | _ => none) = some k
    have hk : (match M.field σ r n%"Key" with | .str s => some (M.strUnits s) | _ => none) = some k := hk
    rw [h.plain r _ hR]
    revert hk
    cases M.field σ r n%"Key" <;> intro hk <;> first | exact hk | (cases hk; done)
  | _ => cases hk

theorem sortedByKey_sound (h : Fills M F R) (hR : R σ τ) : ∀ {vs : List (Value M)} {sorted : List (List Nat × Value M)} {ws : List (Value M)},
    Act.sortedByKey σ vs sorted = some ws → Act.sortedByKey τ (vs.map F.val) (sorted.map fun p => (p.1, F.val p.2)) = some (ws.map F.val)
  | [], sorted, ws, hs => by cases hs; simp only [List.map_nil, Act.sortedByKey, List.map_map]; rfl
  | v :: vs, sorted, ws, hs => by
    unfold Act.sortedByKey at hs
    split at hs
    · next k hk =>
      simp only [List.map_cons, Act.sortedByKey, keyUnits_sound h hR hk, insertByKey_map]
      exact sortedByKey_sound h hR hs
    · cases hs

theorem keyUnits_both (h : Fills M F R) (hR : R σ τ) (both : F.both = true) (v : Value M) : Act.keyUnits τ (F.val v) = Act.keyUnits σ v := by
  cases v with
  | record r =>
    show (match M.field τ (F.addr r) n%"Key" with | .str s => some (M.strUnits s) | _ => none) = (match M.field σ r n%"Key" with | .str s => some (M.strUnits s) | _ => none)
    rw [h.plain r _ hR]
    cases M.field σ r n%"Key" with
    | sym s => rw [F.both_sym both]
    | real x => rw [F.both_real both]
    | _ => rfl
  | sym r => rw [F.both_sym both]; rfl
  | real x => rw [F.both_real both]; rfl
  | _ => rfl

theorem sortedByKey_none (h : Fills M F R) (hR : R σ τ) (both : F.both = true) : ∀ {vs : List (Value M)} {sorted : List (List Nat × Value M)},
    Act.sortedByKey σ vs sorted = none → Act.sortedByKey τ (vs.map F.val) (sorted.map fun p => (p.1, F.val p.2)) = none
  | [], _, hs => by cases hs
  | v :: vs, sorted, hs => by
    simp only [List.map_cons, Act.sortedByKey, keyUnits_both h hR both, insertByKey_map] at hs ⊢
    revert hs
    cases Act.keyUnits σ v with
    | none => exact fun _ => rfl
    | some k => exact sortedByKey_none h hR both

/-! ## Objects and execution contexts -/

theorem setMethods_keeps (h : Fills M F R) {o : Ref} (alone : F.fixed o = false) : ∀ (ms : List (Name × AlgId)) {σ τ : M.Store}, R σ τ → R (Act.setFields o ms σ) (Act.setFields (F.addr o) ms τ)
  | [], _, _, hR => hR
  | (m, a) :: ms, _, _, hR => setMethods_keeps h alone ms (h.setField o m (.alg a) hR alone)

/-- What names a field is no unknown. -/
theorem fieldName_sound {n : Value M} {f : Name} (hn : Prim.fieldName n = some f) : Prim.fieldName (F.val n) = some f := by
  cases n <;> first | exact hn | (cases hn; done)

theorem forgetDepth_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {cx : List Ref} (alone : K.topAlone cx = true) (hd : K.clearDepth σ cx = true) :
    R (Act.forgetDepth σ cx) (Act.forgetDepth τ (cx.map F.addr)) := by
  cases cx with
  | nil => exact hR
  | cons c cs =>
    have hd := depth?_eq h hF hR hd
    simp only [List.map_cons] at hd ⊢
    simp only [Act.forgetDepth, hd]
    cases Act.depth? σ (c :: cs) with
    | none => exact hR
    | some n => exact h.setField c _ .absent hR (topAlone_head hF alone)

/-! ## Each action -/

/-- `cases` on what an action looks at in its arguments and in the stack, up to `n` values one after the other. Where it fails, there is nothing to show. -/
macro "act_cases" n:num : tactic => `(tactic| (
  peel $n
  all_goals try exact .fail))
/-- The same for all that it looks at. -/
macro "act_cases" : tactic => `(tactic| act_cases 12)

namespace Acts

/-! ### Lists -/

theorem append : ActsAlike (M := M) .append := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next v r => exact .ok (h.push r v hR (hF.may alone))

theorem appendAll : ActsAlike (M := M) .appendAll := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next s r =>
  have := h.setElems r (M.elems σ r ++ M.elems σ s) hR (hF.may alone)
  rw [List.map_append, ← h.elems r hR, ← h.elems s hR] at this
  exact .ok this

theorem prepend : ActsAlike (M := M) .prepend := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next v r =>
  have := h.setElems r (v :: M.elems σ r) hR (hF.may alone)
  rw [List.map_cons, ← h.elems r hR] at this
  exact .ok this

theorem insertAt : ActsAlike (M := M) .insertAt := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next v r i =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.insertAt, h.elems r hR, inserted_map]
  cases Act.inserted v i (M.elems σ r) with
  | none => exact .fail
  | some ws => exact .ok (h.setElems r ws hR (hF.may alone))

theorem remove : ActsAlike (M := M) .remove := by
  intro F K R h hF E σ τ hR vs cx hk alone
  act_cases
  next v more r =>
  simp only [List.map_cons, Filling.val, Act.run, Act.remove, h.elems r hR, List.isEmpty_map, without_eq hF hk]
  exact .ok (h.setElems r _ hR (hF.may alone))

theorem removeFirst : ActsAlike (M := M) .removeFirst := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next r =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.removeFirst, h.elem r 0 hR]
  cases M.elem σ r 0 with
  | none => exact .fail
  | some _ => exact .ok (h.removeFirst r hR (hF.may alone))

theorem removeLast : ActsAlike (M := M) .removeLast := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next r =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.removeLast, h.elems r hR]
  cases M.elems σ r with
  | nil => exact .fail
  | cons v vs =>
    have := h.setElems r (v :: vs).dropLast hR (hF.may alone)
    rw [List.map_dropLast] at this
    exact .ok this

theorem replace : ActsAlike (M := M) .replace := by
  intro F K R h hF E σ τ hR vs cx hk alone
  act_cases 4
  next v r w more =>
  have of (E : Env M) (v : Value M) (r : Ref) (w : Value M) (more : List (Value M)) (σ : M.Store) (cx : List Ref) :
      Act.run .replace E (v :: .list r :: w :: more) σ cx = match positionIn (sameIn (!more.isEmpty) v) 0 (M.elems σ r) with
        | some i => .ok (M.setElem σ r i w) cx
        | none => .ok σ cx := by
    cases more with
    | nil =>
      show (match positionOf v r 0 σ with | (some i, σ) => Acted.ok (M.setElem σ r i w) cx | (none, σ) => .ok σ cx) = _
      unfold positionOf
      rw [List.drop_zero]
      show (match (positionIn (isSame v) 0 (M.elems σ r), σ) with | (some i, σ) => Acted.ok (M.setElem σ r i w) cx | (none, σ) => .ok σ cx) =
        match positionIn (isSame v) 0 (M.elems σ r) with | some i => .ok (M.setElem σ r i w) cx | none => .ok σ cx
      cases positionIn (isSame v) 0 (M.elems σ r) <;> rfl
    | cons x xs =>
      show (match (positionIn (isSameByValue v) 0 (M.elems σ r), σ) with | (some i, σ) => Acted.ok (M.setElem σ r i w) cx | (none, σ) => .ok σ cx) =
        match positionIn (isSameByValue v) 0 (M.elems σ r) with | some i => .ok (M.setElem σ r i w) cx | none => .ok σ cx
      cases positionIn (isSameByValue v) 0 (M.elems σ r) <;> rfl
  simp only [List.map_cons, Filling.val, of, h.elems r hR, List.isEmpty_map, positionIn_eq hF 0 hk]
  cases positionIn (sameIn (!more.isEmpty) v) 0 (M.elems σ r) with
  | none => exact .ok hR
  | some i => exact .ok (h.setElem r i w hR (hF.may alone))

theorem sortByKey : ActsAlike (M := M) .sortByKey := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next r =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.sortByKey, h.elems r hR]
  cases hs : Act.sortedByKey σ (M.elems σ r) [] with
  | none => exact .fail fun both => by rw [show Act.sortedByKey τ ((M.elems σ r).map F.val) [] = none from sortedByKey_none h hR both hs]; failed
  | some ws =>
    rw [show Act.sortedByKey τ ((M.elems σ r).map F.val) [] = some (ws.map F.val) from sortedByKey_sound h hR hs]
    exact .ok (h.setElems r ws hR (hF.may alone))

/-! ### Objects -/

/-- An object has the ordinary internal methods already. -/
theorem setOrdinaryMethods : ActsAlike (M := M) .setOrdinaryMethods := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  exact .ok hR

theorem setMethodsOf : ActsAlike (M := M) .setMethodsOf := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next o kind =>
  show AlikeA F R (match E.prog.objects.find? kind with | some ms => .ok (Act.setFields o (ms.filter fun (m, _) => Act.isEssential m) σ) cx | none => .fail (.unsupported kind) σ)
    (match E.prog.objects.find? kind with | some ms => .ok (Act.setFields (F.addr o) (ms.filter fun (m, _) => Act.isEssential m) τ) (cx.map F.addr) | none => .fail (.unsupported kind) τ)
  cases E.prog.objects.find? kind with
  | none => exact .fail
  | some ms => exact .ok (setMethods_keeps h (hF.may alone) _ hR)

theorem setInternalMethod : ActsAlike (M := M) .setInternalMethod := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next o m a => exact .ok (h.setField o m (.alg a) hR (hF.may alone))

theorem createDataProperty : ActsAlike (M := M) .createDataProperty := by
  intro F K R h hF E σ τ hR vs cx hk alone
  act_cases 6
  next k o d =>
  obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.1 (show (K.clear k && [.obj o, .record d].all (K.knowsAttributes σ)) = true from hk)
  obtain ⟨hw, he, hc⟩ := knowsAttributes_field (List.all_eq_true.1 ha (.record d) (.tail _ (.head _)))
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.createDataProperty, hF.key? (v := k) hk, flag_eq h hF hR hw, flag_eq h hF hR he, flag_eq h hF hR hc]
  cases hk' : k.key? with
  | none => exact .fail
  | some k => cases hv : Act.fieldOr σ d n%"Value" .undefined with
    | none => exact .fail
    | some x => rw [fieldOr_undefined h hR hv]; exact .ok (h.setProp o k (.data x _ _ _) hR (hF.may (Bool.and_eq_true_iff.1 alone).1) (hF.mayKey (Bool.and_eq_true_iff.1 alone).2 hk'))

theorem createAccessorProperty : ActsAlike (M := M) .createAccessorProperty := by
  intro F K R h hF E σ τ hR vs cx hk alone
  act_cases 6
  next k o d =>
  obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.1 (show (K.clear k && [.obj o, .record d].all (K.knowsAttributes σ)) = true from hk)
  obtain ⟨_, he, hc⟩ := knowsAttributes_field (List.all_eq_true.1 ha (.record d) (.tail _ (.head _)))
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.createAccessorProperty, hF.key? (v := k) hk, flag_eq h hF hR he, flag_eq h hF hR hc]
  cases hk' : k.key? with
  | none => exact .fail
  | some k => cases hg : Act.fieldOr σ d n%"Get" .undefined with
    | none => exact .fail
    | some g => cases hs : Act.fieldOr σ d n%"Set" .undefined with
      | none => exact .fail
      | some s => rw [fieldOr_undefined h hR hg, fieldOr_undefined h hR hs]; exact .ok (h.setProp o k (.accessor g s _ _) hR (hF.may (Bool.and_eq_true_iff.1 alone).1) (hF.mayKey (Bool.and_eq_true_iff.1 alone).2 hk'))

theorem replaceWithAccessor : ActsAlike (M := M) .replaceWithAccessor := by
  intro F K R h hF E σ τ hR vs cx hk alone
  act_cases 10
  next k o c e d =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.replaceWithAccessor, hF.key? (v := k) hk]
  cases hk' : k.key? with
  | none => exact .fail
  | some k => cases hg : Act.fieldOr σ d n%"Get" .undefined with
    | none => exact .fail
    | some g => cases hs : Act.fieldOr σ d n%"Set" .undefined with
      | none => exact .fail
      | some s => rw [fieldOr_undefined h hR hg, fieldOr_undefined h hR hs]; exact .ok (h.setProp o k (.accessor g s e c) hR (hF.may (Bool.and_eq_true_iff.1 alone).1) (hF.mayKey (Bool.and_eq_true_iff.1 alone).2 hk'))

theorem replaceWithData : ActsAlike (M := M) .replaceWithData := by
  intro F K R h hF E σ τ hR vs cx hk alone
  act_cases 10
  next k o c e d =>
  obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.1 (show (K.clear k && [.obj o, .record d, .bool c, .bool e].all (K.knowsAttributes σ)) = true from hk)
  obtain ⟨hw, _, _⟩ := knowsAttributes_field (List.all_eq_true.1 ha (.record d) (.tail _ (.head _)))
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.replaceWithData, hF.key? (v := k) hk, flag_eq h hF hR hw]
  cases hk' : k.key? with
  | none => exact .fail
  | some k => cases hv : Act.fieldOr σ d n%"Value" .undefined with
    | none => exact .fail
    | some x => rw [fieldOr_undefined h hR hv]; exact .ok (h.setProp o k (.data x _ e c) hR (hF.may (Bool.and_eq_true_iff.1 alone).1) (hF.mayKey (Bool.and_eq_true_iff.1 alone).2 hk'))

theorem setAttributes : ActsAlike (M := M) .setAttributes := by
  intro F K R h hF E σ τ hR vs cx hk alone
  act_cases 6
  next k o d =>
  obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.1 (show (K.clear k && K.saysKey o k && K.knowsAttributes σ (.record d)) = true from hk)
  obtain ⟨hk, hs⟩ := Bool.and_eq_true_iff.1 hk
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.setAttributes, hF.key? (v := k) hk]
  cases hk' : k.key? with
  | none => exact .fail
  | some k =>
    simp only [Option.map_some, h.prop o k hR (hF.saysKey hs hk')]
    cases M.prop σ o k with
    | none => exact .fail
    | some p =>
      simp only [Option.map_some]
      cases hq : Act.written σ d p with
      | none => exact .fail fun both => by rw [written_both h hR both, hq]; failed
      | some q => rw [written_some h hF hR ha hq]; exact .ok (h.setProp o k q hR (hF.may (Bool.and_eq_true_iff.1 alone).1) (hF.mayKey (Bool.and_eq_true_iff.1 alone).2 hk'))

theorem removeOwnProperty : ActsAlike (M := M) .removeOwnProperty := by
  intro F K R h hF E σ τ hR vs cx hk alone
  act_cases 4
  next k o =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.removeOwnProperty, hF.key? (v := k) hk]
  cases k.key? with
  | none => exact .fail
  | some k => exact .ok (h.removeProp o k hR (hF.may alone))

theorem setFieldNamed : ActsAlike (M := M) .setFieldNamed := by
  intro F K R h hF E σ τ hR vs cx hk alone
  act_cases 5
  next n v r =>
    have hk : (match Prim.fieldName n with | some f => K.tellsOf r f | none => true) = true := hk
    simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.setFieldNamed]
    cases hn : Prim.fieldName n with
    | none => exact .fail
    | some f =>
      rw [hn] at hk
      rw [fieldName_sound hn]
      simp only [h.field r f hR (hF.tellsOf hk), isThere_eq]
      cases isThere (M.field σ r f) with
      | true => exact .ok (h.setField r f v hR (hF.may alone))
      | false => exact .fail
  next n v r =>
    simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.setFieldNamed]
    cases hn : Prim.fieldName n with
    | none => exact .fail
    | some f => rw [fieldName_sound hn]; exact .ok (h.setField r f v hR (hF.may alone))

theorem removeField : ActsAlike (M := M) .removeField := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next r f => exact .ok (h.setField r f .absent hR (hF.may alone))

/-! ### Environments -/

theorem createMutable : ActsAlike (M := M) .createMutable := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next env n b => exact .ok (h.setBinding env n (.uninitialized true false b) hR (hF.may alone))

theorem createImmutable : ActsAlike (M := M) .createImmutable := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next env n b => exact .ok (h.setBinding env n (.uninitialized false b false) hR (hF.may alone))

theorem setBoundValue : ActsAlike (M := M) .setBoundValue := by
  intro F K R h hF E σ τ hR vs cx hk alone
  act_cases 6
  next env n x =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.setBoundValue, h.binding env n hR (hF.saysOf hk)]
  cases hx : x.language? with
  | none => cases M.binding σ env n with
    | none => exact .fail
    | some b => cases b <;> exact .fail
  | some x => rw [F.language? hx]; cases M.binding σ env n with
    | none => exact .fail
    | some b => cases b with
      | direct u m s d => exact .ok (h.setBinding env n (.direct x m s d) hR (hF.may alone))
      | uninitialized m s d => exact .ok (h.setBinding env n (.direct x m s d) hR (hF.may alone))
      | indirect a b => exact .fail

theorem recordInitialized : ActsAlike (M := M) .recordInitialized := by
  intro F K R h hF E σ τ hR vs cx hk alone
  act_cases
  next env n =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.recordInitialized, h.binding env n hR (hF.saysOf hk)]
  cases M.binding σ env n with
  | none => exact .fail
  | some b => cases b <;> first | exact .fail | exact .ok hR

theorem removeBinding : ActsAlike (M := M) .removeBinding := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next env n => exact .ok (h.removeBinding env n hR (hF.may alone))

theorem createIndirect : ActsAlike (M := M) .createIndirect := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next env n m n' => exact .ok (h.setBinding env n (.indirect m n') hR (hF.may alone))

/-! ### Execution contexts -/

theorem pushContext : ActsAlike (M := M) .pushContext := by
  intro F K R h hF E σ τ hR vs cx hd alone
  act_cases 3
  next c =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.pushContext, depth?_eq h hF hR hd]
  cases Act.depth? σ cx with
  | none => exact AlikeA.ok (cx := c :: cx) hR
  | some n => exact AlikeA.ok (cx := c :: cx) (h.setField c _ (.math (.int (.ofNat (n + 1)))) hR (hF.may alone))

theorem restoreContext : ActsAlike (M := M) .restoreContext := by
  intro F K R h hF E σ τ hR vs cx hd alone
  act_cases
  next a b c d cx =>
  have alone : K.topAlone (c :: d :: cx) = true := alone
  have alone₂ : F.shared d = false := hF.alone (by simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.1 (show (!K.fixes c && !K.shares d) = true from alone)).2)
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.restoreContext, F.beq_addr (a := a) (.inr (.inr (F.shared_of_fixed (topAlone_head hF alone)))),
    F.beq_addr (a := b) (.inr (.inr alone₂))]
  cases Nat.beq a c && Nat.beq b d with
  | true => exact AlikeA.ok (cx := d :: cx) (forgetDepth_alike h hF hR (cx := c :: d :: cx) alone hd)
  | false => exact .fail

theorem removeContext : ActsAlike (M := M) .removeContext := by
  intro F K R h hF E σ τ hR vs cx hd alone
  act_cases
  next a c cx =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.removeContext, F.beq_addr (a := a) (.inr (.inr (F.shared_of_fixed (topAlone_head hF alone))))]
  cases Nat.beq a c with
  | true => exact .ok (forgetDepth_alike h hF hR (cx := c :: cx) alone hd)
  | false => exact .fail

theorem suspend : ActsAlike (M := M) .suspend := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  exact .ok hR

theorem setComponent : ActsAlike (M := M) .setComponent := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next c f v => exact .ok (h.setField c f v hR (hF.may alone))

theorem initializeContext : ActsAlike (M := M) .initializeContext := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  exact .ok hR

theorem setResumption : ActsAlike (M := M) .setResumption := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases 5
  next c a cs =>
  simp only [List.map_cons, List.map_nil, Filling.val, F.vals_eq, Act.run, Act.setResumption]
  show AlikeA F R _ (match E.prog.def? a with | some (.proc q) => _ | _ => _)
  cases E.prog.def? a with
  | none => exact .fail
  | some d => cases d with
    | host => exact .fail
    | proc q =>
      have hb := bindArgs_alike h false q.params cs hR
      simp only
      revert hb
      generalize bindArgs false q.params cs σ = x, bindArgs false q.params (cs.map F.val) τ = y
      intro hb
      cases hb with
      | fail => exact .fail
      | @ok vs σ τ hR =>
        have := h.setSuspended c [.alg q.id 0 (initialLocals vs q.size) 0] hR (hF.may alone)
        simp only [Act.startOf, initialLocals_eq]
        exact .ok this

theorem replaceEvaluation : ActsAlike (M := M) .replaceEvaluation := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next t f a cs =>
  have := h.setField t (evaluationOf f) (.closure a cs) hR (hF.may alone)
  exact .ok this

theorem resumeTopContext : ActsAlike (M := M) .resumeTopContext := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next c cx => exact AlikeA.ok (cx := c :: cx) hR

theorem discardResources : ActsAlike (M := M) .discardResources := by
  intro F K R h hF E σ τ hR vs cx hd alone
  act_cases
  next => exact .ok hR
  next c cx =>
  simp only [List.map_nil, List.map_cons, Act.run, Act.discardResources]
  cases M.limits.tailCalls with
  | false => exact AlikeA.ok (cx := c :: cx) hR
  | true =>
    have hd := contextDepth_eq h hF hR (cx := c :: cx) hd
    rw [List.map_cons] at hd
    simp only [hd]
    have here := topAlone_head hF alone
    exact AlikeA.ok (cx := c :: cx) (h.setField c _ (.bool true) (h.setField c _ (.math (.int (.ofNat _))) hR here) here)

/-! ### Data Blocks and Memory events -/

theorem zeroBytes : ActsAlike (M := M) .zeroBytes := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next r =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.zeroBytes, h.length r hR]
  have := h.setElems r (List.replicate (M.length σ r) (Prim.nat 0)) hR (hF.may alone)
  rw [List.map_replicate] at this
  exact .ok this

theorem storeBytes : ActsAlike (M := M) .storeBytes := by
  rintro F K R h hF E σ τ hR vs cx - alone
  act_cases
  next bytes r i =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.storeBytes, h.elems bytes hR, h.length _ hR]
  cases hn : natsOf (M.elems σ bytes) with
  | none => exact .fail fun both => by rw [natsOf_both both, hn]; failed
  | some _ =>
    rw [natsOf_sound hn]
    cases Nat.ble (i + M.length σ bytes) (M.length σ r) with
    | false => exact .fail
    | true => exact .ok (storeElems_keeps h r (hF.may alone) i _ hR)

theorem addEvent : ActsAlike (M := M) .addEvent := by
  intro F K R h hF E σ τ hR vs cx hc alone
  act_cases
  next e events =>
  have hr : M.field τ (F.env E).agent n%"EventsRecord" = F.val (M.field σ E.agent n%"EventsRecord") := h.plain _ _ hR
  simp only [Knowledge.clearFor] at hc
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.addEvent, hr]
  revert hc
  cases M.field σ E.agent n%"EventsRecord" with
  | record record =>
    intro hc
    have ha := add_alike h hF hR hc
    simp only [Filling.val]
    revert ha
    generalize Memory.add record events e σ = x, Memory.add (F.addr record) (F.addr events) (F.addr e) τ = y
    intro ha
    cases ha with
    | ok hR => exact .ok hR
    | error fails => exact .fail fun both => by rw [Except.failsWith_eq (fails both)]; failed
  | _ => exact fun _ => .fail

theorem addSynchronization : ActsAlike (M := M) .addSynchronization := by
  intro F K R h hF E σ τ hR vs cx hc alone
  act_cases
  next pair pairs =>
  have hr : M.field τ (F.env E).agent n%"EventsRecord" = F.val (M.field σ E.agent n%"EventsRecord") := h.plain _ _ hR
  simp only [Knowledge.clearFor] at hc
  obtain ⟨alone, there⟩ := Bool.and_eq_true_iff.1 (show (!K.fixes pairs && match M.field σ E.agent n%"EventsRecord" with | .record record => !K.fixes record | _ => true) = true from alone)
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.addSynchronization, hr]
  revert there hc
  cases M.field σ E.agent n%"EventsRecord" with
  | record record =>
    simp only [Filling.val, h.elem pair 0 hR]
    intro hc there
    revert hc
    cases M.elem σ pair 0 with
    | none => exact fun _ => .fail
    | some v => cases v with
      | record s =>
        intro hc
        obtain ⟨hs, he⟩ := Bool.and_eq_true_iff.1 hc
        simp only [Option.map_some, Filling.val, accessOf_eq h hF hR he]
        exact .ok (h.push pairs (.list pair) (follow_keeps h hF hR (hF.may there) hs _) (hF.may alone))
      | _ => exact fun _ => .fail
  | _ => exact fun _ _ => .fail

/-! ### Calls -/

/-- Lowering makes calls of four actions, so they have no meaning as a step. The machine stops there, and this says nothing of them. -/
theorem lowered {a : Action} (ha : Act.run (M := M) a = Act.lowered) : ActsAlike (M := M) a := by
  rintro F K R h hF E σ τ hR vs cx - alone
  rw [ha]
  exact .fail

end Acts

/-! ## All of them -/

/-- Does an action as the machine does it, when what it looks at is known, and what it changes is alone at its address. -/
def Knowledge.actClear (K : Knowledge M.toSorts) (a : Action) (E : Env M) (vs : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match K.clearFor E σ cx a vs && K.mayChange E σ cx a vs with
  | true => Act.run a E vs σ cx
  | false => .fail unknownFault σ

/-- Does an action where some values are not known. -/
def Knowledge.act (K : Knowledge M.toSorts) (a : Action) (E : Env M) (vs : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match a with
  | .createIntrinsics => K.createIntrinsics E vs σ cx
  | .takeGarbage => K.takeGarbage E vs σ cx
  | a => K.actClear a E vs σ cx

theorem actClear_alike {a : Action} (ha : ActsAlike (M := M) a) (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (vs : List (Value M)) (cx : List Ref) :
    AlikeA F R (K.actClear a E vs σ cx) (Act.run a (F.env E) (vs.map F.val) τ (cx.map F.addr)) := by
  unfold Knowledge.actClear
  split
  · next hk => obtain ⟨hk, alone⟩ := Bool.and_eq_true_iff.1 hk; exact ha h hF hR vs cx hk alone
  · next hn => exact .fail fun both => by rw [hF.both both, clearFor_nothing, mayChange_nothing] at hn; cases hn

/-- spec 025 FR2: what an action does with unknowns is what it does with any values in their place. -/
theorem act_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (a : Action) (vs : List (Value M)) (cx : List Ref) :
    AlikeA F R (K.act a E vs σ cx) (Act.run a (F.env E) (vs.map F.val) τ (cx.map F.addr)) := by
  cases a with
  | createIntrinsics => exact createIntrinsics_alike h hF hR vs cx
  | takeGarbage => exact takeGarbage_alike h hF hR vs cx
  | enterCriticalSection => exact actClear_alike (Acts.lowered (a := .enterCriticalSection) rfl) h hF hR vs cx
  | leaveCriticalSection => exact actClear_alike (Acts.lowered (a := .leaveCriticalSection) rfl) h hF hR vs cx
  | suspendAgent => exact actClear_alike (Acts.lowered (a := .suspendAgent) rfl) h hF hR vs cx
  | wakeAgent => exact actClear_alike (Acts.lowered (a := .wakeAgent) rfl) h hF hR vs cx
  | append => exact actClear_alike Acts.append h hF hR vs cx
  | appendAll => exact actClear_alike Acts.appendAll h hF hR vs cx
  | prepend => exact actClear_alike Acts.prepend h hF hR vs cx
  | insertAt => exact actClear_alike Acts.insertAt h hF hR vs cx
  | remove => exact actClear_alike Acts.remove h hF hR vs cx
  | removeFirst => exact actClear_alike Acts.removeFirst h hF hR vs cx
  | removeLast => exact actClear_alike Acts.removeLast h hF hR vs cx
  | replace => exact actClear_alike Acts.replace h hF hR vs cx
  | sortByKey => exact actClear_alike Acts.sortByKey h hF hR vs cx
  | setOrdinaryMethods => exact actClear_alike Acts.setOrdinaryMethods h hF hR vs cx
  | setMethodsOf => exact actClear_alike Acts.setMethodsOf h hF hR vs cx
  | setInternalMethod => exact actClear_alike Acts.setInternalMethod h hF hR vs cx
  | createDataProperty => exact actClear_alike Acts.createDataProperty h hF hR vs cx
  | createAccessorProperty => exact actClear_alike Acts.createAccessorProperty h hF hR vs cx
  | replaceWithAccessor => exact actClear_alike Acts.replaceWithAccessor h hF hR vs cx
  | replaceWithData => exact actClear_alike Acts.replaceWithData h hF hR vs cx
  | setAttributes => exact actClear_alike Acts.setAttributes h hF hR vs cx
  | removeOwnProperty => exact actClear_alike Acts.removeOwnProperty h hF hR vs cx
  | setFieldNamed => exact actClear_alike Acts.setFieldNamed h hF hR vs cx
  | removeField => exact actClear_alike Acts.removeField h hF hR vs cx
  | createMutable => exact actClear_alike Acts.createMutable h hF hR vs cx
  | createImmutable => exact actClear_alike Acts.createImmutable h hF hR vs cx
  | setBoundValue => exact actClear_alike Acts.setBoundValue h hF hR vs cx
  | recordInitialized => exact actClear_alike Acts.recordInitialized h hF hR vs cx
  | removeBinding => exact actClear_alike Acts.removeBinding h hF hR vs cx
  | createIndirect => exact actClear_alike Acts.createIndirect h hF hR vs cx
  | pushContext => exact actClear_alike Acts.pushContext h hF hR vs cx
  | restoreContext => exact actClear_alike Acts.restoreContext h hF hR vs cx
  | removeContext => exact actClear_alike Acts.removeContext h hF hR vs cx
  | suspend => exact actClear_alike Acts.suspend h hF hR vs cx
  | setComponent => exact actClear_alike Acts.setComponent h hF hR vs cx
  | initializeContext => exact actClear_alike Acts.initializeContext h hF hR vs cx
  | setResumption => exact actClear_alike Acts.setResumption h hF hR vs cx
  | replaceEvaluation => exact actClear_alike Acts.replaceEvaluation h hF hR vs cx
  | resumeTopContext => exact actClear_alike Acts.resumeTopContext h hF hR vs cx
  | discardResources => exact actClear_alike Acts.discardResources h hF hR vs cx
  | zeroBytes => exact actClear_alike Acts.zeroBytes h hF hR vs cx
  | storeBytes => exact actClear_alike Acts.storeBytes h hF hR vs cx
  | addEvent => exact actClear_alike Acts.addEvent h hF hR vs cx
  | addSynchronization => exact actClear_alike Acts.addSynchronization h hF hR vs cx

end Facts
