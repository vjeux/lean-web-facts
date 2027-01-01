import Facts.Lists

/-!
# More primitives on Records and execution contexts, with unknowns

And those that ask the implementation, and those that stop every run, since lowering turns them into something else or nobody has written them yet (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## The execution context stack -/

/-- Whether it is known of each execution context if its resources were discarded. -/
def knowsDiscarded : Check M := fun K E _ σ => E.context.all fun c => K.hasKind (M.field σ c n%"discarded")

theorem keptContexts_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) : ∀ {cs : List Ref}, (cs.all fun c => K.hasKind (M.field σ c n%"discarded")) = true →
    Prim.keptContexts τ (cs.map F.addr) = (Prim.keptContexts σ cs).map F.addr := by
  intro cs hk
  unfold Prim.keptContexts
  rw [List.filter_map]
  refine congrArg (List.map F.addr) (List.filter_congr fun c hc => ?_)
  have hk := List.all_eq_true.1 hk c hc
  simp only [notSecret, Function.comp, h.said c _ hR]
  revert hk
  generalize M.field σ c n%"discarded" = v
  intro hk
  by_value v hF hk

/-- Whether it is known of each execution context if it has a script or a module, up to the first one that has. -/
def Knowledge.knowsScript (K : Knowledge M.toSorts) (σ : M.Store) : List Ref → Bool
  | [] => true
  | c :: cs => match M.field σ c n%"ScriptOrModule" with
    | .null | .absent => K.knowsScript σ cs
    | v => K.hasKind v

def knowsScripts : Check M := fun K E _ σ => K.knowsScript σ E.context

theorem scriptContext_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) : ∀ {cs : List Ref}, K.knowsScript σ cs = true →
    Prim.scriptContext τ (cs.map F.addr) = F.val (Prim.scriptContext σ cs)
  | [], _ => rfl
  | c :: cs, hk => by
    have ih := scriptContext_eq h hF hR (cs := cs)
    unfold Knowledge.knowsScript at hk
    simp only [notSecret, List.map_cons, Prim.scriptContext, h.said c _ hR]
    revert hk
    generalize M.field σ c n%"ScriptOrModule" = v
    intro hk
    cases v with
    | null => exact ih hk
    | absent => exact ih hk
    | sym r => rcases hF.cases hk with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
    | real x => by_real (hF.hides (v := .real x) (not_hidden hk))
    | _ => rfl

/-! ## What the implementation is asked for -/

/-- An answer of the implementation, as a result; `other` is what comes of none. -/
def ofAnswer (other : Res M (Value M)) (σ : M.Store) : Option (Except Name (Value M × M.Store)) → Res M (Value M)
  | some (.ok (v, σ)) => .ok v σ
  | some (.error what) => .fail (.unsupported what) σ
  | none => other

theorem ofAnswer_alike (hR : R σ τ) {x y : Option (Except Name (Value M × M.Store))} (ha : AnswerFilled F R x y) {a b : Res M (Value M)} (hn : Alike F R F.val a b) :
    Alike F R F.val (ofAnswer a σ x) (ofAnswer b τ y) := by
  cases ha with
  | none => exact hn
  | ok hR => exact .ok hR
  | error => exact .fail

theorem askedField_alike (h : Fills M F R) (hR : R σ τ) (record f : Name) : Alike F R F.val (Prim.askedField record f σ) (Prim.askedField record f τ) := by
  have is (ρ : M.Store) : Prim.askedField record f ρ = ofAnswer (.fail (.unsupported record) ρ) ρ (M.implementation record [.enum f] ρ) := by
    unfold Prim.askedField ofAnswer
    rcases M.implementation record [.enum f] ρ with _ | _ | ⟨_, _⟩ <;> rfl
  rw [is, is]
  exact ofAnswer_alike hR (h.implementation record [.enum f] hR (fun v hv => by rw [List.mem_singleton.1 hv]; rfl) fun v hv r e => by rw [List.mem_singleton.1 hv] at e; cases e) .fail

/-- Whether no unknown is in a Record, or in one that it has. -/
def Knowledge.clearRecord (K : Knowledge M.toSorts) (σ : M.Store) : Value M → Bool
  | .record r => (M.fields σ r).all fun p => K.clear p.2 && match p.2 with
    | .record s => (M.fields σ s).all fun q => K.clear q.2
    | _ => true
  | _ => true

/-- That is checked of each argument before the implementation is asked. -/
def hasClearRecords : Check M := fun K _ args σ => args.all (K.clearRecord σ)

theorem clearRecord_nothing (v : Value M) : (Knowledge.nothing : Knowledge M.toSorts).clearRecord σ v = true := by
  unfold Knowledge.clearRecord
  split
  · refine List.all_eq_true.2 fun p _ => ?_
    rw [clear_none, Bool.true_and]
    split
    · exact List.all_eq_true.2 fun _ _ => clear_none _
    · rfl
  · rfl

theorem clearRecord_sound (hF : F.Knows K) {v : Value M} (hv : K.clearRecord σ v = true) : KnownRecord F (M.field σ) v := by
  rintro r rfl f
  simp only [Knowledge.clearRecord, List.all_eq_true, Bool.and_eq_true] at hv
  rcases field_among σ r f with e | ⟨p, hp, _, e⟩
  · rw [e]; exact ⟨rfl, fun _ h => by cases h⟩
  · obtain ⟨hc, hn⟩ := hv p hp
    rw [e] at hc hn
    refine ⟨hF.isUnknown hc, fun s hs g => ?_⟩
    rw [hs] at hn
    rcases field_among σ s g with e | ⟨q, hq, _, e⟩
    · rw [e]; rfl
    · rw [← e]; exact hF.isUnknown (List.all_eq_true.1 hn q hq)

/-! ## Fields by a computed name -/

theorem fieldNameOf_eq (hF : F.Knows K) {v n : Value M} (hv : K.clear v = true) (hn : K.clear n = true) :
    Prim.fieldNameOf (F.val v) (F.val n) = (Prim.fieldNameOf v n).map fun p => (F.addr p.1, p.2) := by
  unfold Prim.fieldNameOf
  rw [fieldName_eq hF hn]
  cases Prim.fieldName n <;> cases v <;> first
    | rfl
    | (rw [hF.sym (hF.clear_sym hv)]; rfl)
    | (rw [hF.real (hF.clear_real hv)]; rfl)

/-! ## Cells of a FinalizationRegistry -/

/-- Whether nothing is hidden where a cell says whether it is empty. -/
def knowsCells : Check M := fun K _ args σ => match args with
  | [.list r] => (M.elems σ r).all fun c => match c with
    | .record r => !K.isHidden (M.field σ r n%"WeakRefTarget")
    | c => !K.isHidden c
  | _ => true

theorem emptyCell_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) : ∀ {cs : List (Value M)},
    (cs.all fun c => match c with | .record r => !K.isHidden (M.field σ r n%"WeakRefTarget") | c => !K.isHidden c) = true →
      Prim.emptyCell τ (cs.map F.val) = (Prim.emptyCell σ cs).map F.val
  | [], _ => rfl
  | c :: cs, hk => by
    obtain ⟨hc, hk⟩ := Bool.and_eq_true_iff.1 hk
    have ih := emptyCell_eq h hF hR hk
    cases c with
    | record r =>
      have hc := hF.hides (show K.isHidden (M.field σ r n%"WeakRefTarget") = false by simpa only [Bool.not_eq_true'] using hc)
      simp only [notSecret, List.map_cons, Filling.val, Prim.emptyCell, h.said r _ hR]
      revert hc
      generalize M.field σ r n%"WeakRefTarget" = v
      intro hc
      cases v with
      | enum e =>
        simp only [Filling.val]
        cases Nat.beq e n%"empty" with
        | true => rfl
        | false => exact ih
      | sym r =>
        obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
        rw [e]
        cases w <;> first
          | (cases hw; done)
          | exact ih
      | real x => rcases F.real_cases hc with e | ⟨_, e⟩ <;> rw [e] <;> exact ih
      | _ => exact ih
    | sym r =>
      obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
      rw [List.map_cons, e]
      cases w <;> first
        | (cases hw; done)
        | exact ih
    | real x =>
      rcases hF.real_cases (x := x) (by simpa only [Bool.not_eq_true'] using hc) with e | ⟨_, e⟩ <;> rw [List.map_cons, e] <;> exact ih
    | _ => exact ih

/-- Whether the store says what this component of an execution context is. -/
def tellsComponent : Check M := fun K _ args _ => match args with
  | [.record c, .enum f] => K.tellsOf c f
  | _ => true

/-- Whether it says that of the field that a value names. -/
def tellsNamed : Check M := fun K _ args _ => match args with
  | [v, n] => match Prim.fieldNameOf v n with
    | some (r, f) => K.tellsOf r f
    | none => true
  | _ => true

/-- Whether it says that of every field of a Record. -/
def tellsAllFields : Check M := fun K _ args _ => match args with
  | [.record r] => !K.hides r
  | _ => true

/-- Whether the store says something of the binding. -/
def saysBinding : Check M := fun K _ args _ => match args with
  | [.record env, .str n] => K.saysOf env n
  | _ => true

namespace Prims

theorem boundValue : CarriesIf (M := M) saysBinding Prim.boundValue := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.boundValue
  split
  · next env n =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.binding env n hR (hF.saysOf hs)]
    cases M.binding σ env n with
    | none => exact .fail
    | some b => cases b with
      | direct v m s d => exact .ok (to := F.val) (a := v.val) hR
      | _ => exact .fail
  · exact .fail

theorem indirection : CarriesIf (M := M) saysBinding Prim.indirection := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.indirection
  split
  · next env n =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.binding env n hR (hF.saysOf hs)]
    cases M.binding σ env n with
    | none => exact .fail
    | some b => cases b with
      | indirect m n => exact newList_alike h hR [m, .str n]
      | _ => exact .fail
  · exact .fail

theorem executionContexts : CarriesIf (M := M) knowsDiscarded Prim.executionContexts := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.executionContexts
  split
  · simp only [List.map_nil, Filling.env, keptContexts_eq h hF hR hs]
    have := newList_alike h hR ((Prim.keptContexts σ E.context).map .record)
    rw [List.map_map] at this ⊢
    exact this
  · exact .fail

theorem topScriptContext : CarriesIf (M := M) knowsScripts Prim.topScriptContext := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.topScriptContext
  split
  · simp only [List.map_nil, Filling.env, scriptContext_eq h hF hR hs]
    exact .ok hR
  · exact .fail

theorem activeFunction : Follows (M := M) Prim.activeFunction := by
  intro F R h E σ τ hR args hk
  obtain ⟨P, callers, cx, ag⟩ := E
  cases cx with
  | nil => cases args <;> exact .fail
  | cons c cs => cases args with
    | nil => exact fieldOf_alike h hR c _ (F.hidden_plain rfl c)
    | cons v vs => exact .fail

theorem seenAsCaller : Follows (M := M) Prim.seenAsCaller := by
  intro F R h E σ τ hR args hk
  unfold Prim.seenAsCaller
  split
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split <;> exact .ok hR
  · next f =>
    simp only [notSecret, List.map_cons, List.map_nil, Filling.val, h.said f _ hR]
    generalize M.field σ f n%"Behaviour" = v
    cases v with
    | alg a => simp only [Filling.val]; split <;> first | exact .ok hR | exact .ok (a := Val.obj f) hR
    | closure a vs => simp only [Filling.val]; split <;> first | exact .ok hR | exact .ok (a := Val.obj f) hR
    | _ => exact .fail
  · exact .fail

/-- A component of an execution context. -/
theorem component : CarriesIf (M := M) tellsComponent Prim.component := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.component
  split
  · next c f => exact fieldOf_alike h hR c f (hF.tellsOf hs)
  · rename_i no
    have known := hF.of_clears hc
    rcases args with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
    · exact .fail
    · exact .fail
    · rw [List.map_cons, List.map_cons, List.map_nil]
      cases v with
      | record r =>
        cases w with
        | enum f => exact absurd rfl (no r f)
        | sym s => rw [F.val_known known.tail.head]; exact .fail
        | real y => rw [F.val_known_real known.tail.head]; exact .fail
        | _ => exact .fail
      | sym s => rw [F.val_known known.head]; exact .fail
      | real y => rw [F.val_known_real known.head]; exact .fail
      | _ => exact .fail
    · exact .fail

/-- A copy of a List or a Record, with all that the Record has in it. -/
theorem copy : CarriesIf (M := M) tellsAllFields Prim.copy := by
  intro F K R h hF E σ τ hR args hc hs
  have hk := hF.of_clears hc
  rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail
  · cases v with
    | list r => exact extended_alike h hR r []
    | record r =>
      show Alike F R F.val
        (match M.kind σ r with | some k => (match M.alloc σ k (M.fields σ r) with | (r', σ) => .ok (.record r') σ) | none => Prim.badArgs σ)
        (match M.kind τ (F.addr r) with
          | some k => (match M.alloc τ k (M.fields τ (F.addr r)) with | (r', τ) => .ok (.record r') τ)
          | none => Prim.badArgs τ)
      rw [h.kind r hR, h.fields r hR (hF.hidesNot (by simpa only [tellsAllFields, Bool.not_eq_true'] using hs))]
      cases M.kind σ r with
      | none => exact .fail
      | some k => exact alloc_alike h hR k _ .record fun _ => rfl
    | sym r => rw [List.map_cons, F.val_known hk.head]; exact .fail
    | _ => exact .fail
  · cases v with
    | sym r => rw [List.map_cons, F.val_known hk.head]; exact .fail
    | _ => exact .fail

/-- "the field named" by a value, which the Record has, or the implementation has in its place. -/
theorem fieldNamed : CarriesIf (M := M) tellsNamed Prim.fieldNamed := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.fieldNamed
  split
  · next v n =>
    have hc := K.clears_cons hc
    simp only [List.map_cons, List.map_nil, fieldNameOf_eq hF hc.1 (K.clears_cons hc.2).1]
    have hs : (match Prim.fieldNameOf v n with | some (r, f) => K.tellsOf r f | none => true) = true := hs
    revert hs
    cases Prim.fieldNameOf v n with
    | none => exact fun _ => .fail
    | some p =>
      intro hs
      obtain ⟨r, f⟩ := p
      simp only [Option.map_some, h.field r f hR (hF.tellsOf hs), h.plain r Prim.askedBy hR]
      generalize M.field σ r f = u, M.field σ r Prim.askedBy = w
      cases u with
      | absent => cases w <;> first
        | exact .fail
        | exact askedField_alike h hR _ f
      | sym s =>
        have := Alike.ok (F := F) (to := F.val) (a := (.sym s : Value M)) hR
        obtain ⟨⟨u, hu⟩, e⟩ := F.val_sym_lang s
        rw [e] at this ⊢
        cases u <;> first
          | (cases hu; done)
          | exact this
      | real x =>
        have := Alike.ok (F := F) (to := F.val) (a := (.real x : Value M)) hR
        obtain ⟨⟨u, hu⟩, e⟩ := F.val_real_thing x
        rw [e] at this ⊢
        cases u <;> first
          | (cases hu; done)
          | exact this
      | _ => exact .ok hR
  · exact .fail

theorem anyEmptyCell : CarriesIf (M := M) knowsCells Prim.anyEmptyCell := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.anyEmptyCell
  split
  · next r =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR, emptyCell_eq h hF hR hs]
    cases Prim.emptyCell σ (M.elems σ r) with
    | none => exact .fail
    | some c => exact .ok hR
  · exact .fail

/-- Lowering turns these into calls, so none of them runs. -/
theorem lowered : Follows (M := M) Prim.lowered := fun _ _ _ _ _ _ _ => .fail

/-- Nobody has written these yet. -/
theorem notYet {name : Name} : Follows (M := M) (Prim.notYet name) := fun _ _ _ _ _ _ _ => .fail

/-- What the implementation is asked for by the name of the primitive. -/
theorem asked {name : Name} : CarriesIf (M := M) hasClearRecords (Prim.asked name) := by
  intro F K R h hF E σ τ hR args hc hs
  have is (E : Env M) (args : List (Value M)) (ρ : M.Store) : Prim.asked name E args ρ = ofAnswer (.fail (.unsupported name) ρ) ρ (M.implementation name args ρ) := by
    unfold Prim.asked ofAnswer
    rcases M.implementation name args ρ with _ | _ | ⟨_, _⟩ <;> rfl
  rw [is, is]
  exact ofAnswer_alike hR (h.implementation name args hR (hF.of_clears hc) fun v hv => clearRecord_sound hF (List.all_eq_true.1 hs v hv)) .fail

/-- The name of the time zone of the environment: that of UTC when the implementation has no other. -/
theorem timeZoneName : Follows (M := M) Prim.timeZoneName := by
  intro F R h E σ τ hR args hk
  cases args with
  | nil =>
    have is (E : Env M) (ρ : M.Store) : Prim.timeZoneName E [] ρ = ofAnswer (.ok (.str (M.strLit M.utcName)) ρ) ρ (M.implementation n%"timeZoneName" [] ρ) := by
      unfold Prim.timeZoneName ofAnswer
      simp only
      rcases M.implementation n%"timeZoneName" [] ρ with _ | _ | ⟨_, _⟩ <;> rfl
    rw [List.map_nil, is, is]
    exact ofAnswer_alike hR (h.implementation _ [] hR (fun _ hv => by cases hv) fun _ hv => by cases hv) (.ok hR)
  | cons v vs => exact .fail

end Prims

end Facts
