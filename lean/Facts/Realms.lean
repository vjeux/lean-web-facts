import Facts.Evaluate

/-!
# The intrinsic objects of a realm

CreateIntrinsics (§9.3.2) is one step of the machine, and it makes a thousand objects from the tables of a program. `Knowledge.createIntrinsics` does it where some values are not
known. It refuses where the key of a property is an unknown, and where a new Symbol would be the one that stands for an unknown (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-! ## Tables of values -/

section
variable {α β : Type} (g : α → β)

/-- Entries with each value replaced. -/
def eachValue (es : List (Name × α)) : List (Name × β) := es.map fun p => (p.1, g p.2)

theorem find?_mapWith (x : Name) : ∀ m : NameMap α, (m.mapWith fun _ => g).find? x = (m.find? x).map g
  | .leaf => rfl
  | .node k v l r => by
    simp only [NameMap.mapWith, NameMap.find?]
    cases Nat.beq x k with
    | true => rfl
    | false => cases Nat.ble x k with
      | true => exact find?_mapWith x l
      | false => exact find?_mapWith x r

theorem merge_map : ∀ (n : Nat) (xs ys : List (Name × α)), NameMap.merge n (eachValue g xs) (eachValue g ys) = eachValue g (NameMap.merge n xs ys)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, [] => rfl
  | n + 1, (j, v) :: xs, (k, w) :: ys => by
    have h₁ := merge_map n xs ((k, w) :: ys)
    have h₂ := merge_map n ((j, v) :: xs) ys
    simp only [eachValue, List.map_cons, NameMap.merge] at h₁ h₂ ⊢
    cases Nat.blt j k with
    | true => simp only [h₁, List.map_cons]
    | false => cases Nat.beq j k with
      | true => simp only [h₂]
      | false => simp only [h₂, List.map_cons]

theorem mergePairs_map (n : Nat) : ∀ ls : List (List (Name × α)), NameMap.mergePairs n (ls.map (eachValue g)) = (NameMap.mergePairs n ls).map (eachValue g)
  | [] => rfl
  | [_] => rfl
  | xs :: ys :: ls => by simp only [List.map_cons, NameMap.mergePairs, merge_map, mergePairs_map n ls]

theorem mergeAll_map (n : Nat) : ∀ (rounds : Nat) (ls : List (List (Name × α))), NameMap.mergeAll n rounds (ls.map (eachValue g)) = eachValue g (NameMap.mergeAll n rounds ls)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [_] => rfl
  | rounds + 1, xs :: ys :: ls => by
    have := mergeAll_map n rounds (NameMap.mergePairs n (xs :: ys :: ls))
    rw [← mergePairs_map] at this
    exact this

theorem runsAfter_map : ∀ (es : List (Name × α)) (last : Name) (run : List (Name × α)),
    NameMap.runsAfter (eachValue g es) last (eachValue g run) = (NameMap.runsAfter es last run).map (eachValue g)
  | [], _, run => by simp only [eachValue, List.map_nil, NameMap.runsAfter, List.map_cons, List.map_reverse]
  | (k, v) :: es, last, run => by
    have h₁ := runsAfter_map es k ((k, v) :: run)
    have h₂ := runsAfter_map es k [(k, v)]
    simp only [eachValue, List.map_cons, List.map_nil, NameMap.runsAfter] at h₁ h₂ ⊢
    cases Nat.blt last k with
    | true => exact h₁
    | false => simp only [h₂, List.map_cons, ← List.map_reverse]; rfl

theorem sorted_map (es : List (Name × α)) : NameMap.sorted (eachValue g es) = eachValue g (NameMap.sorted es) := by
  cases es with
  | nil => rfl
  | cons p es =>
    obtain ⟨k, v⟩ := p
    have hr := runsAfter_map g es k [(k, v)]
    simp only [eachValue, List.map_cons, List.map_nil] at hr
    simp only [eachValue, List.map_cons, NameMap.sorted, hr, List.length_cons, List.length_map, ← List.map_reverse]
    cases (NameMap.runsAfter es k [(k, v)]).reverse with
    | nil => rfl
    | cons last runs =>
      simp only [List.map_cons, ← List.map_reverse, mergeAll_map]
      exact merge_map g _ _ _

theorem build_map : ∀ (fuel n : Nat) (es : List (Name × α)),
    NameMap.build fuel n (eachValue g es) = ((NameMap.build fuel n es).1.mapWith fun _ => g, eachValue g (NameMap.build fuel n es).2)
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | fuel + 1, n + 1, es => by
    simp only [NameMap.build, build_map fuel (n / 2) es]
    cases NameMap.build fuel (n / 2) es with
    | mk l rest => cases rest with
      | nil => rfl
      | cons p rest =>
        obtain ⟨k, v⟩ := p
        simp only [eachValue, List.map_cons]
        rw [show (rest.map fun p => (p.1, g p.2)) = eachValue g rest from rfl, build_map fuel (n - n / 2) rest]
        rfl

/-- What is looked up in a table of entries whose values are replaced is the value replaced. -/
theorem find?_ofEntries (es : List (Name × α)) (x : Name) : (NameMap.ofEntries (eachValue g es)).find? x = ((NameMap.ofEntries es).find? x).map g := by
  unfold NameMap.ofEntries NameMap.ofSorted
  rw [sorted_map, build_map, show (eachValue g (NameMap.sorted es)).length = (NameMap.sorted es).length from List.length_map _]
  exact find?_mapWith g x _

end

/-! ## Results one after the other -/

theorem bind_alike {α α' β β' : Type} {to : α → α'} {to' : β → β'} {f : α → M.Store → Res M β} {g : α' → M.Store → Res M β'} {x : Res M α} {y : Res M α'}
    (hx : Alike F R to x y) (hf : ∀ a {σ τ}, R σ τ → Alike F R to' (f a σ) (g (to a) τ)) : Alike F R to' (Realm.bind f x) (Realm.bind g y) := by
  cases hx with
  | ok hR => exact hf _ hR
  | fail => exact .fail

/-! ## Objects -/

theorem createObject_filled (h : Fills M F R) (hR : R σ τ) (fs : List (Name × Value M)) :
    (Prim.createObject (F.fields fs) τ).1 = F.addr (Prim.createObject fs σ).1 ∧ R (Prim.createObject fs σ).2 (Prim.createObject (F.fields fs) τ).2 := by
  have hr := h.alloc_ref n%"List" [] hR
  have hs := h.alloc n%"List" [] hR
  have fields : F.fields (fs ++ [(n%"PrivateElements", .list (M.alloc σ n%"List" []).1)]) =
      F.fields fs ++ [(n%"PrivateElements", .list (M.alloc τ n%"List" []).1)] := by
    rw [show (M.alloc τ n%"List" []).1 = F.addr (M.alloc σ n%"List" []).1 from hr]
    exact List.map_append
  have hr' := h.alloc_ref n%"Object" (fs ++ [(n%"PrivateElements", .list (M.alloc σ n%"List" []).1)]) hs
  have hs' := h.alloc n%"Object" (fs ++ [(n%"PrivateElements", .list (M.alloc σ n%"List" []).1)]) hs
  rw [fields] at hr' hs'
  exact ⟨hr', hs'⟩

theorem createObject_alone (h : Fills M F R) (hR : R σ τ) (fs : List (Name × Value M)) : F.fixed (Prim.createObject fs σ).1 = false := by
  show F.fixed (M.alloc (M.alloc σ n%"List" []).2 n%"Object" _).1 = false
  exact h.alloc_alone n%"Object" _ (h.alloc n%"List" [] hR)

theorem functionFields_eq (E : Env M) (realm : Ref) (proto : Value M) (extensible : Bool) (f : FunctionObject) :
    Realm.functionFields (F.env E) (F.addr realm) (F.val proto) extensible f = F.fields (Realm.functionFields E realm proto extensible f) := by
  unfold Realm.functionFields Realm.functionMethods
  cases f.constructor <;> simp only [Filling.fields, List.map_append, List.map_cons, List.map_nil, methodOf_val] <;> rfl

/-- A new function object, and the store after it. -/
theorem newFunction_filled (h : Fills M F R) (hR : R σ τ) (realm : Ref) (proto : Value M) (extensible : Bool) (f : FunctionObject) :
    (Realm.newFunction (F.env E) (F.addr realm) (F.val proto) extensible f τ).1 = F.addr (Realm.newFunction E realm proto extensible f σ).1 ∧
      R (Realm.newFunction E realm proto extensible f σ).2 (Realm.newFunction (F.env E) (F.addr realm) (F.val proto) extensible f τ).2 := by
  have ho := createObject_filled h hR (Realm.functionFields E realm proto extensible f)
  rw [← functionFields_eq] at ho
  refine ⟨ho.1, ?_⟩
  show R (M.setProps _ _ _) (M.setProps _ (Prim.createObject _ τ).1 _)
  rw [ho.1]
  refine h.setProps _ (Realm.functionProperties f) ho.2 (createObject_alone h hR _) fun p hp => ?_
  simp only [Realm.functionProperties, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

theorem methodsOf_eq (E : Env M) (kind : Name) : Realm.methodsOf (F.env E) kind = F.fields (Realm.methodsOf E kind) := by
  simp only [Realm.methodsOf, Filling.env]
  cases E.prog.objects.find? kind with
  | none => rfl
  | some ms => simp only [Filling.fields, List.map_map]; rfl

theorem newIntrinsic_filled (h : Fills M F R) (hR : R σ τ) (realm : Ref) (i : Intrinsic) :
    (Realm.newIntrinsic (F.env E) (F.addr realm) i τ).1 = F.addr (Realm.newIntrinsic E realm i σ).1 ∧
      R (Realm.newIntrinsic E realm i σ).2 (Realm.newIntrinsic (F.env E) (F.addr realm) i τ).2 := by
  unfold Realm.newIntrinsic
  cases i.kind with
  | ordinary => exact createObject_filled h hR [(n%"Prototype", .null), (n%"Extensible", .bool i.extensible)]
  | function f => exact newFunction_filled h hR realm .null i.extensible f
  | exotic kind =>
    have := createObject_filled h hR ([(n%"Prototype", .null), (n%"Extensible", .bool i.extensible)] ++ Realm.methodsOf E kind)
    rw [show F.fields ([(n%"Prototype", .null), (n%"Extensible", .bool i.extensible)] ++ Realm.methodsOf E kind) =
      [(n%"Prototype", .null), (n%"Extensible", .bool i.extensible)] ++ Realm.methodsOf (F.env E) kind by rw [methodsOf_eq]; exact List.map_append] at this
    exact this

theorem createObjects_filled (h : Fills M F R) (realm : Ref) : ∀ (is : List Intrinsic) (made : List (Name × Value M)) {σ τ : M.Store}, R σ τ →
    (Realm.createObjects (F.env E) (F.addr realm) is (F.fields made) τ).1 = F.fields (Realm.createObjects E realm is made σ).1 ∧
      R (Realm.createObjects E realm is made σ).2 (Realm.createObjects (F.env E) (F.addr realm) is (F.fields made) τ).2
  | [], made, _, _, hR => ⟨(List.map_reverse ..).symm, hR⟩
  | i :: is, made, σ, τ, hR => by
    have ho := newIntrinsic_filled (E := E) h hR realm i
    have := createObjects_filled h realm is ((i.id, .obj (Realm.newIntrinsic E realm i σ).1) :: made) ho.2
    rw [show F.fields ((i.id, .obj (Realm.newIntrinsic E realm i σ).1) :: made) = (i.id, .obj (Realm.newIntrinsic (F.env E) (F.addr realm) i τ).1) :: F.fields made by
      rw [ho.1]; rfl] at this
    exact this

/-! ## With unknowns -/

/-- The key and the attributes of a table entry, when the key is no unknown. -/
def Knowledge.tableEntry (K : Knowledge M.toSorts) (S : Realm.Making M) (k : PropKey) (p : Property M.toSorts) (σ : M.Store) : Res M (Key M.toSorts × Property M.toSorts) :=
  match K.clear (Prim.keyOf S.env σ k) with
  | true => Realm.property S k p σ
  | false => .fail unknownFault σ

/-- The property that a table entry describes (`Realm.tableProperty`). -/
def Knowledge.tableProperty (K : Knowledge M.toSorts) (S : Realm.Making M) (σ : M.Store) : PropertyDef → Res M (Key M.toSorts × Property M.toSorts)
  | .data k v w e c => Realm.bind (fun v => K.tableEntry S k (.data v w e c)) (Realm.language (Realm.tableValue S v σ))
  | .accessor k g s e c => Realm.bind (fun g σ => Realm.bind (fun s => K.tableEntry S k (.accessor g s e c)) (Realm.language (Realm.accessorValue S s σ)))
      (Realm.language (Realm.accessorValue S g σ))
  | .only .. => .fail (.stuck n%"property") σ

/-- The properties that table entries describe, after `made` (`Realm.tableProperties`). -/
def Knowledge.tableProperties (K : Knowledge M.toSorts) (S : Realm.Making M) : List PropertyDef → (made : List (Key M.toSorts × Property M.toSorts)) → M.Store →
    Res M (List (Key M.toSorts × Property M.toSorts))
  | [], made, σ => .ok made.reverse σ
  | p :: ps, made, σ => match p.under M.has with
    | some p => Realm.bind (fun q => K.tableProperties S ps (q :: made)) (K.tableProperty S σ p)
    | none => K.tableProperties S ps made σ

mutual
/-- The value of an internal slot (`Realm.slotValue`), but no Symbol that is the one of an unknown. -/
def Knowledge.slotValue (K : Knowledge M.toSorts) (S : Realm.Making M) : SlotValue → M.Store → Res M (Value M)
  | .lit l, σ => Realm.tableLiteral S l σ
  | .list vs, σ => Realm.bind Prim.newList (K.slotValues S vs σ)
  | .record fs vs, σ => makeRecord n%"Record" fs (K.slotValues S vs σ)
  | .newSymbol description, σ => K.only (Prim.newSymbol S.env [.str (M.strLit description)] σ)
  | .implementation name, σ => match M.implementation name [] σ with
    | some (.ok (v, σ)) => .ok v σ
    | _ => makeRecord n%"Record" [Prim.askedBy] (.ok [.enum name] σ)
/-- The values of some slots. -/
def Knowledge.slotValues (K : Knowledge M.toSorts) (S : Realm.Making M) : List SlotValue → M.Store → Res M (List (Value M))
  | [], σ => .ok [] σ
  | v :: vs, σ => Realm.bind (fun v σ => Realm.bind (fun vs => .ok (v :: vs)) (K.slotValues S vs σ)) (K.slotValue S v σ)
end

/-- The values of internal slots, after `made` (`Realm.tableSlots`). -/
def Knowledge.tableSlots (K : Knowledge M.toSorts) (S : Realm.Making M) : List (Name × SlotValue) → (made : List (Name × Value M)) → M.Store → Res M (List (Name × Value M))
  | [], made, σ => .ok made.reverse σ
  | (f, v) :: rest, made, σ => Realm.bind (fun v => K.tableSlots S rest ((f, v) :: made)) (K.slotValue S v σ)

/-- Gives the object at `o` the slots and the properties of its entry (`Realm.fill`). -/
def Knowledge.fill (K : Knowledge M.toSorts) (S : Realm.Making M) (i : Intrinsic) (o : Ref) (σ : M.Store) : Res M Unit :=
  Realm.bind (fun slots σ => Realm.bind (fun ps σ => .ok () (M.setProps (M.setFields σ o slots) o ps)) (K.tableProperties S i.properties [] σ))
    (Realm.bind (K.tableSlots S i.slots) (Realm.prototypeSlot S i.prototype σ))

/-- `fill` for each entry (`Realm.fillAll`). -/
def Knowledge.fillAll (K : Knowledge M.toSorts) (S : Realm.Making M) : List Intrinsic → M.Store → Res M Unit
  | [], σ => .ok () σ
  | i :: rest, σ => match S.objects.find? i.id with
    | some (.obj o) => Realm.bind (fun _ => K.fillAll S rest) (K.fill S i o σ)
    | v => .fail (K.reason v.toList (.stuck i.id)) σ

/-- Creates the intrinsic objects of a realm, where some values are not known (`Act.createIntrinsics`). It changes many cells, so each has to be alone at its address, and the store says
everything of its fields. -/
def Knowledge.createIntrinsics (K : Knowledge M.toSorts) (E : Env M) (vs : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match K.fixesNone && K.secret.isNone, vs with
  | false, _ => .fail unknownFault σ
  | true, [.record realm] => match M.field σ realm n%"Intrinsics" with
    | .record is => match Realm.createObjects E realm E.prog.intrinsics [] σ with
      | (made, σ) => match K.fillAll ⟨E, realm, .ofEntries made, (NameMap.ofEntries made).find? n%"Function.prototype"⟩ E.prog.intrinsics (M.setFields σ is made) with
        | .ok _ σ => .ok σ cx
        | .fail why σ => .fail why σ
    | v => .fail (K.reason [v] (.stuck n%"argument types")) σ
  | true, vs => .fail (K.reason vs (.stuck n%"argument types")) σ

/-! ## They go alike -/

/-- What the properties of the intrinsics are made with, with the unknowns filled in. -/
structure MakingFilled (F : Filling M.toSorts) (S T : Realm.Making M) : Prop where
  env : T.env = F.env S.env
  realm : T.realm = F.addr S.realm
  objects : ∀ x, T.objects.find? x = (S.objects.find? x).map F.val
  functionPrototype : T.functionPrototype = S.functionPrototype.map F.val

variable {S T : Realm.Making M}

theorem reference_alike (hS : MakingFilled F S T) (hR : R σ τ) (x : Name) : Alike F R F.val (Realm.reference S x σ) (Realm.reference T x τ) := by
  unfold Realm.reference
  rw [hS.objects]
  cases S.objects.find? x with
  | none => exact .fail
  | some v => exact .ok hR

/-- Where every field is said, so is every literal. -/
theorem literal_said (ha : K.secret.isNone = true) (E : Env M) (σ : M.Store) (l : Lit) : K.literal E σ l = Prim.literal E σ l := by
  have each (f : Name) : K.tellsEach f = true := by unfold Knowledge.tellsEach; rw [ha]; rfl
  unfold Knowledge.literal Knowledge.saysLiteral
  cases l <;> simp only [each]

theorem tableLiteral_alike (h : Fills M F R) (hF : F.Knows K) (ha : K.secret.isNone = true) (hS : MakingFilled F S T) (hR : R σ τ) (l : Lit) :
    Alike F R F.val (Realm.tableLiteral S l σ) (Realm.tableLiteral T l τ) := by
  have other := readLiteral_alike (E := S.env) h hF hR l
  rw [← hS.env, literal_said ha] at other
  cases l with
  | intrinsic x => exact reference_alike hS hR x
  | _ => exact other

theorem tableValue_alike (h : Fills M F R) (hF : F.Knows K) (ha : K.secret.isNone = true) (hS : MakingFilled F S T) (hR : R σ τ) (v : PropValue) :
    Alike F R F.val (Realm.tableValue S v σ) (Realm.tableValue T v τ) := by
  cases v with
  | lit l => exact tableLiteral_alike h hF ha hS hR l
  | globalThis => exact .fail
  | function f =>
    simp only [Realm.tableValue, hS.functionPrototype, hS.env, hS.realm]
    cases S.functionPrototype with
    | none => exact .fail
    | some proto =>
      obtain ⟨ho, hs⟩ := newFunction_filled (E := S.env) h hR S.realm proto true f
      have := Alike.ok (F := F) (to := F.val) (a := (.obj (Realm.newFunction S.env S.realm proto true f σ).1 : Value M)) hs
      rw [Filling.val, ← ho] at this
      exact this

theorem accessorValue_alike (h : Fills M F R) (hF : F.Knows K) (ha : K.secret.isNone = true) (hS : MakingFilled F S T) (hR : R σ τ) (v : Option PropValue) :
    Alike F R F.val (Realm.accessorValue S v σ) (Realm.accessorValue T v τ) := by
  cases v with
  | none => exact .ok hR
  | some v => exact tableValue_alike h hF ha hS hR v

theorem language_alike {x y : Res M (Value M)} (hx : Alike F R F.val x y) : Alike F R F.lang (Realm.language x) (Realm.language y) := by
  refine bind_alike hx fun v σ τ hR => ?_
  cases hv : v.language? with
  | none => exact .fail
  | some w => rw [F.language? hv]; exact .ok hR

/-- A property with its key, the unknowns filled in. -/
def Filling.entry (F : Filling M.toSorts) (p : Key M.toSorts × Property M.toSorts) : Key M.toSorts × Property M.toSorts := (F.key p.1, F.property p.2)

theorem tableEntry_alike (h : Fills M F R) (hF : F.Knows K) (ha : K.secret.isNone = true) (hS : MakingFilled F S T) (hR : R σ τ) (k : PropKey) (p : Property M.toSorts) :
    Alike F R F.entry (K.tableEntry S k p σ) (Realm.property T k (F.property p) τ) := by
  have hk : Prim.keyOf T.env τ k = F.val (Prim.keyOf S.env σ k) := by
    rw [hS.env]
    cases k with
    | string s => rfl
    | symbol x => exact h.field _ x hR (hF.tellsEach (by unfold Knowledge.tellsEach; rw [ha]; rfl) _)
  unfold Knowledge.tableEntry
  split
  · next hc =>
    unfold Realm.property
    rw [hk, hF.key? hc]
    cases (Prim.keyOf S.env σ k).key? with
    | none => exact .fail
    | some key => exact Alike.ok (to := F.entry) (a := (key, p)) hR
  · next hn => exact .fail fun both => by rw [hF.both both, clear_none] at hn; cases hn

theorem tableProperty_alike (h : Fills M F R) (hF : F.Knows K) (ha : K.secret.isNone = true) (hS : MakingFilled F S T) (hR : R σ τ) (p : PropertyDef) :
    Alike F R F.entry (K.tableProperty S σ p) (Realm.tableProperty T τ p) := by
  cases p with
  | data k v w e c =>
    exact bind_alike (language_alike (tableValue_alike h hF ha hS hR v)) fun v _ _ hR => tableEntry_alike h hF ha hS hR k (.data v w e c)
  | accessor k g s e c =>
    exact bind_alike (language_alike (accessorValue_alike h hF ha hS hR g)) fun g _ _ hR =>
      bind_alike (language_alike (accessorValue_alike h hF ha hS hR s)) fun s _ _ hR => tableEntry_alike h hF ha hS hR k (.accessor g s e c)
  | only x b p => exact .fail

theorem tableProperties_alike (h : Fills M F R) (hF : F.Knows K) (ha : K.secret.isNone = true) (hS : MakingFilled F S T) : ∀ (ps : List PropertyDef) (made : List (Key M.toSorts × Property M.toSorts))
    {σ τ : M.Store}, R σ τ → Alike F R (List.map F.entry) (K.tableProperties S ps made σ) (Realm.tableProperties T ps (made.map F.entry) τ)
  | [], made, _, _, hR => by
    unfold Knowledge.tableProperties Realm.tableProperties
    rw [← List.map_reverse]
    exact .ok hR
  | p :: ps, made, _, _, hR => by
    unfold Knowledge.tableProperties Realm.tableProperties
    cases p.under M.has with
    | none => exact tableProperties_alike h hF ha hS ps made hR
    | some p => exact bind_alike (tableProperty_alike h hF ha hS hR p) fun q _ _ hR => tableProperties_alike h hF ha hS ps (q :: made) hR

theorem newSymbol_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (description : Utf16) :
    Alike F R F.val (K.only (Prim.newSymbol E [.str (M.strLit description)] σ)) (Prim.newSymbol (F.env E) [.str (M.strLit description)] τ) := by
  have hr := h.alloc_ref n%"Symbol" [(n%"Description", .str (M.strLit description))] hR
  have hs := h.alloc n%"Symbol" [(n%"Description", .str (M.strLit description))] hR
  show Alike F R F.val (match K.shape (M.alloc σ n%"Symbol" _).1 with | none => .ok (.sym (M.alloc σ n%"Symbol" _).1) (M.alloc σ n%"Symbol" _).2 | some _ => .fail unknownFault _)
    (.ok (.sym (M.alloc τ n%"Symbol" _).1) (M.alloc τ n%"Symbol" _).2)
  split
  · next hk =>
    have := Alike.ok (F := F) (to := F.val) (a := (.sym (M.alloc σ n%"Symbol" [(n%"Description", .str (M.strLit description))]).1 : Value M)) hs
    rw [hF.sym hk, ← hr] at this
    exact this
  · next hn => exact .fail fun both => by rw [hF.both both] at hn; cases hn

mutual
theorem slotValue_alike (h : Fills M F R) (hF : F.Knows K) (ha : K.secret.isNone = true) (hS : MakingFilled F S T) : ∀ (v : SlotValue) {σ τ : M.Store}, R σ τ →
    Alike F R F.val (K.slotValue S v σ) (Realm.slotValue T v τ)
  | .lit l, _, _, hR => by simp only [Knowledge.slotValue, Realm.slotValue]; exact tableLiteral_alike h hF ha hS hR l
  | .list vs, _, _, hR => by
    simp only [Knowledge.slotValue, Realm.slotValue]
    exact bind_alike (slotValues_alike h hF ha hS vs hR) fun vs _ _ hR => newList_alike h hR vs
  | .record fs vs, _, _, hR => by simp only [Knowledge.slotValue, Realm.slotValue]; exact makeRecord_alike h _ fs (slotValues_alike h hF ha hS vs hR)
  | .newSymbol d, _, _, hR => by simp only [Knowledge.slotValue, Realm.slotValue, hS.env]; exact newSymbol_alike h hF hR d
  | .implementation name, σ, τ, hR => by
    have ha : AnswerFilled F R (M.implementation name [] σ) (M.implementation name [] τ) := h.implementation name [] hR (fun _ hv => by cases hv) fun _ hv => by cases hv
    simp only [Knowledge.slotValue, Realm.slotValue]
    revert ha
    generalize M.implementation name [] σ = x, M.implementation name [] τ = y
    intro ha
    cases ha with
    | ok hR => exact .ok hR
    | none | error => exact makeRecord_alike h _ [Prim.askedBy] (Alike.ok (to := List.map F.val) (a := [.enum name]) hR)
theorem slotValues_alike (h : Fills M F R) (hF : F.Knows K) (ha : K.secret.isNone = true) (hS : MakingFilled F S T) : ∀ (vs : List SlotValue) {σ τ : M.Store}, R σ τ →
    Alike F R (List.map F.val) (K.slotValues S vs σ) (Realm.slotValues T vs τ)
  | [], _, _, hR => by simp only [Knowledge.slotValues, Realm.slotValues]; exact Alike.ok (a := []) hR
  | v :: vs, _, _, hR => by
    simp only [Knowledge.slotValues, Realm.slotValues]
    exact bind_alike (slotValue_alike h hF ha hS v hR) fun v _ _ hR => bind_alike (slotValues_alike h hF ha hS vs hR) fun vs _ _ hR => Alike.ok (a := v :: vs) hR
end

theorem tableSlots_alike (h : Fills M F R) (hF : F.Knows K) (ha : K.secret.isNone = true) (hS : MakingFilled F S T) : ∀ (slots : List (Name × SlotValue)) (made : List (Name × Value M)) {σ τ : M.Store}, R σ τ →
    Alike F R F.fields (K.tableSlots S slots made σ) (Realm.tableSlots T slots (F.fields made) τ)
  | [], made, _, _, hR => by
    unfold Knowledge.tableSlots Realm.tableSlots
    rw [show (F.fields made).reverse = F.fields made.reverse from (List.map_reverse ..).symm]
    exact .ok hR
  | (f, v) :: rest, made, _, _, hR => by
    unfold Knowledge.tableSlots Realm.tableSlots
    exact bind_alike (slotValue_alike h hF ha hS v hR) fun v _ _ hR => tableSlots_alike h hF ha hS rest ((f, v) :: made) hR

theorem prototypeSlot_alike (hS : MakingFilled F S T) (hR : R σ τ) (p : Option Name) : Alike F R F.fields (Realm.prototypeSlot S p σ) (Realm.prototypeSlot T p τ) := by
  cases p with
  | none => exact Alike.ok (a := []) hR
  | some x => exact bind_alike (reference_alike hS hR x) fun v _ _ hR => Alike.ok (to := F.fields) (a := [(n%"Prototype", v)]) hR

theorem sharesKey_none (alone : ∀ r, F.fixed r = false) (k : Key M.toSorts) : F.sharesKey k = false := by
  cases k with
  | str => rfl
  | sym r => exact F.shared_of_fixed (alone r)

theorem fill_alike (h : Fills M F R) (hF : F.Knows K) (ha : K.secret.isNone = true) (alone : ∀ r, F.fixed r = false) (hS : MakingFilled F S T) (hR : R σ τ) (i : Intrinsic) (o : Ref) :
    Alike F R id (K.fill S i o σ) (Realm.fill T i (F.addr o) τ) :=
  bind_alike (bind_alike (prototypeSlot_alike hS hR i.prototype) fun made _ _ hR => tableSlots_alike h hF ha hS i.slots made hR) fun slots _ _ hR =>
    bind_alike (tableProperties_alike h hF ha hS i.properties [] hR) fun ps _ _ hR => Alike.ok (to := id) (a := ()) (h.setProps o ps (h.setFields o slots hR (alone o)) (alone o) fun p _ => sharesKey_none alone p.1)

theorem fillAll_alike (h : Fills M F R) (hF : F.Knows K) (ha : K.secret.isNone = true) (alone : ∀ r, F.fixed r = false) (hS : MakingFilled F S T) : ∀ (is : List Intrinsic) {σ τ : M.Store}, R σ τ →
    Alike F R id (K.fillAll S is σ) (Realm.fillAll T is τ)
  | [], _, _, hR => Alike.ok (to := id) (a := ()) hR
  | i :: is, _, _, hR => by
    unfold Knowledge.fillAll Realm.fillAll
    rw [hS.objects]
    cases S.objects.find? i.id with
    | none => exact .fail
    | some v => cases v with
      | obj o => exact bind_alike (fill_alike h hF ha alone hS hR i o) fun _ _ _ hR => fillAll_alike h hF ha alone hS is hR
      | _ => exact .fail

/-- What an action does that ends as a computation without a value does. -/
theorem ends_alike (cx : List Ref) {x y : Res M Unit} : Alike F R id x y →
    AlikeA F R (match x with | .ok _ σ => .ok σ cx | .fail why σ => .fail why σ) (match y with | .ok _ τ => .ok τ (cx.map F.addr) | .fail why τ => .fail why τ) := by
  intro h
  cases h with
  | ok hR => exact .ok hR
  | fail => exact .fail

/-- spec 020 FR8: the intrinsic objects are created with unknowns as with any values in their place. -/
theorem createIntrinsics_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (vs : List (Value M)) (cx : List Ref) :
    AlikeA F R (K.createIntrinsics E vs σ cx) (Act.createIntrinsics (F.env E) (vs.map F.val) τ (cx.map F.addr)) := by
  unfold Knowledge.createIntrinsics
  split
  · next hn => exact .fail fun both => by rw [hF.both both] at hn; cases hn
  · next realm hs =>
    obtain ⟨hs, ha⟩ := Bool.and_eq_true_iff.1 hs
    have alone := hF.mayAll hs
    split
    · next is hi =>
      simp only [notSecret, List.map_cons, List.map_nil, Filling.val, Act.createIntrinsics, h.said realm _ hR, hi, Realm.createIntrinsics]
      have hc : (Realm.createObjects (F.env E) (F.addr realm) (F.env E).prog.intrinsics [] τ).1 = F.fields (Realm.createObjects E realm E.prog.intrinsics [] σ).1 ∧
          R (Realm.createObjects E realm E.prog.intrinsics [] σ).2 (Realm.createObjects (F.env E) (F.addr realm) (F.env E).prog.intrinsics [] τ).2 :=
        createObjects_filled h realm E.prog.intrinsics [] hR
      revert hc
      generalize Realm.createObjects E realm E.prog.intrinsics [] σ = x
      generalize Realm.createObjects (F.env E) (F.addr realm) (F.env E).prog.intrinsics [] τ = y
      obtain ⟨made, σ⟩ := x
      obtain ⟨made', τ⟩ := y
      rintro ⟨hm, hs⟩
      simp only at hm hs ⊢
      subst hm
      have hf := find?_ofEntries F.val made
      refine ends_alike cx (fillAll_alike h hF ha alone ?_ E.prog.intrinsics (h.setFields is made hs (alone is)))
      exact ⟨rfl, rfl, hf, hf _⟩
    · exact .fail
  · exact .fail

end Facts
