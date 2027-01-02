import Facts.Step
import Web.Idl.Bindings

/-!
# What the steps of Web IDL and DOM ask of the host, with unknowns

A page of lean-web has operations on the store that no text gives steps for (`Web.Bindings.bindings`): the interface with a name, the type that some words say, the steps of a
method. Here is what runs in the place of each of them when some values are not known: the operation itself, after a check. The check says no where the answer depends on an
unknown or on where the cells are, and where the Records of what is declared are not in the store yet. Then `bindings_go` says that the real operation does the same with any
values in the place of the unknowns, wherever its cells are (spec 020 FR8, spec 025 FR2).
-/

namespace Facts

open Ecma Ecma.Machine
open Web.Bindings (Source Declared Make)

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## What makes Records -/

/-- What `x` makes in a store, `y` makes in one that has its unknowns filled in, and the two stores after it go together. -/
structure MakesAlike {α β : Type} (R : M.Store → M.Store → Prop) (to : α → β) (x : Make M α) (y : Make M β) : Prop where
  made : ∀ {σ τ : M.Store}, R σ τ → (y τ).1 = to (x σ).1 ∧ R (x σ).2 (y τ).2

namespace MakesAlike

variable {α β γ δ : Type} {to : α → β} {to' : γ → δ}

theorem pure (a : α) : MakesAlike (M := M) R to (Pure.pure a) (Pure.pure (to a)) := ⟨fun hR => ⟨rfl, hR⟩⟩

theorem bind {x : Make M α} {y : Make M β} {f : α → Make M γ} {g : β → Make M δ} (hx : MakesAlike R to x y) (hf : ∀ a, MakesAlike R to' (f a) (g (to a))) :
    MakesAlike R to' (x >>= f) (y >>= g) where
  made {σ τ} hR := by
    obtain ⟨h₁, h₂⟩ := hx.made hR
    have h₃ := (hf (x σ).1).made h₂
    show (g (y τ).1 (y τ).2).1 = to' (f (x σ).1 (x σ).2).1 ∧ R (f (x σ).1 (x σ).2).2 (g (y τ).1 (y τ).2).2
    rw [h₁]; exact h₃

end MakesAlike

/-- What makes something in a store, or refuses to. -/
abbrev Try (M : Model) (α : Type) : Type := StateT M.Store Option α

/-- What never refuses. -/
def tried {α : Type} (x : Make M α) : Try M α := fun σ => some (x σ)

/-- What `x` makes in a store, when it doesn't refuse, `y` makes in one that has its unknowns filled in, and the two stores after it go together. -/
structure TriesAlike {α β : Type} (R : M.Store → M.Store → Prop) (to : α → β) (x : Try M α) (y : Make M β) : Prop where
  made : ∀ {σ τ σ' : M.Store} {a : α}, R σ τ → x σ = some (a, σ') → (y τ).1 = to a ∧ R σ' (y τ).2

namespace TriesAlike

variable {α β γ δ : Type} {to : α → β} {to' : γ → δ}

theorem pure (a : α) : TriesAlike (M := M) R to (Pure.pure a) (Pure.pure (to a)) := ⟨fun hR hx => by cases hx; exact ⟨rfl, hR⟩⟩

theorem bind {x : Try M α} {y : Make M β} {f : α → Try M γ} {g : β → Make M δ} (hx : TriesAlike R to x y) (hf : ∀ a, TriesAlike R to' (f a) (g (to a))) :
    TriesAlike R to' (x >>= f) (y >>= g) where
  made {σ τ σ' c} hR he := by
    have he : (x σ).bind (fun p => f p.1 p.2) = some (c, σ') := he
    obtain ⟨⟨a, σ₁⟩, ha, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨h₁, h₂⟩ := hx.made hR ha
    have h₃ := (hf a).made h₂ he
    show (g (y τ).1 (y τ).2).1 = to' c ∧ R σ' (g (y τ).1 (y τ).2).2
    rw [h₁]; exact h₃

end TriesAlike

theorem MakesAlike.tried {α β : Type} {to : α → β} {x : Make M α} {y : Make M β} (hx : MakesAlike R to x y) : TriesAlike R to (Facts.tried x) y :=
  ⟨fun hR he => by have := hx.made hR; rw [Option.some.inj he] at this; exact this⟩

section
variable (h : Fills M F R)
include h

theorem record_makes (fs : List (Name × Value M)) : MakesAlike R F.val (Web.Bindings.record fs) (Web.Bindings.record (F.fields fs)) where
  made {σ τ} hR := by
    show Val.record (M.alloc τ n%"Record" (F.fields fs)).1 = F.val (.record (M.alloc σ n%"Record" fs).1) ∧ R (M.alloc σ n%"Record" fs).2 (M.alloc τ n%"Record" (F.fields fs)).2
    exact ⟨congrArg Val.record (h.alloc_ref _ fs hR), h.alloc _ fs hR⟩

theorem list_makes (vs : List (Value M)) : MakesAlike R F.val (Web.Bindings.list vs) (Web.Bindings.list (vs.map F.val)) where
  made {σ τ} hR := by
    show Val.list (M.alloc τ n%"List" []).1 = F.val (.list (M.alloc σ n%"List" []).1) ∧
      R (M.setElems (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 vs) (M.setElems (M.alloc τ n%"List" []).2 (M.alloc τ n%"List" []).1 (vs.map F.val))
    have hr : (M.alloc τ n%"List" []).1 = F.addr (M.alloc σ n%"List" []).1 := h.alloc_ref n%"List" [] hR
    rw [hr]
    exact ⟨rfl, h.setElems _ vs (h.alloc n%"List" [] hR) (h.alloc_alone n%"List" [] hR)⟩

/-- A new List of values that have no unknowns and no addresses in them. -/
theorem list_makes' {vs : List (Value M)} (hv : vs.map F.val = vs) : MakesAlike R F.val (Web.Bindings.list vs) (Web.Bindings.list vs) := by
  have := list_makes h vs
  rwa [hv] at this

end

/-! ## The Record of a type -/

/-- The type of an interface or a dictionary, from the [[construct]] of its Record (`Web.Bindings.plain`). -/
def typeByConstruct (name : Web.Idl.Text) (r : Ref) (construct : Value M) : Make M (Value M) := fun σ => match construct with
  | .enum n%"interface" => Web.Bindings.record [(n%"kind", .enum n%"interface type"), (n%"interface", .record r)] σ
  | .enum n%"dictionary" => Web.Bindings.record [(n%"kind", .enum n%"dictionary type"), (n%"dictionary", .record r)] σ
  | _ => Web.Bindings.record [(n%"kind", .enum n%"type that is not declared"), (n%"name", Web.Bindings.str name)] σ

theorem typeByConstruct_makes (h : Fills M F R) (name : Web.Idl.Text) (r : Ref) {v : Value M} (seen : F.hides v = false) :
    MakesAlike R F.val (typeByConstruct name r v) (typeByConstruct name (F.addr r) (F.val v)) where
  made {σ τ} hR := by
    have hv : typeByConstruct name (F.addr r) (F.val v) τ = typeByConstruct name (F.addr r) v τ := by by_kind v seen
    rw [hv]
    unfold typeByConstruct
    split
    · exact (record_makes h [(_, .enum _), (_, .record r)]).made hR
    · exact (record_makes h [(_, .enum _), (_, .record r)]).made hR
    · exact (record_makes h [(_, .enum _), (_, .str _)]).made hR

/-- The type that a name stands for, when `r` is the Record of what has the name (`Web.Bindings.plain`). -/
def typeNamed (name : Web.Idl.Text) (r : Ref) : Make M (Value M) := fun σ => match M.field σ r n%"type" with
  | .record type => (.record type, σ)
  | _ => typeByConstruct name r (M.field σ r n%"construct") σ

/-- The same, when it isn't hidden what has the name. -/
def Knowledge.typeNamed (K : Knowledge M.toSorts) (name : Web.Idl.Text) (r : Ref) : Try M (Value M) := fun σ =>
  match K.isHidden (M.field σ r n%"type") || K.isHidden (M.field σ r n%"construct") with
  | true => none
  | false => some (Facts.typeNamed name r σ)

theorem typeNamed_makes (h : Fills M F R) (hF : F.Knows K) (name : Web.Idl.Text) (r : Ref) : TriesAlike R F.val (K.typeNamed name r) (typeNamed name (F.addr r)) where
  made {σ τ σ' a} hR he := by
    unfold Knowledge.typeNamed at he
    split at he
    · cases he
    next seen =>
    obtain ⟨h₁, h₂⟩ := Bool.or_eq_false_iff.1 seen
    suffices made : (typeNamed name (F.addr r) τ).1 = F.val (Facts.typeNamed name r σ).1 ∧ R (Facts.typeNamed name r σ).2 (typeNamed name (F.addr r) τ).2 by
      rw [Option.some.inj he] at made; exact made
    have other := (typeByConstruct_makes h name r (hF.hides h₂)).made hR
    unfold typeNamed
    rw [h.plain r _ hR, h.plain r _ hR]
    revert other h₁
    generalize M.field σ r n%"type" = v
    intro h₁ other
    cases v with
    | record type => exact ⟨rfl, hR⟩
    | sym s =>
      obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang s
      rw [e]
      cases w <;> first
        | (cases hw; done)
        | exact other
    | real x => rcases hF.real_cases h₁ with e | ⟨_, e⟩ <;> rw [e] <;> exact other
    | _ => exact other

theorem recordOf_makes (h : Fills M F R) (D : Declared) (all : Ref) (name : Web.Idl.Text) :
    MakesAlike R (Option.map F.val) (Web.Bindings.recordOf D all name) (Web.Bindings.recordOf D (F.addr all) name) where
  made {σ τ} hR := by
    refine ⟨?_, hR⟩
    show (D.place name).bind (M.elem τ (F.addr all)) = ((D.place name).bind (M.elem σ all)).map F.val
    cases D.place name with
    | none => rfl
    | some i => exact h.elem all i hR

mutual
/-- The Record of a type (`Web.Bindings.typeRecord`), when nothing is hidden that it is made from. -/
def Knowledge.typeRecord (K : Knowledge M.toSorts) (D : Declared) (all : Ref) : (fuel : Nat) → Web.Idl.Ty → Try M (Value M)
  | 0, _ => tried (Web.Bindings.record [(n%"kind", .enum n%"typedef of itself")])
  | fuel + 1, type => match Web.Bindings.typeRecord.typedefOf D type with
    | some meant => K.typeRecord D all fuel meant
    | none => do
      let own ← K.plain D all fuel type
      match Web.Bindings.typeOnes type.annotations with
      | [] => return own
      | some_ => tried do
        Web.Bindings.record [(n%"kind", .enum n%"annotated type"), (n%"annotations", ← Web.Bindings.list (some_.map fun one => Web.Bindings.str one.name)), (n%"inner type", own)]
/-- The same of one that is no typedef, without its own extended attributes (`Web.Bindings.plain`). -/
def Knowledge.plain (K : Knowledge M.toSorts) (D : Declared) (all : Ref) : (fuel : Nat) → Web.Idl.Ty → Try M (Value M)
  | 0, _ => tried (Web.Bindings.record [(n%"kind", .enum n%"typedef of itself")])
  | fuel + 1, type => match type with
    | .plain words _ => tried <|
      if words.among Web.Idl.typedArrayTypes then Web.Bindings.record [(n%"kind", .enum n%"typed array type"), (n%"name", Web.Bindings.str words)]
      else Web.Bindings.record [(n%"kind", Web.Bindings.enum words), (n%"name", Web.Bindings.str words)]
    | .nullable inner a => do
      let inner ← K.typeRecord D all fuel (inner.annotated (Web.Bindings.typeOnes a))
      tried (Web.Bindings.record [(n%"kind", .enum n%"nullable type"), (n%"inner type", inner)])
    | .union members a => do
      let members ← K.typeRecords D all fuel (members.map (·.annotated (Web.Bindings.typeOnes a)))
      tried do Web.Bindings.record [(n%"kind", .enum n%"union type"), (n%"member types", ← Web.Bindings.list members)]
    | .generic word arguments _ => match arguments, Web.Bindings.kindOfGeneric word with
      | [key, value], _ => do
        let key ← K.typeRecord D all fuel key
        let value ← K.typeRecord D all fuel value
        tried (Web.Bindings.record [(n%"kind", .enum n%"record type"), (n%"key type", key), (n%"value type", value)])
      | [one], some kind => do
        let one ← K.typeRecord D all fuel one
        tried (Web.Bindings.record [(n%"kind", .enum kind), (n%"type parameter", one)])
      | _, _ => tried (Web.Bindings.record [(n%"kind", .enum n%"type that is not declared"), (n%"name", Web.Bindings.str word)])
    | .named name _ => do
      match ← tried (Web.Bindings.recordOf D all (if name.is t%"WindowProxy" then t%"Window" else name)) with
      | some (.record r) => K.typeNamed name r
      | some v => match K.isHidden v with
        | true => fun _ => none
        | false => tried (Web.Bindings.record [(n%"kind", .enum n%"type that is not declared"), (n%"name", Web.Bindings.str name)])
      | none => tried (Web.Bindings.record [(n%"kind", .enum n%"type that is not declared"), (n%"name", Web.Bindings.str name)])
def Knowledge.typeRecords (K : Knowledge M.toSorts) (D : Declared) (all : Ref) : (fuel : Nat) → List Web.Idl.Ty → Try M (List (Value M))
  | 0, _ => return []
  | _ + 1, [] => return []
  | fuel + 1, one :: more => do
    let first ← K.typeRecord D all fuel one
    let rest ← K.typeRecords D all fuel more
    return first :: rest
end

mutual
theorem typeRecord_makes (h : Fills M F R) (hF : F.Knows K) (D : Declared) (all : Ref) : ∀ (fuel : Nat) (type : Web.Idl.Ty),
    TriesAlike R F.val (K.typeRecord D all fuel type) (Web.Bindings.typeRecord D (F.addr all) fuel type)
  | 0, _ => (record_makes h [(n%"kind", .enum n%"typedef of itself")]).tried
  | fuel + 1, type => by
    unfold Web.Bindings.typeRecord Knowledge.typeRecord
    cases Web.Bindings.typeRecord.typedefOf D type with
    | some meant => exact typeRecord_makes h hF D all fuel _
    | none =>
      refine (plain_makes h hF D all fuel type).bind fun own => ?_
      cases Web.Bindings.typeOnes type.annotations with
      | nil => exact .pure own
      | cons =>
        refine ((list_makes' h ?_).bind fun names => record_makes h [(n%"kind", .enum n%"annotated type"), (n%"annotations", names), (n%"inner type", own)]).tried
        rw [List.map_map]; rfl
theorem plain_makes (h : Fills M F R) (hF : F.Knows K) (D : Declared) (all : Ref) : ∀ (fuel : Nat) (type : Web.Idl.Ty),
    TriesAlike R F.val (K.plain D all fuel type) (Web.Bindings.plain D (F.addr all) fuel type)
  | 0, _ => (record_makes h [(n%"kind", .enum n%"typedef of itself")]).tried
  | fuel + 1, type => by
    unfold Web.Bindings.plain Knowledge.plain
    cases type with
    | plain words =>
      simp only
      split
      · exact (record_makes h [(_, .enum _), (_, .str _)]).tried
      · exact (record_makes h [(_, .enum _), (_, .str _)]).tried
    | nullable inner a => exact (typeRecord_makes h hF D all fuel _).bind fun inner => (record_makes h [(n%"kind", .enum n%"nullable type"), (n%"inner type", inner)]).tried
    | union members a =>
      exact (typeRecords_makes h hF D all fuel _).bind fun members => ((list_makes h members).bind fun members =>
        record_makes h [(n%"kind", .enum n%"union type"), (n%"member types", members)]).tried
    | generic word arguments =>
      have other : TriesAlike R F.val (tried (Web.Bindings.record (M := M) [(n%"kind", .enum n%"type that is not declared"), (n%"name", Web.Bindings.str word)]))
          (Web.Bindings.record [(n%"kind", .enum n%"type that is not declared"), (n%"name", Web.Bindings.str word)]) := (record_makes h [(_, .enum _), (_, .str _)]).tried
      rcases arguments with _ | ⟨key, _ | ⟨value, _ | ⟨_, _⟩⟩⟩
      · exact other
      · simp only
        cases Web.Bindings.kindOfGeneric word with
        | none => exact other
        | some kind => exact (typeRecord_makes h hF D all fuel _).bind fun one => (record_makes h [(n%"kind", .enum kind), (n%"type parameter", one)]).tried
      · exact (typeRecord_makes h hF D all fuel _).bind fun key => (typeRecord_makes h hF D all fuel _).bind fun value =>
          (record_makes h [(n%"kind", .enum n%"record type"), (n%"key type", key), (n%"value type", value)]).tried
      · exact other
    | named name =>
      refine (recordOf_makes h D all _).tried.bind fun found => ?_
      have other : TriesAlike R F.val (tried (Web.Bindings.record (M := M) [(n%"kind", .enum n%"type that is not declared"), (n%"name", Web.Bindings.str name)]))
          (Web.Bindings.record [(n%"kind", .enum n%"type that is not declared"), (n%"name", Web.Bindings.str name)]) := (record_makes h [(_, .enum _), (_, .str _)]).tried
      cases found with
      | none => exact other
      | some v => cases v with
        | record r => exact typeNamed_makes h hF name r
        | sym r =>
          obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
          rw [Option.map_some, e]
          simp only
          split
          · exact ⟨fun _ he => by cases he⟩
          · cases w <;> first
              | (cases hw; done)
              | exact other
        | real x =>
          simp only
          split
          · exact ⟨fun _ he => by cases he⟩
          · next hk => rcases hF.real_cases hk with e | ⟨_, e⟩ <;> rw [Option.map_some, e] <;> exact other
        | _ => exact other
theorem typeRecords_makes (h : Fills M F R) (hF : F.Knows K) (D : Declared) (all : Ref) : ∀ (fuel : Nat) (types : List Web.Idl.Ty),
    TriesAlike R (List.map F.val) (K.typeRecords D all fuel types) (Web.Bindings.typeRecords D (F.addr all) fuel types)
  | 0, _ => .pure []
  | _ + 1, [] => .pure []
  | fuel + 1, one :: more => (typeRecord_makes h hF D all fuel one).bind fun first => (typeRecords_makes h hF D all fuel more).bind fun rest => .pure (first :: rest)
end

/-! ## What the operations answer -/

/-- What two operations on the store answer goes along: they know nothing of the host's state, and ask for no choice. -/
abbrev StoreAlike (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) : HostAnswer M Unit Empty → HostAnswer M Unit Empty → Prop := AnswersAlike Eq F R fun _ _ => True

theorem made_alike {x y : Make M (Value M)} (hx : MakesAlike R F.val x y) (hR : R σ τ) : StoreAlike F R (Web.Bindings.made x σ) (Web.Bindings.made y τ) := by
  obtain ⟨h₁, h₂⟩ := hx.made hR
  show StoreAlike F R (.value (x σ).1 (x σ).2 ()) (.value (y τ).1 (y τ).2 ())
  rw [h₁]
  exact .value h₂ trivial

/-! ### The declarations -/

/-- Whether the Records of what is declared are in the store. The host makes them when they are asked for first, and nothing is said of that here. -/
def areDeclared (agent : Ref) (σ : M.Store) : Bool := match M.field σ agent Web.Bindings.slotOfDeclarations with
  | .record _ => true
  | _ => false

theorem areDeclared_there {agent : Ref} (hd : areDeclared agent σ = true) : ∃ r, M.field σ agent Web.Bindings.slotOfDeclarations = .record r := by
  unfold areDeclared at hd
  split at hd
  · next r hr => exact ⟨r, hr⟩
  · cases hd

theorem declarations_there (S : Source) {agent r : Ref} (hr : M.field σ agent Web.Bindings.slotOfDeclarations = .record r) :
    Web.Bindings.declarations S agent σ = (.record r, σ) := by
  unfold Web.Bindings.declarations; rw [hr]

/-- The List of everything that is declared, in the Record of the declarations. -/
def listDeclared (σ : M.Store) (r : Ref) : Option Ref := match M.field σ r n%"all" with
  | .list all => some all
  | _ => none

theorem allOf_there (S : Source) {agent r : Ref} (hr : M.field σ agent Web.Bindings.slotOfDeclarations = .record r) :
    Web.Bindings.allOf S agent σ = (listDeclared σ r, σ) := by
  unfold Web.Bindings.allOf listDeclared
  rw [declarations_there S hr]
  dsimp only
  cases M.field σ r n%"all" <;> rfl

theorem listDeclared_eq (h : Fills M F R) (hR : R σ τ) {r all : Ref} (hl : listDeclared σ r = some all) : listDeclared τ (F.addr r) = some (F.addr all) := by
  unfold listDeclared at hl ⊢
  rw [h.plain r _ hR]
  split at hl
  · next all' hv => cases hl; rw [hv]; rfl
  · cases hl

/-- The Record of the type that some words say (`Web.Bindings.theIDLType`), when nothing is hidden that it is made from. -/
def Knowledge.theIDLType (K : Knowledge M.toSorts) (S : Source) (agent : Ref) (words : Web.Idl.Text) : Web.StoreOp M := fun σ =>
  match Web.Bindings.allOf S agent σ, Web.Bindings.typeWritten words with
  | (some all, σ), some type => match K.typeRecord S.declared all (2 * (S.declared.all.length + (type.annotated (Web.Bindings.typeOnes [])).written.length + 2))
      (type.annotated (Web.Bindings.typeOnes [])) σ with
    | some (v, σ) => .value v σ ()
    | none => .stop (.unsupported n%"#unknown")
  | _, _ => .stop (.unsupported (Web.Bindings.nameOf words))

section
variable (h : Fills M F R) (hR : R σ τ) (S : Source) {agent : Ref} (hd : areDeclared agent σ = true)
include h hR hd

theorem declaredAt : ∃ r, M.field σ agent Web.Bindings.slotOfDeclarations = .record r ∧ M.field τ (F.addr agent) Web.Bindings.slotOfDeclarations = .record (F.addr r) := by
  obtain ⟨r, hr⟩ := areDeclared_there hd
  exact ⟨r, hr, (h.plain agent _ hR).trans (by rw [hr]; rfl)⟩

theorem theIDLDeclarations_alike : StoreAlike F R (Web.Bindings.made (Web.Bindings.declarations S agent) σ) (Web.Bindings.made (Web.Bindings.declarations S (F.addr agent)) τ) := by
  obtain ⟨r, hr, hr'⟩ := declaredAt h hR hd
  unfold Web.Bindings.made
  rw [declarations_there S hr, declarations_there S hr']
  exact .value hR trivial

theorem declareTheInterfaces_alike : StoreAlike F R (match Web.Bindings.declarations S agent σ with | (_, σ) => .value Host.unused σ ())
    (match Web.Bindings.declarations S (F.addr agent) τ with | (_, τ) => .value Host.unused τ ()) := by
  obtain ⟨r, hr, hr'⟩ := declaredAt h hR hd
  rw [declarations_there S hr, declarations_there S hr']
  exact .value (v := .enum _) hR trivial

theorem theInterface_alike (nb : F.both = false) (name : Web.Idl.Text) : StoreAlike F R (Web.Bindings.theInterface S agent name σ) (Web.Bindings.theInterface S (F.addr agent) name τ) := by
  obtain ⟨r, hr, hr'⟩ := declaredAt h hR hd
  unfold Web.Bindings.theInterface
  rw [allOf_there S hr, allOf_there S hr']
  cases hl : listDeclared σ r with
  | none => exact .stop
  | some all =>
    have he : (S.declared.place name).bind (M.elem τ (F.addr all)) = ((S.declared.place name).bind (M.elem σ all)).map F.val := ((recordOf_makes h S.declared all name).made hR).1
    rw [listDeclared_eq h hR hl]
    dsimp only
    rw [he]
    split
    · next hn hv => rw [hn, hv]; exact .value hR trivial
    · exact .stop

theorem theIDLType_alike (nb : F.both = false) (hF : F.Knows K) (words : Web.Idl.Text) : StoreAlike F R (K.theIDLType S agent words σ) (Web.Bindings.theIDLType S (F.addr agent) words τ) := by
  obtain ⟨r, hr, hr'⟩ := declaredAt h hR hd
  unfold Web.Bindings.theIDLType Knowledge.theIDLType
  rw [allOf_there S hr, allOf_there S hr']
  cases hl : listDeclared σ r with
  | none => exact .stop
  | some all =>
    rw [listDeclared_eq h hR hl]
    cases Web.Bindings.typeWritten words with
    | none => exact .stop
    | some type =>
      simp only
      split
      · next v σ' he =>
        obtain ⟨h₁, h₂⟩ := (typeRecord_makes h hF S.declared all _ _).made hR he
        have made : Web.Bindings.made (Web.Bindings.typeOf S.declared (F.addr all) type) τ = .value (F.val v) (Web.Bindings.typeOf S.declared (F.addr all) type [] τ).2 () :=
          congrArg (fun v => HostAnswer.value v _ ()) h₁
        rw [made]; exact .value h₂ trivial
      · exact .stop

end

/-! ### The steps of a method -/

/-- Whether the name of each of some arguments of the IDL is known, and whether it gets all values that are left. -/
def Knowledge.knowsNames (K : Knowledge M.toSorts) (σ : M.Store) : List (Value M) → Bool
  | [] => true
  | v :: vs => (match v with
    | .record one => (K.of (M.field σ one n%"identifier")).isNone && K.hasKind (M.field σ one n%"variadic")
    | v => !K.isHidden v) && K.knowsNames σ vs

/-- Whether the name of each argument of an operation is known: the values of a call go to the parameters of the steps by these names. -/
def Knowledge.knowsArguments (K : Knowledge M.toSorts) (operation : Ref) (σ : M.Store) : Bool := match M.field σ operation n%"arguments" with
  | .list arguments => K.knowsNames σ (M.elems σ arguments)
  | v => !K.isHidden v

/-- The name that an argument of the IDL has among the parameters of the steps (in `Web.Bindings.valuesOf`). -/
def argumentName (v : Value M) : Name := match v with
  | .str s => let name := M.strUnits s; Web.Bindings.nameOf (if Web.Idl.Text.among name Web.Bindings.noAlias then name ++ t%"Value" else name)
  | _ => 0

/-- What the steps get for a value: nothing for one that is ~missing~ (in `Web.Bindings.valuesOf`). -/
def argumentValue (v : Value M) : Value M := match v with
  | .enum e => if Nat.beq e n%"missing" then .absent else v
  | _ => v

theorem argumentName_eq (hF : F.Knows K) {v : Value M} (hv : (K.of v).isNone = true) : argumentName (F.val v) = argumentName v := by
  cases v <;> first
    | rfl
    | (rw [hF.sym (Option.isNone_iff_eq_none.1 hv)]; rfl)
    | (rw [hF.real_none (Option.isNone_iff_eq_none.1 hv)])

theorem argumentValue_eq {v : Value M} (seen : F.hides v = false) : argumentValue (F.val v) = F.val (argumentValue v) := by
  cases v with
  | enum e => simp only [Filling.val, argumentValue]; split <;> rfl
  | sym r =>
    show _ = F.val (.sym r)
    by_unknown
  | real x =>
    show _ = F.val (.real x)
    by_real seen
  | _ => rfl

/-- What one argument of the IDL gets, and those after it (in `Web.Bindings.valuesOf`). -/
def oneArgument (name : Name) (variadic : Value M) (more : List (Value M) → Make M (List (Name × Value M))) (values : List (Value M)) : Make M (List (Name × Value M)) := fun σ =>
  match variadic, values with
  | .bool true, values => match Web.Bindings.list values σ with | (all, σ) => ([(name, all)], σ)
  | _, v :: values => match more values σ with | (rest, σ) => ((name, argumentValue v) :: rest, σ)
  | _, [] => match more [] σ with | (rest, σ) => ((name, .absent) :: rest, σ)

theorem valuesOf_go_record (one : Ref) (more values : List (Value M)) (σ : M.Store) : Web.Bindings.valuesOf.go (.record one :: more) values σ =
    oneArgument (argumentName (M.field σ one n%"identifier")) (M.field σ one n%"variadic") (Web.Bindings.valuesOf.go more) values σ := rfl

/-- None of some values hides anything. -/
def AreShown (F : Filling M.toSorts) (values : List (Value M)) : Prop := ∀ v ∈ values, F.hides v = false

theorem oneArgument_makes (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (name : Name) {variadic : Value M} (hv : K.hasKind variadic = true)
    {more more' : List (Value M) → Make M (List (Name × Value M))}
    (hm : ∀ values, AreShown F values → (more' (values.map F.val) τ).1 = F.fields (more values σ).1 ∧ R (more values σ).2 (more' (values.map F.val) τ).2) {values : List (Value M)}
    (shown : AreShown F values) :
    (oneArgument name (F.val variadic) more' (values.map F.val) τ).1 = F.fields (oneArgument name variadic more values σ).1 ∧
      R (oneArgument name variadic more values σ).2 (oneArgument name (F.val variadic) more' (values.map F.val) τ).2 := by
  have each (values : List (Value M)) (shown : AreShown F values) : match values with
      | v :: values => ((more' (values.map F.val) τ).1.cons (name, argumentValue (F.val v))) = F.fields ((more values σ).1.cons (name, argumentValue v)) ∧
          R (more values σ).2 (more' (values.map F.val) τ).2
      | [] => ((more' [] τ).1.cons (name, .absent)) = F.fields ((more [] σ).1.cons (name, .absent)) ∧ R (more [] σ).2 (more' [] τ).2 := by
    cases values with
    | nil => obtain ⟨h₁, h₂⟩ := hm [] shown; exact ⟨congrArg (List.cons _) h₁, h₂⟩
    | cons v values =>
      obtain ⟨h₁, h₂⟩ := hm values fun w hw => shown w (.tail _ hw)
      exact ⟨by rw [argumentValue_eq (shown v (.head _))]; exact congrArg (List.cons _) h₁, h₂⟩
  have each := each values shown
  cases variadic with
  | bool b => cases b with
    | true =>
      obtain ⟨h₁, h₂⟩ := (list_makes h values).made hR
      exact ⟨congrArg (fun v => [(name, v)]) h₁, h₂⟩
    | false => cases values <;> exact each
  | sym r => rcases hF.cases hv with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> cases values <;> exact each
  | real x => rcases hF.real_cases (not_hidden hv) with e | ⟨_, e⟩ <;> rw [e] <;> cases values <;> exact each
  | _ => cases values <;> exact each

theorem valuesOf_go (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) : ∀ (as : List (Value M)) {values : List (Value M)}, AreShown F values → K.knowsNames σ as = true →
    (Web.Bindings.valuesOf.go (as.map F.val) (values.map F.val) τ).1 = F.fields (Web.Bindings.valuesOf.go as values σ).1 ∧
      R (Web.Bindings.valuesOf.go as values σ).2 (Web.Bindings.valuesOf.go (as.map F.val) (values.map F.val) τ).2
  | [], _, _, _ => ⟨rfl, hR⟩
  | v :: more, values, shown, hk => by
    unfold Knowledge.knowsNames at hk
    rw [Bool.and_eq_true] at hk
    cases v with
    | record one =>
      obtain ⟨hn, hv⟩ := Bool.and_eq_true_iff.1 hk.1
      rw [List.map_cons]
      show (Web.Bindings.valuesOf.go (.record (F.addr one) :: more.map F.val) (values.map F.val) τ).1 = _ ∧
        R _ (Web.Bindings.valuesOf.go (.record (F.addr one) :: more.map F.val) (values.map F.val) τ).2
      rw [valuesOf_go_record, valuesOf_go_record, h.plain one _ hR, h.plain one _ hR, argumentName_eq hF hn]
      exact oneArgument_makes h hF hR _ hv (fun values shown => valuesOf_go h hF hR more shown hk.2) shown
    | sym r =>
      obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
      rw [List.map_cons, e]
      cases w <;> first
        | (cases hw; done)
        | exact ⟨rfl, hR⟩
    | real x =>
      rcases hF.real_cases (x := x) (Bool.not_eq_true' _ |>.mp hk.1) with e | ⟨_, e⟩ <;> rw [List.map_cons, e] <;> exact ⟨rfl, hR⟩
    | _ => exact ⟨rfl, hR⟩

theorem valuesOf_makes (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (operation : Ref) {values : List (Value M)} (shown : AreShown F values) (hk : K.knowsArguments operation σ = true) :
    (Web.Bindings.valuesOf τ (F.addr operation) (values.map F.val)).1 = F.fields (Web.Bindings.valuesOf σ operation values).1 ∧
      R (Web.Bindings.valuesOf σ operation values).2 (Web.Bindings.valuesOf τ (F.addr operation) (values.map F.val)).2 := by
  unfold Knowledge.knowsArguments at hk
  unfold Web.Bindings.valuesOf
  rw [h.plain operation _ hR]
  cases hv : M.field σ operation n%"arguments" with
  | list arguments =>
    rw [hv] at hk
    simp only [Filling.val, h.elems arguments hR]
    exact valuesOf_go h hF hR _ shown hk
  | sym r =>
    obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
    rw [e]
    cases w <;> first
      | (cases hw; done)
      | exact ⟨rfl, hR⟩
  | real x =>
    rw [hv] at hk
    rcases hF.real_cases (x := x) (Bool.not_eq_true' _ |>.mp hk) with e | ⟨_, e⟩ <;> rw [e] <;> exact ⟨rfl, hR⟩
  | _ => exact ⟨rfl, hR⟩

/-! What the parameters get -/

theorem lookup_fields (n : Name) : ∀ as : List (Name × Value M), (F.fields as).lookup n = (as.lookup n).map F.val
  | [] => rfl
  | (m, v) :: as => by
    show List.lookup n ((m, F.val v) :: F.fields as) = _
    rw [List.lookup_cons, List.lookup_cons]
    cases n == m with
    | true => rfl
    | false => exact lookup_fields n as

theorem given_eq (params : List Notation.Param) (as : List (Name × Value M)) : Web.Bindings.given params (F.fields as) = (Web.Bindings.given params as).map F.val := by
  unfold Web.Bindings.given
  rw [List.map_map]
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨one, i⟩ := p
  have hi : (F.fields as)[i]? = as[i]?.map fun p => (p.1, F.val p.2) := List.getElem?_map ..
  simp only [Function.comp, lookup_fields, hi]
  cases as.lookup one.name with
  | some v => rfl
  | none => cases as[i]? with
    | none => rfl
    | some p =>
      simp only [Option.map_none, Option.map_some]
      split <;> rfl

theorem withoutTheAbsent_eq (vs : List (Value M)) : Web.Bindings.withoutTheAbsent (vs.map F.val) = (Web.Bindings.withoutTheAbsent vs).map F.val := by
  unfold Web.Bindings.withoutTheAbsent
  rw [← List.map_reverse, List.dropWhile_map, List.map_reverse]
  exact congrArg (fun p => ((vs.reverse.dropWhile p).map F.val).reverse) (funext F.isAbsent_val)

/-- Whether an operation is static. -/
def isStatic (σ : M.Store) (operation : Ref) : Bool := match M.field σ operation n%"static" with
  | .bool b => b
  | _ => false

theorem isStatic_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {operation : Ref} (hk : K.hasKind (M.field σ operation n%"static") = true) :
    isStatic τ (F.addr operation) = isStatic σ operation := by
  unfold isStatic
  rw [h.plain operation _ hR]
  revert hk
  generalize M.field σ operation n%"static" = v
  intro hk
  by_value v hF hk

/-- What the algorithm of a method is called with: the object is its first parameter, whatever the text calls it, and the others get the arguments (in
`Web.Bindings.runTheMethodSteps`). -/
def methodArguments (params : List Notation.Param) (isStatic : Bool) (this : Value M) (arguments : List (Name × Value M)) : List (Value M) :=
  let (own, params) := match params, isStatic with
    | one :: more, false => if arguments.any fun other => Nat.beq other.1 one.name then ([], params) else ([this], more)
    | _, _ => ([], params)
  Web.Bindings.withoutTheAbsent (own ++ Web.Bindings.given params arguments)

theorem methodArguments_eq (params : List Notation.Param) (isStatic : Bool) (this : Value M) (as : List (Name × Value M)) :
    methodArguments params isStatic (F.val this) (F.fields as) = (methodArguments params isStatic this as).map F.val := by
  have all (own : List (Value M)) (params : List Notation.Param) : Web.Bindings.withoutTheAbsent (own.map F.val ++ Web.Bindings.given params (F.fields as)) =
      (Web.Bindings.withoutTheAbsent (own ++ Web.Bindings.given params as)).map F.val := by
    rw [given_eq, ← List.map_append, withoutTheAbsent_eq]
  have named (n : Name) : (F.fields as).any (fun other => Nat.beq other.1 n) = as.any fun other => Nat.beq other.1 n := by rw [Filling.fields, List.any_map]; rfl
  unfold methodArguments
  cases params with
  | nil => exact all [] []
  | cons one more => cases isStatic with
    | true => exact all [] _
    | false =>
      simp only [named]
      split
      · exact all [] _
      · exact all [this] more

theorem runTheMethodSteps_eq (S : Source) (operation : Ref) (this : Value M) (values : List (Value M)) (σ : M.Store) : Web.Bindings.runTheMethodSteps S operation this values σ =
    match M.field σ operation n%"method steps" with
    | .alg id => match S.params id with
      | none => .stop (.unsupported id)
      | some params => .call id (methodArguments params (isStatic (Web.Bindings.valuesOf σ operation values).2 operation) this (Web.Bindings.valuesOf σ operation values).1)
          (Web.Bindings.valuesOf σ operation values).2 ()
    | _ => .stop (.stuck n%"PerformTheMethodSteps" 0 n%"no method steps") := rfl

/-- Whether what the steps of a method get is known: which parameter each value goes to, whether it is there, and whether the method is static. -/
def Knowledge.knowsMethod (K : Knowledge M.toSorts) (operation : Ref) (values : List (Value M)) (σ : M.Store) : Bool :=
  K.knowsArguments operation σ && !values.any K.isHidden && K.hasKind (M.field (Web.Bindings.valuesOf σ operation values).2 operation n%"static")

theorem runTheMethodSteps_alike (nb : F.both = false) (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (S : Source) (operation : Ref) (this : Value M) (values : List (Value M))
    (hk : K.knowsMethod operation values σ = true) :
    StoreAlike F R (Web.Bindings.runTheMethodSteps S operation this values σ) (Web.Bindings.runTheMethodSteps S (F.addr operation) (F.val this) (values.map F.val) τ) := by
  simp only [Knowledge.knowsMethod, Bool.and_eq_true] at hk
  obtain ⟨⟨hk, hv⟩, hs⟩ := hk
  have shown : AreShown F values := fun v hm => hF.hides (Bool.not_eq_true _ ▸ List.any_eq_false.1 (Bool.not_eq_true' _ |>.mp hv) v hm)
  rw [runTheMethodSteps_eq, runTheMethodSteps_eq, h.plain operation _ hR]
  cases M.field σ operation n%"method steps" with
  | alg id =>
    simp only [Filling.val]
    cases S.params id with
    | none => exact .stop
    | some params =>
      obtain ⟨h₁, h₂⟩ := valuesOf_makes h hF hR operation shown hk
      simp only [h₁, isStatic_eq h hF h₂ hs, methodArguments_eq]
      exact .call h₂ trivial
  | _ => exact .stop

/-! ### The others -/

theorem stringKeys_eq : ∀ ks : List (Key M.toSorts), (Web.Bindings.stringKeys (ks.map F.key) : List (Value M)) = (Web.Bindings.stringKeys ks).map F.val
  | [] => rfl
  | .str _ :: ks => congrArg (List.cons _) (stringKeys_eq ks)
  | .sym _ :: ks => stringKeys_eq ks

theorem ownStringKeysInOrder_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {O : Ref} (says : K.saysAll O = true) :
    StoreAlike F R (Web.Bindings.ownStringKeysInOrder O σ) (Web.Bindings.ownStringKeysInOrder (F.addr O) τ) := by
  unfold Web.Bindings.ownStringKeysInOrder
  rw [h.propKeys O hR (hF.saysAll says), stringKeys_eq]
  exact made_alike (list_makes h _) hR

theorem theAlgorithmsOfAllTexts_alike (h : Fills M F R) (hR : R σ τ) (S : Source) (purpose : Web.Idl.Text) :
    StoreAlike F R (Web.Bindings.theAlgorithmsOfAllTexts S purpose σ) (Web.Bindings.theAlgorithmsOfAllTexts S purpose τ) :=
  made_alike (list_makes' h (by rw [List.map_map]; rfl)) hR

/-! ## By name -/

/-- An operation on the store where a check says yes. -/
def whenever (check : M.Store → Bool) (f : Web.StoreOp M) : Web.StoreOp M := fun σ => match check σ with
  | true => f σ
  | false => .stop (.unsupported n%"#unknown")

theorem whenever_alike (nb : F.both = false) {check : M.Store → Bool} {f : Web.StoreOp M} {y : HostAnswer M Unit Empty} (hf : check σ = true → StoreAlike F R (f σ) y) :
    StoreAlike F R (whenever check f σ) y := by
  unfold whenever
  cases hc : check σ with
  | true => exact hf hc
  | false => exact .stop

/-- What runs in the place of the operations of `Web.Bindings.bindings` when some values are not known, by their names and arguments. There is none where an argument that the
operation looks at is an unknown, and none for `WasCreatedBefore`: that one compares two addresses, and the real cells are elsewhere. -/
def Knowledge.bindings (K : Knowledge M.toSorts) (S : Source) (agent : Ref) (alg : AlgId) (args : List (Value M)) : Option (Web.StoreOp M) :=
  match args with
  | [] => Web.Bindings.bindings.called alg [
      (n%"DeclareTheInterfaces", whenever (areDeclared agent) fun σ => match Web.Bindings.declarations S agent σ with | (_, σ) => .value Host.unused σ ()),
      (n%"TheIDLDeclarations", whenever (areDeclared agent) (Web.Bindings.made (Web.Bindings.declarations S agent)))]
  | [.str name] => Web.Bindings.bindings.called alg [
      (n%"TheInterface", whenever (areDeclared agent) (Web.Bindings.theInterface S agent (M.strUnits name))),
      (n%"TheIDLType", whenever (areDeclared agent) (K.theIDLType S agent (M.strUnits name))),
      (n%"TheAlgorithmsOfAllTexts", Web.Bindings.theAlgorithmsOfAllTexts S (M.strUnits name))]
  | [.record operation, this, .list values] => Web.Bindings.bindings.called alg [
      (n%"PerformTheMethodSteps", whenever (fun σ => K.knowsMethod operation (M.elems σ values) σ) fun σ => Web.Bindings.runTheMethodSteps S operation this (M.elems σ values) σ)]
  | [.obj O] => Web.Bindings.bindings.called alg [
      (n%"OwnStringKeysInOrder", whenever (fun _ => K.saysAll O) (Web.Bindings.ownStringKeysInOrder O))]
  | [.record _] => Web.Bindings.bindings.called alg [
      (n%"StartRecordingTaskTime", Web.Bindings.pure .null)]
  | _ => none

theorem called_mem {alg : AlgId} : ∀ {fs : List (Name × Web.StoreOp M)} {f : Web.StoreOp M}, Web.Bindings.bindings.called alg fs = some f → (alg, f) ∈ fs
  | [], _, h => by cases h
  | (n, g) :: fs, f, h => by
    unfold Web.Bindings.bindings.called at h
    split at h
    · next hn => cases h; rw [Nat.eq_of_beq_eq_true hn]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (called_mem h)

/-- The operations on the store that `more` has are those of the real host in `more'`, and these do the same with values in the place of the unknowns. -/
def StoreOpsGo (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (more more' : Web.StoreOps M) : Prop :=
  ∀ {alg : AlgId} {args : List (Value M)} {f : Web.StoreOp M}, more alg args = some f →
    ∃ g, more' alg (args.map F.val) = some g ∧ ∀ {σ τ : M.Store}, R σ τ → StoreAlike F R (f σ) (g τ)

/-- spec 020 FR8: what the steps of Web IDL and DOM ask of the host has the same answer with unknowns as with any values in their place. -/
theorem bindings_go (nb : F.both = false) (h : Fills M F R) (hF : F.Knows K) (S : Source) (agent : Ref) : StoreOpsGo F R (K.bindings S agent) (Web.Bindings.bindings S (F.addr agent)) := by
  intro alg args f hf
  unfold Knowledge.bindings at hf
  split at hf
  · have hm := called_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, fun hR => whenever_alike nb fun hd => declareTheInterfaces_alike h hR S hd⟩
    · exact ⟨_, rfl, fun hR => whenever_alike nb fun hd => theIDLDeclarations_alike h hR S hd⟩
  · have hm := called_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, fun hR => whenever_alike nb fun hd => theInterface_alike h hR S hd nb _⟩
    · exact ⟨_, rfl, fun hR => whenever_alike nb fun hd => theIDLType_alike h hR S hd nb hF _⟩
    · exact ⟨_, rfl, fun hR => theAlgorithmsOfAllTexts_alike h hR S _⟩
  · next operation this values =>
    have hm := called_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨_, rfl, fun {σ τ} hR => whenever_alike nb fun hk => ?_⟩
    rw [h.elems values hR]
    exact runTheMethodSteps_alike nb h hF hR S operation this _ hk
  · have hm := called_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨_, rfl, fun hR => whenever_alike nb fun says => ownStringKeysInOrder_alike h hF hR says⟩
  · have hm := called_mem hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨_, rfl, fun hR => .value (v := .null) hR trivial⟩
  · cases hf

end Facts
