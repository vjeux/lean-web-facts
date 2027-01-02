import Facts.JsonParse

/-!
# Texts that are read again

Two scripts that parse one answer get two values, and each is made of objects of its own. What is in them is the same, since it depends on the text alone: the same form,
and at each place the same Number, String or length. `Reading` says what is known of a text that was read, and `symOf` gives the unknowns of a new form the Symbols that
stand for them already. So what the one script prints is the same unknown as what the other one prints (spec 027 FR5, FR8).
-/

namespace Facts.Json

open Ecma Ecma.Machine EcmaEngine EcmaEngine.Pairs Facts.Exact

/-! ## Places -/

/-- A step to a part of a JSON value. -/
inductive Part where
  | element (i : Nat)
  | name (s : Text)
deriving DecidableEq

/-- What is at a place and is the same each time: a Number, a String, or how many elements an Array has. -/
def Value.leaf : Value → List Part → Option Lang
  | .number x, [] => some ⟨.num x, rfl⟩
  | .string s, [] => some ⟨.str s, rfl⟩
  | .array vs, [] => some (sizeAs vs)
  | .array vs, .element i :: ps => match vs[i]? with
    | some v => v.leaf ps
    | none => none
  | .object fs, .name s :: ps => match lookup Hashed.same s fs with
    | some v => v.leaf ps
    | none => none
  | _, _ => none
termination_by _ ps => ps.length

mutual
/-- The place of each unknown of a form. Of one that can be anything it isn't said. -/
def placesOf : Answer → List (Option (List Part))
  | .any => [none]
  | .number | .string | .list | .longer => [some []]
  | .array es => placesOfAll 0 es
  | .object fs => placesOfFields fs
  | .null | .bool _ => []
def placesOfAll (i : Nat) : List Answer → List (Option (List Part))
  | [] => []
  | e :: es => (placesOf e).map (Option.map (.element i :: ·)) ++ placesOfAll (i + 1) es
def placesOfFields : List (Text × Option Answer) → List (Option (List Part))
  | [] => []
  | (_, none) :: fs => placesOfFields fs
  | (s, some f) :: fs => (placesOf f).map (Option.map (.name s :: ·)) ++ placesOfFields fs
end

/-- What the unknowns are is what is at their places, and something is there. -/
def AtPlaces (v : Value) (places : List (Option (List Part))) (ds : List (Option Lang)) : Prop :=
  ds = places.map (fun o => o.bind v.leaf) ∧ ∀ place, some place ∈ places → (v.leaf place).isSome = true

theorem AtPlaces.append {v : Value} {ps qs : List (Option (List Part))} {ds es : List (Option Lang)} (h : AtPlaces v ps ds) (h' : AtPlaces v qs es) :
    AtPlaces v (ps ++ qs) (ds ++ es) :=
  ⟨by rw [h.1, h'.1, List.map_append], fun place hp => (List.mem_append.1 hp).elim (h.2 place) (h'.2 place)⟩

/-- The same one step further up. -/
theorem AtPlaces.step {v w : Value} {p : Part} {ps : List (Option (List Part))} {ds : List (Option Lang)} (h : AtPlaces v ps ds)
    (hw : ∀ place, w.leaf (p :: place) = v.leaf place) : AtPlaces w (ps.map (Option.map (p :: ·))) ds := by
  refine ⟨?_, fun place hp => ?_⟩
  · rw [h.1, List.map_map]
    refine List.map_congr_left fun o _ => ?_
    cases o with
    | none => rfl
    | some place => exact (hw place).symm
  · obtain ⟨o, ho, e⟩ := List.mem_map.1 hp
    cases o with
    | none => cases e
    | some place' => cases e; rw [hw]; exact h.2 place' ho

mutual
/-- spec 027 FR5: the unknowns of a form are what the value has at their places. -/
theorem unknowns_at : ∀ {f : Answer} {v : Value}, Has f v → AtPlaces v (placesOf f) (unknownsOf f v)
  | .any, _, _ => ⟨by rw [placesOf, unknownsOf]; rfl, fun _ h => by rw [placesOf] at h; cases List.mem_singleton.1 h⟩
  | .null, _, h => by cases h; exact ⟨by rw [placesOf, unknownsOf] <;> first | rfl | exact nofun, fun _ h => by rw [placesOf] at h; cases h⟩
  | .bool _, _, h => by cases h; exact ⟨by rw [placesOf, unknownsOf] <;> first | rfl | exact nofun, fun _ h => by rw [placesOf] at h; cases h⟩
  | .number, _, h => by
    cases h with
    | number x =>
      have l : (Value.number x).leaf [] = some ⟨.num x, rfl⟩ := by rw [Value.leaf]
      exact ⟨by rw [placesOf, unknownsOf]; simp only [List.map_cons, List.map_nil, Option.bind_some, l], fun _ h => by rw [placesOf] at h; cases List.mem_singleton.1 h; rw [l]; rfl⟩
  | .string, _, h => by
    cases h with
    | string s =>
      have l : (Value.string s).leaf [] = some ⟨.str s, rfl⟩ := by rw [Value.leaf]
      exact ⟨by rw [placesOf, unknownsOf]; simp only [List.map_cons, List.map_nil, Option.bind_some, l], fun _ h => by rw [placesOf] at h; cases List.mem_singleton.1 h; rw [l]; rfl⟩
  | .list, _, h => by
    cases h with
    | list vs =>
      have l : (Value.array vs).leaf [] = some (sizeAs vs) := by rw [Value.leaf]
      exact ⟨by rw [placesOf, unknownsOf]; simp only [List.map_cons, List.map_nil, Option.bind_some, l], fun _ h => by rw [placesOf] at h; cases List.mem_singleton.1 h; rw [l]; rfl⟩
  | .longer, _, h => by
    cases h with
    | @longer vs hl =>
      have l : (Value.array vs).leaf [] = some (sizeAs vs) := by rw [Value.leaf]
      exact ⟨by rw [placesOf, unknownsOf]; simp only [List.map_cons, List.map_nil, Option.bind_some, l], fun _ h => by rw [placesOf] at h; cases List.mem_singleton.1 h; rw [l]; rfl⟩
  | .array es, _, h => by
    cases h with
    | array size each => rw [placesOf, unknownsOf]; exact unknowns_at_all es (fun j => by rw [Nat.zero_add]) size each
  | .object fs, _, h => by
    cases h with
    | object _ there each => rw [placesOf, unknownsOf]; exact unknowns_at_fields fs there each
theorem unknowns_at_all : ∀ (es : List Answer) {i : Nat} {vs ws : List Value}, (∀ j : Nat, ws[i + j]? = vs[j]?) → vs.length = es.length →
    (∀ (j : Nat) (e : Answer) (v : Value), es[j]? = some e → vs[j]? = some v → Has e v) → AtPlaces (.array ws) (placesOfAll i es) (unknownsOfAll es vs)
  | [], _, _, _, _, _, _ => by rw [placesOfAll, unknownsOfAll] <;> first | exact ⟨rfl, fun _ h => by cases h⟩ | exact nofun
  | _ :: _, _, [], _, _, size, _ => by cases size
  | e :: es, i, v :: vs, ws, hw, size, each => by
    have first : ws[i]? = some v := hw 0
    rw [placesOfAll, unknownsOfAll]
    exact (AtPlaces.step (unknowns_at (each 0 e v rfl rfl)) fun place => by rw [Value.leaf, first]).append
      (unknowns_at_all es (fun j => by rw [Nat.add_assoc, Nat.add_comm 1]; exact hw (j + 1)) (Nat.succ.inj size) fun j => each (j + 1))
theorem unknowns_at_fields : ∀ (fs : List (Text × Option Answer)) {ps : List (Text × Value)}, (∀ s f, (s, some f) ∈ fs → (lookup Hashed.same s ps).isSome = true) →
    (∀ s f v, (s, some f) ∈ fs → lookup Hashed.same s ps = some v → Has f v) → AtPlaces (.object ps) (placesOfFields fs) (unknownsOfFields fs ps)
  | [], _, _, _ => by rw [placesOfFields, unknownsOfFields]; exact ⟨rfl, fun _ h => by cases h⟩
  | (_, none) :: fs, _, there, each => by
    rw [placesOfFields, unknownsOfFields]
    exact unknowns_at_fields fs (fun s f h => there s f (List.mem_cons_of_mem _ h)) fun s f v h => each s f v (List.mem_cons_of_mem _ h)
  | (s, some f) :: fs, ps, there, each => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (there s f List.mem_cons_self)
    have rest := unknowns_at_fields fs (fun s f h => there s f (List.mem_cons_of_mem _ h)) fun s f v h => each s f v (List.mem_cons_of_mem _ h)
    have first := AtPlaces.step (w := .object ps) (p := .name s) (unknowns_at (each s f v List.mem_cons_self hv)) fun place => by rw [Value.leaf, hv]
    have same : unknownsOfFields ((s, some f) :: fs) ps = unknownsOf f v ++ unknownsOfFields fs ps := by rw [unknownsOfFields, hv]
    rw [same, placesOfFields]; exact first.append rest
end

/-! ## What is known of a text that was read -/

/-- What is at some places of a value, each with the number of the Symbol that stands for it. -/
abbrev Leaves := List (List Part × Nat)

/-- What is known of a text that was read: that it is no JSON, or a form of its value and what is at some places of it. -/
structure Reading where
  text : Ref
  form : Option Answer
  known : Leaves := []

variable {read : Text → Option Value} {K K' : Knowledge sorts} {F G : Filling sorts}

/-- The Symbols stand for what is at these places. -/
def Leaves.Is (K : Knowledge sorts) (F : Filling sorts) (v : Value) (known : Leaves) : Prop :=
  ∀ q ∈ known, (K.shape q.2).isSome = true ∧ ∀ u, v.leaf q.1 = some u → F.val (.sym q.2) = u.val

/-- What is known of a text is so, when `read` says which JSON value each text is. -/
def Reading.Is (read : Text → Option Value) (K : Knowledge sorts) (F : Filling sorts) (r : Reading) : Prop :=
  (K.shape r.text).isSome = true ∧ ∃ s, F.val (.sym r.text) = .str s ∧ match r.form with
    | none => read s = none
    | some f => ∃ v, read s = some v ∧ Has f v ∧ r.known.Is K F v

/-- More is known, and each Symbol or mark that stood for something stands for the same. -/
structure Later (K K' : Knowledge sorts) (F G : Filling sorts) : Prop where
  shape : ∀ r, (K.shape r).isSome = true → (K'.shape r).isSome = true
  val : ∀ r : Nat, (K.shape r).isSome = true → F.val (.sym r) = G.val (.sym r)
  marks : ∀ r : Nat, (K.marks r).isKnown = true → (K'.marks r).isKnown = true ∧ F.marks r = G.marks r

theorem Later.trans {K'' : Knowledge sorts} {H : Filling sorts} (h : Later K K' F G) (h' : Later K' K'' G H) : Later K K'' F H :=
  ⟨fun r hr => h'.shape r (h.shape r hr), fun r hr => (h.val r hr).trans (h'.val r (h.shape r hr)), fun r hr =>
    ⟨(h'.marks r (h.marks r hr).1).1, (h.marks r hr).2.trans (h'.marks r (h.marks r hr).1).2⟩⟩

/-- What two fillings that agree say is the same. -/
theorem Later.of_agree {n : Nat} (less : K.Less K') (agree : Agree K n F G) : Later K K' F G := by
  have known {o : OfMark} {n r : Nat} (h : o.isKnown = true) : o.isIn n r = true := by cases o <;> first | rfl | cases h
  refine ⟨less.shape, fun r hr => agree.sym r (.inl hr), fun r hr => ⟨?_, agree.marks r (known hr)⟩⟩
  have below := less.marks 0 r (known hr)
  cases hk : K'.marks r with
  | integer => rfl
  | anything => rw [hk] at below; exact absurd (Nat.blt_eq.mp below) (Nat.not_lt_zero r)
  | unused => rw [hk] at below; cases below

/-- So it is when only the cells are elsewhere. -/
theorem Later.moved (h : F.Moved G) (hs : ∀ r : Nat, (K.shape r).isSome = true → F.unknown r ≠ none) : Later K K F G := ⟨fun _ h => h, fun r hr => by
  cases hu : F.unknown r with
  | none => exact absurd hu (hs r hr)
  | some w => rw [F.val_sym_unknown hu, G.val_sym_unknown (show G.unknown r = some w by rw [h.unknown]; exact hu)], fun r hr => ⟨hr, congrFun h.marks.symm r⟩⟩

/-- What is known of a text stays so. -/
theorem Reading.Is.later {r : Reading} (h : r.Is read K F) (later : Later K K' F G) : r.Is read K' G := by
  obtain ⟨hK, hG, -⟩ := later
  obtain ⟨hs, s, e, h⟩ := h
  refine ⟨hK _ hs, s, (hG _ hs).symm.trans e, ?_⟩
  cases hf : r.form with
  | none => rw [hf] at h; exact h
  | some f =>
    rw [hf] at h
    obtain ⟨v, hv, hh, known⟩ := h
    exact ⟨v, hv, hh, fun q hq => ⟨hK _ (known q hq).1, fun u hu => (hG _ (known q hq).1).symm.trans ((known q hq).2 u hu)⟩⟩

/-! ## The Symbols of a new form -/

/-- The number of the Symbol for the unknown with the number `r`, when those of the form begin at `k`: of one that stands for what is at its place already, or its own. -/
def symOf (known : Leaves) (k : Nat) (f : Answer) (r : Nat) : Nat :=
  match (if k ≤ r then (placesOf f)[r - k]? else none) with
  | some (some place) => match known.find? fun q => decide (q.1 = place) with
    | some q => q.2
    | none => r
  | _ => r

theorem symOf_add (known : Leaves) (k : Nat) (f : Answer) (i : Nat) : symOf known k f (k + i) = match (placesOf f)[i]? with
    | some (some place) => match known.find? fun q => decide (q.1 = place) with
      | some q => q.2
      | none => k + i
    | _ => k + i := by
  unfold symOf
  rw [ite_eq_left (Nat.le_add_right k i), Nat.add_sub_cancel_left]

/-- An unknown that can be anything has a Symbol of its own. -/
theorem symOf_own {known : Leaves} {k : Nat} {f : Answer} {v : Value} (h : Has f v) {i : Nat} (hd : (unknownsOf f v)[i]? = some none) : symOf known k f (k + i) = k + i := by
  obtain ⟨e, there⟩ := unknowns_at h
  rw [symOf_add]
  rw [e, List.getElem?_map] at hd
  cases hp : (placesOf f)[i]? with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some place =>
      rw [hp] at hd
      have some_ := there place (List.mem_of_getElem? hp)
      rw [show v.leaf place = none from Option.some.inj hd] at some_; cases some_

/-- Each other one has its own, or one that stands for the same value. -/
theorem symOf_old {known : Leaves} {k : Nat} {f : Answer} {v : Value} (h : Has f v) (hk : known.Is K F v) {i : Nat} {u : Lang} (hd : (unknownsOf f v)[i]? = some (some u)) :
    symOf known k f (k + i) = k + i ∨ ((K.shape (symOf known k f (k + i))).isSome = true ∧ F.val (.sym (symOf known k f (k + i))) = u.val) := by
  rw [(unknowns_at h).1, List.getElem?_map] at hd
  rw [symOf_add]
  cases hp : (placesOf f)[i]? with
  | none => exact .inl rfl
  | some o =>
    cases o with
    | none => exact .inl rfl
    | some place =>
      rw [hp] at hd
      have hl : v.leaf place = some u := Option.some.inj hd
      dsimp only
      cases hq : known.find? fun q => decide (q.1 = place) with
      | none => exact .inl rfl
      | some q =>
        have e : q.1 = place := by simpa using List.find?_some hq
        obtain ⟨there, is⟩ := hk q (List.mem_of_find?_eq_some hq)
        exact .inr ⟨there, is u (e ▸ hl)⟩

/-- What is known of a text after it was read as this form. -/
def readAs (text : Ref) (known : Leaves) (k : Nat) (f : Answer) : Reading where
  text
  form := some f
  known := (placesOf f).zipIdx.filterMap fun (o, i) => o.map fun place => (place, symOf known k f (k + i))

/-- That is so, when each unknown has the value that it has to have. -/
theorem readAs_is {text : Ref} {known : Leaves} {k : Nat} {f : Answer} {s : Text} {v : Value} (hs : (K.shape text).isSome = true) (e : F.val (.sym text) = .str s) (hv : read s = some v)
    (h : Has f v) (is : ∀ (i : Nat) (u : Lang), (unknownsOf f v)[i]? = some (some u) → (K.shape (symOf known k f (k + i))).isSome = true ∧ F.val (.sym (symOf known k f (k + i))) = u.val) :
    (readAs text known k f).Is read K F := by
  refine ⟨hs, s, e, v, hv, h, fun q hq => ?_⟩
  obtain ⟨⟨o, i⟩, hm, hq⟩ := List.mem_filterMap.1 hq
  obtain ⟨place, rfl, rfl⟩ := Option.map_eq_some_iff.1 hq
  have hp : (placesOf f)[i]? = some (some place) := List.mem_zipIdx_iff_getElem?.1 hm
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((unknowns_at h).2 place (List.mem_of_getElem? hp))
  have at_ : (unknownsOf f v)[i]? = some (some u) := by
    rw [(unknowns_at h).1, List.getElem?_map, hp]; exact congrArg some hu
  refine ⟨(is i u at_).1, fun u' hu' => ?_⟩
  rw [show v.leaf place = some u' from hu'] at hu
  cases hu
  exact (is i u at_).2

end Facts.Json
