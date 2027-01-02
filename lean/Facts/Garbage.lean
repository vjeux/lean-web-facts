import Facts.Lists

/-!
# The search for garbage, with unknowns

What is still in use is found by following the addresses in values (§9.9, `Ecma.Machine.Garbage`). In an unknown Number or String there is no address. The Symbol
that stands for it has one, and here the same search leaves it out. So it finds what the machine finds with any values in the place of the unknowns: the same things in the same
order, each where it is there (spec 020 FR8). An unknown that can be an object can keep anything alive, so where the search comes by one, it stops (`Knowledge.sees`). There is no search
where several cells can be at one address (`Filling.shared`).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-! ## The addresses in values -/

mutual
/-- The addresses in a value, but those of unknowns, in front of `acc` (`Val.addRefs`). -/
def Knowledge.addRefs (K : Knowledge M.toSorts) : Value M → (acc : List Ref) → List Ref
  | .sym r, acc => match K.shape r with
    | none => r :: acc
    | some _ => acc
  | .obj r, acc | .list r, acc | .record r, acc | .node r _, acc => r :: acc
  | .completion _ v w, acc => K.addRefs v (K.addRefs w acc)
  | .closure _ vs, acc | .rest vs, acc => K.addRefsOfList vs acc
  | .prop o k, acc => o :: K.addRefs k acc
  | _, acc => acc
/-- The same of some values. -/
def Knowledge.addRefsOfList (K : Knowledge M.toSorts) : List (Value M) → (acc : List Ref) → List Ref
  | [], acc => acc
  | v :: vs, acc => K.addRefsOfList vs (K.addRefs v acc)
end

mutual
/-- Whether all addresses in a value are known: no unknown is in it that can be an object, or anything at all. -/
def Knowledge.sees (K : Knowledge M.toSorts) : Value M → Bool
  | .completion _ v w => K.sees v && K.sees w
  | .closure _ vs | .rest vs => K.seesAll vs
  | .prop _ k => K.sees k
  | v => K.hasKind v
/-- The same of some values. -/
def Knowledge.seesAll (K : Knowledge M.toSorts) : List (Value M) → Bool
  | [] => true
  | v :: vs => K.sees v && K.seesAll vs
end

theorem seesAll_cons {v : Value M} {vs : List (Value M)} (h : K.seesAll (v :: vs) = true) : K.sees v = true ∧ K.seesAll vs = true := by
  simpa only [Knowledge.seesAll, Bool.and_eq_true] using h

theorem seesAll_mem : ∀ {vs : List (Value M)}, K.seesAll vs = true → ∀ v ∈ vs, K.sees v = true
  | [], _, _, h => by cases h
  | _ :: _, hs, v, h => by
    obtain ⟨h₁, h₂⟩ := seesAll_cons hs
    rcases List.mem_cons.1 h with rfl | h
    · exact h₁
    · exact seesAll_mem h₂ v h

theorem seesAll_of : ∀ {vs : List (Value M)}, (∀ v ∈ vs, K.sees v = true) → K.seesAll vs = true
  | [], _ => rfl
  | v :: vs, h => by simp only [Knowledge.seesAll, h v (.head _), seesAll_of fun w hw => h w (.tail _ hw), Bool.and_self]

/-- What is seen is nothing hidden. -/
theorem sees_hides (hF : F.Knows K) {v : Value M} (h : K.sees v = true) : F.hides v = false := by
  cases v <;> first
    | rfl
    | exact hF.hides (not_hidden h)

/-- The addresses in a value, but those of unknowns (`Val.refs`). -/
def Knowledge.refs (K : Knowledge M.toSorts) (v : Value M) : List Ref := K.addRefs v []
/-- The same of some values (`Val.refsOfList`). -/
def Knowledge.refsOfList (K : Knowledge M.toSorts) (vs : List (Value M)) : List Ref := K.addRefsOfList vs []

mutual
theorem addRefs_val (hF : F.Knows K) : ∀ {v : Value M}, K.sees v = true → ∀ acc : List Ref, (F.val v).addRefs (acc.map F.addr) = (K.addRefs v acc).map F.addr
  | .sym r, hs, acc => by
    have hs : (match K.shape r with | some s => s.hasKind | none => true) = true := hs
    rw [Knowledge.addRefs]
    split
    · next h => rw [hF.sym h]; rfl
    · next s h =>
      rw [h] at hs
      have hv := hF.val_has (v := .sym r) h
      revert hv
      generalize F.val (.sym r) = v
      intro hv
      cases hv <;> first
        | rfl
        | cases hs
  | .completion t v w, hs, acc => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 (show (K.sees v && K.sees w) = true from hs)
    rw [Filling.val, Val.addRefs, addRefs_val hF h₂ acc, addRefs_val hF h₁, Knowledge.addRefs]
  | .closure a vs, hs, acc => by rw [Filling.val, Val.addRefs, F.vals_eq, addRefsOfList_val hF (show K.seesAll vs = true from hs) acc, Knowledge.addRefs]
  | .rest vs, hs, acc => by rw [Filling.val, Val.addRefs, F.vals_eq, addRefsOfList_val hF (show K.seesAll vs = true from hs) acc, Knowledge.addRefs]
  | .prop o k, hs, acc => by rw [Filling.val, Val.addRefs, addRefs_val hF (show K.sees k = true from hs) acc, Knowledge.addRefs]; rfl
  | .obj _, _, _ | .list _, _, _ | .record _, _, _ | .node _ _, _, _ | .undefined, _, _ | .null, _, _ | .bool _, _, _ | .str _, _, _ | .num _, _, _ | .big _, _, _ | .math _, _, _
  | .enum _, _, _ | .alg _, _, _ | .text _, _, _ | .charSet _, _, _ | .interval _ _ _, _, _ | .absent, _, _ => by
    simp only [Filling.val, Val.addRefs, Knowledge.addRefs, List.map_cons]
  | .real x, hs, _ => by rcases F.real_cases (sees_hides hF (v := .real x) hs) with e | ⟨_, e⟩ <;> rw [e] <;> rfl
theorem addRefsOfList_val (hF : F.Knows K) : ∀ {vs : List (Value M)}, K.seesAll vs = true → ∀ acc : List Ref,
    Val.addRefsOfList (vs.map F.val) (acc.map F.addr) = (K.addRefsOfList vs acc).map F.addr
  | [], _, _ => rfl
  | v :: vs, hs, acc => by
    obtain ⟨h₁, h₂⟩ := seesAll_cons hs
    rw [List.map_cons, Val.addRefsOfList, addRefs_val hF h₁ acc, addRefsOfList_val hF h₂, Knowledge.addRefsOfList]
end

theorem refs_val (hF : F.Knows K) {v : Value M} (hs : K.sees v = true) : (F.val v).refs = (K.refs v).map F.addr := addRefs_val hF hs []
theorem refsOfList_val (hF : F.Knows K) {vs : List (Value M)} (hs : K.seesAll vs = true) : Val.refsOfList (vs.map F.val) = (K.refsOfList vs).map F.addr :=
  addRefsOfList_val hF hs []

/-- Addresses that are found go in front. -/
theorem append_val (hF : F.Knows K) {v : Value M} (hs : K.sees v = true) (acc : List Ref) : (F.val v).refs ++ acc.map F.addr = (K.addRefs v acc).map F.addr :=
  (Val.addRefs_eq _ _).symm.trans (addRefs_val hF hs acc)

/-! ## What is kept -/

/-- The addresses in some fields that keep their values (`Garbage.addFields`). -/
def Knowledge.addFields (K : Knowledge M.toSorts) : List (Name × Value M) → (acc : List Ref) → List Ref
  | [], acc => acc
  | (f, v) :: fs, acc => K.addFields fs (match Garbage.isWeak f with | true => acc | false => K.addRefs v acc)

/-- The addresses in the first `n` elements at an address (`Garbage.addElems`). -/
def Knowledge.addElems (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) : (n : Nat) → (acc : List Ref) → List Ref
  | 0, acc => acc
  | n + 1, acc => K.addElems σ r n (match M.elem σ r n with | some v => K.addRefs v acc | none => acc)

/-- The addresses in some properties (`Garbage.addProps`). No key is an unknown. -/
def Knowledge.addProps (K : Knowledge M.toSorts) : List (Key M.toSorts × Property M.toSorts) → (acc : List Ref) → List Ref
  | [], acc => acc
  | (k, p) :: ps, acc => K.addProps ps (k.val.addRefs (match p with | .data v .. => K.addRefs v.val acc | .accessor g s .. => K.addRefs g.val (K.addRefs s.val acc)))

/-- The addresses in some bindings (`Garbage.addBindings`). -/
def Knowledge.addBindings (K : Knowledge M.toSorts) : List (M.Str × Binding M.toSorts) → (acc : List Ref) → List Ref
  | [], acc => acc
  | (_, b) :: bs, acc => K.addBindings bs (match b with | .direct v .. => K.addRefs v.val acc | .uninitialized .. => acc | .indirect m _ => K.addRefs m acc)

/-- The addresses in some activations (`Garbage.addFrames`). -/
def Knowledge.addFrames (K : Knowledge M.toSorts) : List (Frame M.toSorts) → (acc : List Ref) → List Ref
  | [], acc => acc
  | f :: fs, acc => K.addFrames fs (match f with | .alg _ _ L _ => K.addRefsOfList L.toList acc | .resumed c _ => c :: acc)

/-- What is kept alive by what is at an address (`Garbage.kept`). -/
def Knowledge.kept (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (r : Ref) (acc : List Ref) : List Ref :=
  match Garbage.isForeign home σ r with
  | true => acc
  | false => K.addFields (M.fields σ r) <| K.addElems σ r (M.length σ r) <| K.addProps (M.props σ r) <| K.addBindings (M.bindings σ r) <| K.addFrames (M.suspended σ r) acc

/-- Whether all addresses in the fields that keep their values are known. -/
def Knowledge.seesField (K : Knowledge M.toSorts) (p : Name × Value M) : Bool := K.sees p.2 || Garbage.isWeak p.1

/-- The same of the first `n` elements at an address. -/
def Knowledge.seesElems (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) : (n : Nat) → Bool
  | 0 => true
  | n + 1 => match (match M.elem σ r n with | some v => K.sees v | none => true) with
    | true => K.seesElems σ r n
    | false => false

def Knowledge.seesProperty (K : Knowledge M.toSorts) : Property M.toSorts → Bool
  | .data v .. => K.sees v.val
  | .accessor g s .. => K.sees g.val && K.sees s.val

def Knowledge.seesBinding (K : Knowledge M.toSorts) : Binding M.toSorts → Bool
  | .direct v .. => K.sees v.val
  | .uninitialized .. => true
  | .indirect m _ => K.sees m

def Knowledge.seesFrame (K : Knowledge M.toSorts) : Frame M.toSorts → Bool
  | .alg _ _ L _ => K.seesAll L.toList
  | .resumed .. => true

/-- Whether all addresses that something at an address keeps alive are known, and whether it is another agent's. They aren't where the store doesn't say which properties there are, or what is in
some fields. -/
def Knowledge.seesKept (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (r : Ref) : Bool :=
  K.sees (M.field σ r n%"AgentSignifier") && !K.hides r && (Garbage.isForeign home σ r || K.saysAll r && (M.fields σ r).all K.seesField && K.seesElems σ r (M.length σ r) &&
    (M.props σ r).all (fun p => K.seesProperty p.2) && (M.bindings σ r).all (fun p => K.seesBinding p.2) && (M.suspended σ r).all K.seesFrame)

theorem addFields_val (hF : F.Knows K) : ∀ {fs : List (Name × Value M)}, fs.all K.seesField = true → ∀ acc : List Ref,
    Garbage.addFields (F.fields fs) (acc.map F.addr) = (K.addFields fs acc).map F.addr
  | [], _, _ => rfl
  | (f, v) :: fs, hs, acc => by
    obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.1 hs
    show Garbage.addFields (F.fields fs) (match Garbage.isWeak f with | true => acc.map F.addr | false => (F.val v).addRefs (acc.map F.addr)) = _
    unfold Knowledge.addFields
    cases hw : Garbage.isWeak f with
    | true => exact addFields_val hF hs acc
    | false =>
      rw [Knowledge.seesField, hw, Bool.or_false] at hv
      simp only [addRefs_val hF hv acc]; exact addFields_val hF hs _

theorem addElems_val (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) : ∀ {n : Nat}, K.seesElems σ r n = true → ∀ acc : List Ref,
    Garbage.addElems τ (F.addr r) n (acc.map F.addr) = (K.addElems σ r n acc).map F.addr
  | 0, _, _ => rfl
  | n + 1, hs, acc => by
    unfold Knowledge.seesElems at hs
    unfold Garbage.addElems Knowledge.addElems
    rw [h.elem r n hR]
    revert hs
    cases M.elem σ r n with
    | none => exact fun hs => addElems_val h hF hR r hs acc
    | some v =>
      simp only [Option.map_some]
      cases hv : K.sees v with
      | true => intro hs; simp only [addRefs_val hF hv acc]; exact addElems_val h hF hR r hs _
      | false => exact nofun

theorem keyRefs_val (k : Key M.toSorts) (acc : List Ref) : (F.key k).val.addRefs (acc.map F.addr) = (k.val.addRefs acc).map F.addr := by cases k <;> rfl

theorem addProps_val (hF : F.Knows K) : ∀ {ps : List (Key M.toSorts × Property M.toSorts)}, (ps.all fun p => K.seesProperty p.2) = true → ∀ acc : List Ref,
    Garbage.addProps (ps.map fun p => (F.key p.1, F.property p.2)) (acc.map F.addr) = (K.addProps ps acc).map F.addr
  | [], _, _ => rfl
  | (k, p) :: ps, hs, acc => by
    obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.1 hs
    have hp : (F.property p).addRefs (acc.map F.addr) =
        (match (generalizing := false) p with | .data v .. => K.addRefs v.val acc | .accessor g s .. => K.addRefs g.val (K.addRefs s.val acc) : List Ref).map F.addr := by
      cases p with
      | data v w e c => exact addRefs_val hF (v := v.val) hv acc
      | accessor g s e c =>
        obtain ⟨hg, hv⟩ := Bool.and_eq_true_iff.1 (show (K.sees g.val && K.sees s.val) = true from hv)
        simp only [Filling.property, Property.addRefs, Filling.lang, addRefs_val hF hg, addRefs_val hF hv]
    simp only [List.map_cons, Garbage.addProps, hp, keyRefs_val, addProps_val hF hs, Knowledge.addProps]

theorem addBindings_val (hF : F.Knows K) : ∀ {bs : List (M.Str × Binding M.toSorts)}, (bs.all fun p => K.seesBinding p.2) = true → ∀ acc : List Ref,
    Garbage.addBindings (bs.map fun p => (p.1, F.binding p.2)) (acc.map F.addr) = (K.addBindings bs acc).map F.addr
  | [], _, _ => rfl
  | (_, b) :: bs, hs, acc => by
    obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.1 hs
    have hb : (F.binding b).refs ++ acc.map F.addr =
        (match (generalizing := false) b with | .direct v .. => K.addRefs v.val acc | .uninitialized .. => acc | .indirect m _ => K.addRefs m acc : List Ref).map F.addr := by
      cases b with
      | direct v m s d => exact append_val hF (v := v.val) hv acc
      | uninitialized m s d => rfl
      | indirect m n => exact append_val hF (v := m) hv acc
    simp only [List.map_cons, Garbage.addBindings, hb, addBindings_val hF hs, Knowledge.addBindings]

theorem addFrames_val (hF : F.Knows K) : ∀ {fs : List (Frame M.toSorts)}, fs.all K.seesFrame = true → ∀ acc : List Ref,
    Garbage.addFrames (fs.map F.frame) (acc.map F.addr) = (K.addFrames fs acc).map F.addr
  | [], _, _ => rfl
  | f :: fs, hs, acc => by
    obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.1 hs
    have hf : (F.frame f).refs ++ acc.map F.addr = (match (generalizing := false) f with | .alg _ _ L _ => K.addRefsOfList L.toList acc | .resumed c _ => c :: acc : List Ref).map F.addr := by
      cases f with
      | alg id pc L d => exact (Val.addRefsOfList_eq _ _).symm.trans (addRefsOfList_val hF (vs := L.toList) hv acc)
      | resumed c d => rfl
    simp only [List.map_cons, Garbage.addFrames, hf, addFrames_val hF hs, Knowledge.addFrames]

theorem isForeign_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) {r : Ref} (hs : K.sees (M.field σ r n%"AgentSignifier") = true) :
    Garbage.isForeign home τ (F.addr r) = Garbage.isForeign home σ r := by
  have seen := sees_hides hF hs
  unfold Garbage.isForeign
  rw [h.plain r _ hR]
  revert seen
  generalize M.field σ r n%"AgentSignifier" = v
  intro seen
  by_kind v seen

theorem kept_val (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) {r : Ref} (hs : K.seesKept home σ r = true) (acc : List Ref) :
    Garbage.kept home τ (F.addr r) (acc.map F.addr) = (K.kept home σ r acc).map F.addr := by
  obtain ⟨ha, hs⟩ := Bool.and_eq_true_iff.1 hs
  obtain ⟨ha, hn⟩ := Bool.and_eq_true_iff.1 ha
  unfold Garbage.kept Knowledge.kept
  rw [isForeign_eq h hF hR home ha]
  cases hf : Garbage.isForeign home σ r with
  | true => rfl
  | false =>
    rw [hf, Bool.false_or] at hs
    simp only [Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := hs
    simp only [h.suspended r hR, addFrames_val hF h₅, h.bindings r hR (hF.saysAll h₀), addBindings_val hF h₄, h.props r hR (hF.saysAll h₀), addProps_val hF h₃, h.length r hR, addElems_val h hF hR r h₂,
      h.fields r hR (hF.hidesNot (by simpa only [Bool.not_eq_true'] using hn)), addFields_val hF h₁]

/-- What keeps something alive hides no field. -/
theorem seesKept_said (hF : F.Knows K) {home : Name} {r : Ref} (hs : K.seesKept home σ r = true) : F.secret r = false :=
  hF.hidesNot (by simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hs).1).2)

/-! ## Sets of addresses -/

/-- The same set of addresses, each where it is with the unknowns filled in, and the same values wait for the others. -/
structure MarksFilled (F : Filling M.toSorts) (m m' : Garbage.Marks M) : Prop where
  ok : m.Ok
  ok' : m'.Ok
  has : ∀ r, m'.has (F.addr r) = m.has r
  waiting : ∀ r, m'.waiting (F.addr r) = (m.waiting r).map F.val

/-- Whether one of the addresses in a value is in the set (`Garbage.Marks.hasAny`). -/
def Knowledge.hasAny (K : Knowledge M.toSorts) (m : Garbage.Marks M) (v : Value M) : Bool := (K.refs v).any m.has

theorem addr_eq_iff (alone : ∀ r, F.shared r = false) (r s : Ref) : F.addr r = F.addr s ↔ r = s := ⟨F.addr_alone (alone s), congrArg _⟩

namespace MarksFilled

variable {m m' : Garbage.Marks M}

theorem new (σ τ : M.Store) : MarksFilled F (.new σ) (.new τ) := by
  obtain ⟨hok, hat⟩ := Garbage.Marks.new_spec (M := M) σ
  obtain ⟨hok', hat'⟩ := Garbage.Marks.new_spec (M := M) τ
  refine ⟨hok, hok', fun r => ?_, fun r => ?_⟩
  · unfold Garbage.Marks.has; rw [hat, hat']
  · unfold Garbage.Marks.waiting; rw [hat, hat']; rfl

theorem add (hm : MarksFilled F m m') (alone : ∀ r, F.shared r = false) (r : Ref) : MarksFilled F (m.add r) (m'.add (F.addr r)) := by
  obtain ⟨hok, hh, hw⟩ := Garbage.Marks.add_spec hm.ok r
  obtain ⟨hok', hh', hw'⟩ := Garbage.Marks.add_spec hm.ok' (F.addr r)
  refine ⟨hok, hok', fun s => ?_, fun s => ?_⟩
  · rw [Bool.eq_iff_iff, hh', hh, addr_eq_iff alone, hm.has]
  · rw [hw', hw]
    by_cases hs : s = r
    · rw [ite_eq_left (congrArg _ hs), ite_eq_left hs]; rfl
    · rw [ite_eq_right (fun e => hs (F.addr_alone (alone r) e)), ite_eq_right hs]; exact hm.waiting s

theorem wait (hm : MarksFilled F m m') (alone : ∀ r, F.shared r = false) {r : Ref} (hr : m.has r = false) (v : Value M) : MarksFilled F (m.wait r v) (m'.wait (F.addr r) (F.val v)) := by
  obtain ⟨hok, hh, hw⟩ := Garbage.Marks.wait_spec hm.ok hr v
  obtain ⟨hok', hh', hw'⟩ := Garbage.Marks.wait_spec hm.ok' ((hm.has r).trans hr) (F.val v)
  refine ⟨hok, hok', fun s => by rw [hh', hh, hm.has], fun s => ?_⟩
  rw [hw', hw]
  by_cases hs : s = r
  · rw [ite_eq_left (congrArg _ hs), ite_eq_left hs, hm.waiting]; rfl
  · rw [ite_eq_right (fun e => hs (F.addr_alone (alone r) e)), ite_eq_right hs]; exact hm.waiting s

theorem addAll (alone : ∀ r, F.shared r = false) : ∀ (rs : List Ref) {m m' : Garbage.Marks M}, MarksFilled F m m' → MarksFilled F (m.addAll rs) (m'.addAll (rs.map F.addr))
  | [], _, _, hm => hm
  | r :: rs, _, _, hm => addAll alone rs (hm.add alone r)

theorem hasAny (hF : F.Knows K) (hm : MarksFilled F m m') {v : Value M} (hs : K.sees v = true) : m'.hasAny (F.val v) = K.hasAny m v := by
  unfold Garbage.Marks.hasAny Knowledge.hasAny
  rw [refs_val hF hs, List.any_map]
  exact congrArg (List.any _) (funext hm.has)

end MarksFilled

/-! ## The search -/

/-- The Records that are the entries of a WeakMap (`Garbage.entriesOf`). -/
def Knowledge.entriesOf (K : Knowledge M.toSorts) (σ : M.Store) (map : Ref) : List Ref :=
  match M.field σ map n%"WeakMapData" with
  | .list es => K.refsOfList (M.elems σ es)
  | _ => []

/-- Whether all addresses in the entries of a WeakMap are known. -/
def Knowledge.seesEntries (K : Knowledge M.toSorts) (σ : M.Store) (map : Ref) : Bool :=
  match M.field σ map n%"WeakMapData" with
  | .list es => K.seesAll (M.elems σ es) && (K.refsOfList (M.elems σ es)).all fun p => K.sees (M.field σ p n%"Key") && K.sees (M.field σ p n%"Value")
  | v => K.sees v

/-- The address of the key and the value of each entry of a WeakMap (`Garbage.pairsOf`). -/
def Knowledge.pairsOf (K : Knowledge M.toSorts) (σ : M.Store) (map : Ref) : List (Ref × Value M) :=
  (K.entriesOf σ map).flatMap fun p => (K.refs (M.field σ p n%"Key")).map fun k => (k, M.field σ p n%"Value")

/-- Follows the value of each entry whose key was found, and lets the others wait (`Garbage.addPairs`). -/
def Knowledge.addPairs (K : Knowledge M.toSorts) : List (Ref × Value M) → Garbage.Marks M → (todo : List Ref) → Garbage.Marks M × List Ref
  | [], m, todo => (m, todo)
  | (k, v) :: ps, m, todo => match m.has k with
    | true => K.addPairs ps m (K.addRefs v todo)
    | false => K.addPairs ps (m.wait k v) todo

/-- Whether a value can be held weakly: an object, or a Symbol that is no unknown. -/
def Knowledge.isTarget (K : Knowledge M.toSorts) : Value M → Bool
  | .obj _ => true
  | .sym r => (K.shape r).isNone
  | _ => false

/-- What an address holds weakly (`Garbage.held`). -/
def Knowledge.held (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) : List (Value M) :=
  (M.field σ r n%"WeakRefTarget" :: Garbage.elemsOf σ (M.field σ r n%"WeakSetData") ++ (K.entriesOf σ r).map fun p => M.field σ p n%"Key").filter K.isTarget

/-- Whether all that an address holds weakly is known. -/
def Knowledge.seesHeld (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) : Bool :=
  K.sees (M.field σ r n%"WeakRefTarget") && K.sees (M.field σ r n%"WeakSetData") && K.seesAll (Garbage.elemsOf σ (M.field σ r n%"WeakSetData")) && K.seesEntries σ r

/-- Finds everything that can be reached from `todo`, also through what is held weakly where `stays` says so (`Garbage.search`). It stops at an unknown that can be an object. -/
def Knowledge.search (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (stays : Value M → Bool) : (fuel : Nat) → (todo : List Ref) → Garbage.Found M → Except Fault (Garbage.Found M)
  | _, [], { marks, holders, later := [] } => .ok { marks, holders }
  | 0, _, _ => .error (.limit n%"garbage")
  | n + 1, [], { marks, holders, later } => K.search home σ stays n later { marks, holders }
  | n + 1, r :: todo, { marks, holders, later } => match marks.has r with
    | true => K.search home σ stays n todo { marks, holders, later }
    | false => match K.seesKept home σ r && K.seesAll (marks.waiting r) with
      | false => .error unknownFault
      | true =>
        let todo := K.kept home σ r (K.addRefsOfList (marks.waiting r) todo)
        let marks := marks.add r
        match Garbage.isHolder σ r with
        | true => match K.seesHeld σ r with
          | true => match K.addPairs (K.pairsOf σ r) marks todo with
            | (marks, todo) => K.search home σ stays n todo { marks, holders := r :: holders, later := K.addRefsOfList ((K.held σ r).filter stays) later }
          | false => .error unknownFault
        | false => K.search home σ stays n todo { marks, holders, later }

/-- Finds everything that can be reached when what `stays` says yes to isn't taken (`Garbage.staying`). -/
def Knowledge.reachedOr (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (roots : List Ref) (stays : Value M → Bool) : Except Fault (Garbage.Found M) :=
  K.search home σ stays 1000000000000 roots { marks := .new σ }

/-- Finds everything that is alive (`Garbage.reached`). -/
def Knowledge.reached (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (roots : List Ref) : Except Fault (Garbage.Found M) := K.reachedOr home σ roots fun _ => false

theorem entriesOf_val (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {map : Ref} (hs : K.seesEntries σ map = true) :
    Garbage.entriesOf τ (F.addr map) = (K.entriesOf σ map).map F.addr := by
  unfold Knowledge.seesEntries at hs
  unfold Garbage.entriesOf Knowledge.entriesOf
  rw [h.plain map _ hR]
  revert hs
  cases M.field σ map n%"WeakMapData" with
  | list es => intro hs; simp only [Filling.val, h.elems es hR, refsOfList_val hF (Bool.and_eq_true_iff.1 hs).1]
  | sym r => intro _; by_unknown
  | real x => intro hs; by_real (sees_hides hF (v := .real x) hs)
  | _ => exact fun _ => rfl

/-- What is known of an entry when all addresses in the entries are. -/
theorem seesEntries_entry {map : Ref} (hs : K.seesEntries σ map = true) {p : Ref} (hp : p ∈ K.entriesOf σ map) :
    K.sees (M.field σ p n%"Key") = true ∧ K.sees (M.field σ p n%"Value") = true := by
  unfold Knowledge.seesEntries at hs
  unfold Knowledge.entriesOf at hp
  revert hs hp
  cases M.field σ map n%"WeakMapData" with
  | list es => exact fun hs hp => Bool.and_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 hs).2 p hp)
  | _ => exact fun _ hp => by cases hp

/-- The key and the value of an entry, each as it is with the unknowns filled in. -/
def Filling.pair (F : Filling M.toSorts) (p : Ref × Value M) : Ref × Value M := (F.addr p.1, F.val p.2)

theorem flatMap_eq {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by simp only [List.flatMap_cons, h a (.head _), flatMap_eq fun b hb => h b (.tail _ hb)]

theorem pairsOf_val (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {map : Ref} (hs : K.seesEntries σ map = true) : Garbage.pairsOf τ (F.addr map) = (K.pairsOf σ map).map F.pair := by
  unfold Garbage.pairsOf Knowledge.pairsOf
  rw [entriesOf_val h hF hR hs, List.flatMap_map, List.map_flatMap]
  refine flatMap_eq fun p hp => ?_
  rw [h.plain p _ hR, h.plain p _ hR, refs_val hF (seesEntries_entry hs hp).1, List.map_map, List.map_map]
  rfl

theorem pairsOf_seen {map : Ref} (hs : K.seesEntries σ map = true) : ∀ p ∈ K.pairsOf σ map, K.sees p.2 = true := by
  intro p hp
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp
  exact (seesEntries_entry hs hq).2

theorem isHolder_eq (h : Fills M F R) (hR : R σ τ) (r : Ref) (hn : F.secret r = false) : Garbage.isHolder τ (F.addr r) = Garbage.isHolder σ r := by
  unfold Garbage.isHolder
  rw [h.fields r hR hn, Filling.fields, List.any_map]
  rfl

theorem addPairs_filled (hF : F.Knows K) (alone : ∀ r, F.shared r = false) : ∀ {ps : List (Ref × Value M)}, (∀ p ∈ ps, K.sees p.2 = true) → ∀ (todo : List Ref) {m m' : Garbage.Marks M}, MarksFilled F m m' →
    MarksFilled F (K.addPairs ps m todo).1 (Garbage.addPairs (ps.map F.pair) m' (todo.map F.addr)).1 ∧
      (Garbage.addPairs (ps.map F.pair) m' (todo.map F.addr)).2 = (K.addPairs ps m todo).2.map F.addr
  | [], _, _, _, _, hm => ⟨hm, rfl⟩
  | (k, v) :: ps, hs, todo, m, m', hm => by
    have rest := fun p hp => hs p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, Filling.pair, Garbage.addPairs, Knowledge.addPairs, hm.has]
    cases hk : m.has k with
    | true => simp only [addRefs_val hF (hs (k, v) (.head _))]; exact addPairs_filled hF alone rest _ hm
    | false => exact addPairs_filled hF alone rest todo (hm.wait alone hk v)

theorem isTarget_eq (hF : F.Knows K) {v : Value M} (hs : K.sees v = true) : Garbage.isTarget (F.val v) = K.isTarget v := by
  cases v with
  | sym r =>
    show Garbage.isTarget (F.val (.sym r)) = (K.shape r).isNone
    have hs : (match K.shape r with | some s => s.hasKind | none => true) = true := hs
    cases h : K.shape r with
    | none => rw [hF.sym h]; rfl
    | some s =>
      rw [h] at hs
      have hv := hF.val_has (v := .sym r) h
      revert hv
      generalize F.val (.sym r) = v
      intro hv
      cases hv <;> first
        | rfl
        | cases hs
  | real x => by_real (sees_hides hF hs)
  | _ => rfl

theorem elemsOf_val (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {v : Value M} (hs : K.sees v = true) : Garbage.elemsOf τ (F.val v) = (Garbage.elemsOf σ v).map F.val := by
  cases v with
  | list l => exact h.elems l hR
  | sym r => by_unknown
  | real x => by_real (sees_hides hF hs)
  | _ => rfl

/-- All that is held weakly, before those values are left out that can't be. -/
theorem seesHeld_all {r : Ref} (hs : K.seesHeld σ r = true) :
    ∀ v ∈ M.field σ r n%"WeakRefTarget" :: Garbage.elemsOf σ (M.field σ r n%"WeakSetData") ++ (K.entriesOf σ r).map fun p => M.field σ p n%"Key", K.sees v = true := by
  simp only [Knowledge.seesHeld, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨h₁, _⟩, h₃⟩, h₄⟩ := hs
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · rcases List.mem_cons.1 hv with rfl | hv
    · exact h₁
    · exact seesAll_mem h₃ v hv
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    exact (seesEntries_entry h₄ hp).1

theorem held_val (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {r : Ref} (hs : K.seesHeld σ r = true) : Garbage.held τ (F.addr r) = (K.held σ r).map F.val := by
  have seen := seesHeld_all hs
  simp only [Knowledge.seesHeld, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨_, h₂⟩, _⟩, h₄⟩ := hs
  unfold Garbage.held Knowledge.held
  have key : ((K.entriesOf σ r).map F.addr).map (fun p => M.field τ p n%"Key") = ((K.entriesOf σ r).map fun p => M.field σ p n%"Key").map F.val := by
    rw [List.map_map, List.map_map]
    exact congrArg (List.map · _) (funext fun p => h.plain p _ hR)
  rw [h.plain r _ hR, h.plain r _ hR, elemsOf_val h hF hR h₂, entriesOf_val h hF hR h₄, key, ← List.map_cons, ← List.map_append, List.filter_map]
  refine congrArg (List.map F.val) (List.filter_congr fun v hv => ?_)
  exact isTarget_eq hF (seen v hv)

/-- What is held weakly and stays is the same in both, when both say the same of what is seen. -/
theorem stays_val (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {stays stays' : Value M → Bool} (hy : ∀ v, K.sees v = true → stays' (F.val v) = stays v) {r : Ref} (hs : K.seesHeld σ r = true) :
    (Garbage.held τ (F.addr r)).filter stays' = ((K.held σ r).filter stays).map F.val ∧ K.seesAll ((K.held σ r).filter stays) = true := by
  have seen (v : Value M) (hv : v ∈ K.held σ r) : K.sees v = true := seesHeld_all hs v (List.mem_filter.1 hv).1
  refine ⟨?_, seesAll_of fun v hv => seen v (List.mem_filter.1 hv).1⟩
  rw [held_val h hF hR hs, List.filter_map]
  exact congrArg (List.map F.val) (List.filter_congr fun v hv => hy v (seen v hv))

/-- Two searches found the same, each thing where it is. -/
structure FoundFilled (F : Filling M.toSorts) (f f' : Garbage.Found M) : Prop where
  marks : MarksFilled F f.marks f'.marks
  holders : f'.holders = f.holders.map F.addr
  later : f'.later = f.later.map F.addr

section
variable {stays stays' : Value M → Bool} (hy : ∀ v, K.sees v = true → stays' (F.val v) = stays v)
include hy

theorem search_filled (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.shared r = false) (hR : R σ τ) (home : Name) : ∀ (n : Nat) (todo : List Ref) {f f' g : Garbage.Found M}, FoundFilled F f f' →
    K.search home σ stays n todo f = .ok g → ∃ g', Garbage.search home τ stays' n (todo.map F.addr) f' = some g' ∧ FoundFilled F g g'
  | n, [], ⟨m, hold, []⟩, ⟨m', hold', later'⟩, g, hf, hs => by
    obtain rfl : later' = [] := hf.later
    obtain rfl : (⟨m, hold, []⟩ : Garbage.Found M) = g := by cases n <;> simpa [Knowledge.search] using hs
    exact ⟨⟨m', hold', []⟩, by cases n <;> simp [Garbage.search], hf⟩
  | 0, [], ⟨_, _, _ :: _⟩, _, _, _, hs => by simp [Knowledge.search] at hs
  | 0, _ :: _, _, _, _, _, hs => by simp [Knowledge.search] at hs
  | n + 1, [], ⟨m, hold, s :: later⟩, ⟨m', hold', later'⟩, g, hf, hs => by
    obtain rfl : later' = (s :: later).map F.addr := hf.later
    obtain ⟨g', hg', hgg⟩ := search_filled h hF alone hR home n (s :: later) (f := ⟨m, hold, []⟩) (f' := ⟨m', hold', []⟩) ⟨hf.marks, hf.holders, rfl⟩ (by simpa [Knowledge.search] using hs)
    exact ⟨g', by simpa [Garbage.search] using hg', hgg⟩
  | n + 1, r :: todo, ⟨m, hold, later⟩, ⟨m', hold', later'⟩, g, hf, hs => by
    have hm : MarksFilled F m m' := hf.marks
    have hh : hold' = hold.map F.addr := hf.holders
    have hl : later' = later.map F.addr := hf.later
    unfold Knowledge.search at hs
    rw [List.map_cons]
    unfold Garbage.search
    rw [hm.has]
    cases hr : m.has r with
    | true =>
      rw [hr] at hs
      exact search_filled h hF alone hR home n todo hf hs
    | false =>
      rw [hr] at hs
      simp only at hs ⊢
      split at hs
      · cases hs
      next seen =>
      obtain ⟨hk, hw⟩ := Bool.and_eq_true_iff.1 seen
      rw [hm.waiting, addRefsOfList_val hF hw, kept_val h hF hR home hk, isHolder_eq h hR r (seesKept_said hF hk)]
      generalize K.kept home σ r (K.addRefsOfList (m.waiting r) todo) = next at hs ⊢
      cases hi : Garbage.isHolder σ r with
      | false =>
        rw [hi] at hs
        exact search_filled h hF alone hR home n next ⟨hm.add alone r, hh, hl⟩ hs
      | true =>
        rw [hi] at hs
        simp only at hs ⊢
        split at hs
        · next hd =>
          have he : K.seesEntries σ r = true := (Bool.and_eq_true_iff.1 hd).2
          obtain ⟨hw', seen'⟩ := stays_val h hF hR hy hd
          rw [pairsOf_val h hF hR he, hw', hl, addRefsOfList_val hF seen']
          obtain ⟨hp, ht⟩ := addPairs_filled hF alone (pairsOf_seen he) next (hm.add alone r)
          rw [ht]
          exact search_filled h hF alone hR home n _ ⟨hp, by rw [hh]; rfl, rfl⟩ hs
        · cases hs

theorem staying_filled (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.shared r = false) (hR : R σ τ) (home : Name) (roots : List Ref) {g : Garbage.Found M} (hs : K.reachedOr home σ roots stays = .ok g) :
    ∃ g', Garbage.staying home τ (roots.map F.addr) stays' = some g' ∧ FoundFilled F g g' := search_filled hy h hF alone hR home _ roots ⟨.new σ τ, rfl, rfl⟩ hs

end

theorem reached_filled (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.shared r = false) (hR : R σ τ) (home : Name) (roots : List Ref) {g : Garbage.Found M} (hs : K.reached home σ roots = .ok g) :
    ∃ g', Garbage.reached home τ (roots.map F.addr) = some g' ∧ FoundFilled F g g' := staying_filled (fun _ _ => rfl) h hF alone hR home roots hs

/-! ## Where nothing is unknown, the search stops where the machine's does -/

section
variable (σ : M.Store)

mutual
theorem sees_nothing : ∀ v : Value M, (Knowledge.nothing : Knowledge M.toSorts).sees v = true
  | .completion _ v w => by simp only [Knowledge.sees, sees_nothing v, sees_nothing w, Bool.and_self]
  | .closure _ vs | .rest vs => by simp only [Knowledge.sees, seesAll_nothing vs]
  | .prop _ k => by simp only [Knowledge.sees, sees_nothing k]
  | .sym _ | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _
  | .real _ | .charSet _ | .interval _ _ _ | .absent => hasKind_none _
theorem seesAll_nothing : ∀ vs : List (Value M), (Knowledge.nothing : Knowledge M.toSorts).seesAll vs = true
  | [] => rfl
  | v :: vs => by simp only [Knowledge.seesAll, sees_nothing v, seesAll_nothing vs, Bool.and_self]
end

theorem seesElems_nothing (r : Ref) : ∀ n : Nat, (Knowledge.nothing : Knowledge M.toSorts).seesElems σ r n = true
  | 0 => rfl
  | n + 1 => by
    unfold Knowledge.seesElems
    cases M.elem σ r n with
    | none => exact seesElems_nothing r n
    | some v => simp only [sees_nothing]; exact seesElems_nothing r n

theorem seesFrame_nothing (f : Frame M.toSorts) : (Knowledge.nothing : Knowledge M.toSorts).seesFrame f = true := by
  cases f with
  | alg => exact seesAll_nothing _
  | resumed => rfl

theorem seesKept_nothing (home : Name) (r : Ref) : (Knowledge.nothing : Knowledge M.toSorts).seesKept home σ r = true := by
  have fields : (M.fields σ r).all (Knowledge.nothing : Knowledge M.toSorts).seesField = true := List.all_eq_true.2 fun p _ => by rw [Knowledge.seesField, sees_nothing]; rfl
  have props : ((M.props σ r).all fun p => (Knowledge.nothing : Knowledge M.toSorts).seesProperty p.2) = true :=
    List.all_eq_true.2 fun p _ => by cases p.2 <;> simp only [Knowledge.seesProperty, sees_nothing, Bool.and_self]
  have bindings : ((M.bindings σ r).all fun p => (Knowledge.nothing : Knowledge M.toSorts).seesBinding p.2) = true :=
    List.all_eq_true.2 fun p _ => by cases p.2 <;> simp only [Knowledge.seesBinding, sees_nothing]
  have frames : (M.suspended σ r).all (Knowledge.nothing : Knowledge M.toSorts).seesFrame = true := List.all_eq_true.2 fun f _ => seesFrame_nothing f
  simp only [Knowledge.seesKept, sees_nothing, Knowledge.hides_nothing, Bool.not_false, show (Knowledge.nothing : Knowledge M.toSorts).saysAll r = true from rfl, fields, seesElems_nothing, props, bindings, frames, Bool.and_self, Bool.or_true]

theorem seesEntries_nothing (r : Ref) : (Knowledge.nothing : Knowledge M.toSorts).seesEntries σ r = true := by
  unfold Knowledge.seesEntries
  split
  · simp only [seesAll_nothing, sees_nothing, Bool.and_self, List.all_eq_true, implies_true, Bool.true_and]
  · exact sees_nothing _

theorem seesHeld_nothing (r : Ref) : (Knowledge.nothing : Knowledge M.toSorts).seesHeld σ r = true := by
  simp only [Knowledge.seesHeld, sees_nothing, seesAll_nothing, seesEntries_nothing, Bool.and_self]

end

section
variable {stays stays' : Value M → Bool} (hy : ∀ v, K.sees v = true → stays' (F.val v) = stays v)
include hy

/-- The machine's search stops when this one does because it has followed too many references. -/
theorem search_none (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.shared r = false) (hR : R σ τ) (home : Name) : ∀ (n : Nat) (todo : List Ref) {f f' : Garbage.Found M} {why : Fault}, FoundFilled F f f' →
    K.search home σ stays n todo f = .error why → F.fails why = true → why = .limit n%"garbage" ∧ Garbage.search home τ stays' n (todo.map F.addr) f' = none
  | n, [], ⟨_, _, []⟩, _, _, _, hs, _ => by cases n <;> simp [Knowledge.search] at hs
  | 0, [], ⟨_, _, s :: later⟩, ⟨_, _, later'⟩, _, hf, hs, _ => by
    obtain rfl : later' = (s :: later).map F.addr := hf.later
    simp only [Knowledge.search] at hs; cases hs; exact ⟨rfl, by simp [Garbage.search]⟩
  | 0, _ :: _, _, _, _, _, hs, _ => by simp only [Knowledge.search] at hs; cases hs; exact ⟨rfl, by simp [Garbage.search]⟩
  | n + 1, [], ⟨m, hold, s :: later⟩, ⟨m', hold', later'⟩, _, hf, hs, fails => by
    obtain rfl : later' = (s :: later).map F.addr := hf.later
    obtain ⟨e, none_⟩ := search_none h hF alone hR home n (s :: later) (f := ⟨m, hold, []⟩) (f' := ⟨m', hold', []⟩) ⟨hf.marks, hf.holders, rfl⟩ (by simpa [Knowledge.search] using hs) fails
    exact ⟨e, by simpa [Garbage.search] using none_⟩
  | n + 1, r :: todo, ⟨m, hold, later⟩, ⟨m', hold', later'⟩, _, hf, hs, fails => by
    have hm : MarksFilled F m m' := hf.marks
    have hh : hold' = hold.map F.addr := hf.holders
    have hl : later' = later.map F.addr := hf.later
    unfold Knowledge.search at hs
    rw [List.map_cons]
    unfold Garbage.search
    rw [hm.has]
    cases hr : m.has r with
    | true =>
      rw [hr] at hs
      exact search_none h hF alone hR home n todo hf hs fails
    | false =>
      rw [hr] at hs
      simp only at hs ⊢
      split at hs
      · next unseen =>
        cases hs
        rw [hF.both fails, seesKept_nothing, seesAll_nothing] at unseen; cases unseen
      next seen =>
      obtain ⟨hk, hw⟩ := Bool.and_eq_true_iff.1 seen
      rw [hm.waiting, addRefsOfList_val hF hw, kept_val h hF hR home hk, isHolder_eq h hR r (seesKept_said hF hk)]
      generalize K.kept home σ r (K.addRefsOfList (m.waiting r) todo) = next at hs ⊢
      cases hi : Garbage.isHolder σ r with
      | false =>
        rw [hi] at hs
        exact search_none h hF alone hR home n next ⟨hm.add alone r, hh, hl⟩ hs fails
      | true =>
        rw [hi] at hs
        simp only at hs ⊢
        split at hs
        · next hd =>
          have he : K.seesEntries σ r = true := (Bool.and_eq_true_iff.1 hd).2
          obtain ⟨hw', seen'⟩ := stays_val h hF hR hy hd
          rw [pairsOf_val h hF hR he, hw', hl, addRefsOfList_val hF seen']
          obtain ⟨hp, ht⟩ := addPairs_filled hF alone (pairsOf_seen he) next (hm.add alone r)
          rw [ht]
          exact search_none h hF alone hR home n _ ⟨hp, by rw [hh]; rfl, rfl⟩ hs fails
        · next unseen =>
          cases hs
          rw [hF.both fails, seesHeld_nothing] at unseen; cases unseen

theorem staying_none (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.shared r = false) (hR : R σ τ) (home : Name) (roots : List Ref) {why : Fault} (hs : K.reachedOr home σ roots stays = .error why)
    (fails : F.fails why = true) : why = .limit n%"garbage" ∧ Garbage.staying home τ (roots.map F.addr) stays' = none :=
  search_none hy h hF alone hR home _ roots (f := { marks := .new σ }) (f' := { marks := .new τ }) ⟨.new σ τ, rfl, rfl⟩ hs fails

end

theorem reached_none (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.shared r = false) (hR : R σ τ) (home : Name) (roots : List Ref) {why : Fault} (hs : K.reached home σ roots = .error why) (fails : F.fails why = true) :
    why = .limit n%"garbage" ∧ Garbage.reached home τ (roots.map F.addr) = none := staying_none (fun _ _ => rfl) h hF alone hR home roots hs fails

/-! ## What is held weakly -/

/-- Those of some values that have none of their addresses in a set, each once (`Garbage.others`). -/
def Knowledge.others (K : Knowledge M.toSorts) : List (Value M) → Garbage.Marks M → List (Value M)
  | [], _ => []
  | v :: vs, m => match K.hasAny m v with
    | true => K.others vs m
    | false => v :: K.others vs (m.addAll (K.refs v))

/-- What a collection can take: what isn't alive and is held weakly where a program could get to (`Garbage.garbage`). -/
def Knowledge.garbage (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (roots : List Ref) : Except Fault (List (Value M)) :=
  match K.reached home σ roots, K.reachedOr home σ roots fun _ => true with
  | .ok alive, .ok f => match f.holders.all (K.seesHeld σ) with
    | true => .ok (K.others (f.holders.reverse.flatMap (K.held σ)) alive.marks)
    | false => .error unknownFault
  | .error why, _ | _, .error why => .error why

theorem others_val (hF : F.Knows K) (alone : ∀ r, F.shared r = false) : ∀ {vs : List (Value M)}, (∀ v ∈ vs, K.sees v = true) → ∀ {m m' : Garbage.Marks M}, MarksFilled F m m' →
    Garbage.others (vs.map F.val) m' = (K.others vs m).map F.val
  | [], _, _, _, _ => rfl
  | v :: vs, hs, m, m', hm => by
    have hv := hs v (.head _)
    have rest := fun w hw => hs w (List.mem_cons_of_mem _ hw)
    simp only [List.map_cons, Garbage.others, Knowledge.others, hm.hasAny hF hv, refs_val hF hv]
    cases K.hasAny m v with
    | true => exact others_val hF alone rest hm
    | false => simp only [List.map_cons, others_val hF alone rest (hm.addAll alone (K.refs v))]

theorem garbage_filled (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.shared r = false) (hR : R σ τ) (home : Name) (roots : List Ref) {vs : List (Value M)} (hs : K.garbage home σ roots = .ok vs) :
    Garbage.garbage home τ (roots.map F.addr) = some (vs.map F.val) := by
  unfold Knowledge.garbage at hs
  unfold Garbage.garbage
  split at hs
  · next alive g ha hg =>
    split at hs <;> cases hs
    next seen =>
    have seen := fun r (hr : r ∈ g.holders.reverse) => List.all_eq_true.1 seen r (List.mem_reverse.1 hr)
    obtain ⟨alive', ha', hm, -, -⟩ := reached_filled h hF alone hR home roots ha
    obtain ⟨g', hg', -, hh, -⟩ := staying_filled (stays' := fun _ => true) (fun _ _ => rfl) h hF alone hR home roots hg
    have all : ∀ v ∈ g.holders.reverse.flatMap (K.held σ), K.sees v = true := by
      intro v hv
      obtain ⟨r, hr, hv⟩ := List.mem_flatMap.1 hv
      exact seesHeld_all (seen r hr) v (List.mem_filter.1 hv).1
    simp only [ha', hg']
    rw [hh, ← List.map_reverse, List.flatMap_map, ← others_val hF alone all hm, List.map_flatMap]
    exact congrArg (fun vs => some (Garbage.others vs _)) (flatMap_eq fun r hr => held_val h hF hR (seen r hr))
  · cases hs
  · cases hs

/-! ## The primitive -/

/-- What a run uses (`Garbage.roots`). -/
def Knowledge.roots (K : Knowledge M.toSorts) (callers : List (Frame M.toSorts)) (context : List Ref) (agent : Ref) : List Ref :=
  agent :: context ++ K.addFrames callers []

theorem roots_val (hF : F.Knows K) {callers : List (Frame M.toSorts)} (hs : callers.all K.seesFrame = true) (context : List Ref) (agent : Ref) :
    Garbage.roots (callers.map F.frame) (context.map F.addr) (F.addr agent) = (K.roots callers context agent).map F.addr := by
  have := addFrames_val hF hs []
  rw [List.map_nil] at this
  unfold Garbage.roots Knowledge.roots
  rw [this, List.map_append, List.map_cons]

theorem garbage_none (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.shared r = false) (hR : R σ τ) (home : Name) (roots : List Ref) {why : Fault} (hs : K.garbage home σ roots = .error why) (fails : F.fails why = true) :
    why = .limit n%"garbage" ∧ Garbage.garbage home τ (roots.map F.addr) = none := by
  unfold Knowledge.garbage at hs
  unfold Garbage.garbage
  split at hs
  · next f _ _ =>
    split at hs
    · cases hs
    · next hn =>
      cases hs
      have all : f.holders.all ((Knowledge.nothing : Knowledge M.toSorts).seesHeld σ) = true := List.all_eq_true.2 fun r _ => seesHeld_nothing σ r
      rw [hF.both fails, all] at hn; cases hn
  · next hn => cases hs; have := reached_none h hF alone hR home roots hn fails; exact ⟨this.1, by rw [this.2]⟩
  · next hn _ =>
    cases hs
    have := staying_none (stays' := fun _ => true) (fun _ _ => rfl) h hF alone hR home roots hn fails
    exact ⟨this.1, by rw [this.2]; cases Garbage.reached home τ (roots.map F.addr) <;> rfl⟩

/-- The garbage in a new List, where some values are not known (the primitive `garbage`). -/
def Knowledge.listGarbage (K : Knowledge M.toSorts) (E : Env M) (vs : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match vs, M.field σ E.agent n%"Signifier" with
  | [.list held], .enum home => match K.fixesNone && (E.callers.all K.seesFrame && K.seesAll (M.elems σ held)) with
    | true => match K.garbage home σ (K.roots E.callers E.context E.agent ++ K.refsOfList (M.elems σ held)) with
      | .ok vs => Prim.newList vs σ
      | .error why => .fail why σ
    | false => .fail unknownFault σ
  | [.list _], v => .fail (K.reason [v] (.stuck n%"no signifier")) σ
  | vs, _ => .fail (K.reason vs (.stuck n%"argument types")) σ

/-- spec 020 FR8: the garbage with unknowns is the garbage with any values in their place. -/
theorem Prims.garbage : StandsFor (M := M) Knowledge.listGarbage Prim.garbage := by
  intro F K R h hF E σ τ hR vs
  unfold Knowledge.listGarbage
  split
  · next held home hs =>
    split
    case h_2 =>
      next hn =>
      refine .fail fun both => ?_
      rw [hF.both both, seesAll_nothing, List.all_eq_true.2 fun f _ => seesFrame_nothing f] at hn
      cases hn
    next seen =>
    obtain ⟨h₀, seen⟩ := Bool.and_eq_true_iff.1 seen
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 seen
    split
    · next found hg =>
      have hg' := garbage_filled h hF (hF.allAlone h₀) hR home _ hg
      rw [List.map_append, ← refsOfList_val hF h₂, ← roots_val hF h₁, ← h.elems held hR] at hg'
      have hs' : M.field τ (F.env E).agent n%"Signifier" = .enum home := (h.plain _ _ hR).trans (by rw [hs]; rfl)
      simp only [List.map_cons, List.map_nil, Filling.val, Machine.Prim.garbage, hs']
      rw [show Garbage.garbage home τ (Garbage.roots (F.env E).callers (F.env E).context (F.env E).agent ++ Val.refsOfList (M.elems τ (F.addr held))) = _ from hg']
      exact newList_alike h hR found
    · next hn =>
      refine .fail fun fails => ?_
      have hs' : M.field τ (F.env E).agent n%"Signifier" = .enum home := (h.plain _ _ hR).trans (by rw [hs]; rfl)
      simp only [List.map_cons, List.map_nil, Filling.val, Machine.Prim.garbage, hs']
      obtain ⟨rfl, none_⟩ := garbage_none h hF (hF.allAlone h₀) hR home _ hn fails
      rw [List.map_append, ← refsOfList_val hF h₂, ← roots_val hF h₁, ← h.elems held hR] at none_
      rw [show Garbage.garbage home τ (Garbage.roots (F.env E).callers (F.env E).context (F.env E).agent ++ Val.refsOfList (M.elems τ (F.addr held))) = _ from none_]
      failed
  · exact .fail
  · exact .fail

end Facts
