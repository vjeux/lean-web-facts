import Ecma.Refs
import Facts.Compose

/-!
# Objects, and what holds them

An object here is everything with an address in the store of the machine: the objects of the language, Symbols, and what the steps of the standard make for themselves, such as Lists.
`Holds` says of a kind of thing which objects are in it, and what comes of it when others take their place.
-/

namespace Facts.Memory

open Ecma Ecma.Machine Facts

/-- Something that has objects in it. -/
class Holds (X : Type) where
  /-- The same with `s r` in the place of each object `r`. -/
  on : (Ref → Ref) → X → X
  /-- The objects in it. -/
  refs : X → List Ref
  on_id : ∀ x, on id x = x
  on_on : ∀ s t x, on s (on t x) = on (s ∘ t) x
  on_congr : ∀ {s t : Ref → Ref} {x}, (∀ r ∈ refs x, s r = t r) → on s x = on t x
  refs_on : ∀ s x, refs (on s x) = (refs x).map s

namespace Holds

variable {X Y : Type} [Holds X] [Holds Y]

theorem mem_on {s : Ref → Ref} {x : X} {r : Ref} : r ∈ refs (on s x) ↔ ∃ a ∈ refs x, s a = r := by rw [refs_on, List.mem_map]

/-- Nothing changes when each object stays. -/
theorem on_same {s : Ref → Ref} {x : X} (h : ∀ r ∈ refs x, s r = r) : on s x = x := (on_congr h).trans (on_id x)

theorem eq_of_on {s t : Ref → Ref} {x : X} (h : on s x = on t x) : ∀ r ∈ refs x, s r = t r := by
  have := congrArg refs h
  rw [refs_on, refs_on] at this
  exact List.map_inj_left.1 this

/-- Something that has nothing in it. -/
@[instance_reducible] def none (X : Type) : Holds X where
  on _ x := x
  refs _ := []
  on_id _ := rfl
  on_on _ _ _ := rfl
  on_congr _ := rfl
  refs_on _ _ := rfl

instance list : Holds (List X) where
  on s xs := xs.map (on s)
  refs xs := xs.flatMap refs
  on_id xs := (List.map_congr_left fun x _ => on_id x).trans (List.map_id' xs)
  on_on s t xs := by rw [List.map_map]; exact List.map_congr_left fun x _ => on_on s t x
  on_congr h := List.map_congr_left fun x hx => on_congr fun r hr => h r (List.mem_flatMap.2 ⟨x, hx, hr⟩)
  refs_on s xs := by simp only [List.flatMap_map, List.map_flatMap, refs_on]

instance pair : Holds (X × Y) where
  on s p := (on s p.1, on s p.2)
  refs p := refs p.1 ++ refs p.2
  on_id p := by rw [on_id, on_id]
  on_on s t p := by rw [on_on, on_on]
  on_congr h := by rw [on_congr fun r hr => h r (List.mem_append_left _ hr), on_congr fun r hr => h r (List.mem_append_right _ hr)]
  refs_on s p := by rw [refs_on, refs_on, List.map_append]

/-- Something with a part that has nothing in it. -/
@[instance_reducible] def named (A : Type) : Holds (A × Y) where
  on s p := (p.1, on s p.2)
  refs p := refs p.2
  on_id p := by rw [on_id]
  on_on s t p := by rw [on_on]
  on_congr h := by rw [on_congr h]
  refs_on s p := refs_on s p.2

end Holds

/-! ## Values -/

section
variable {S : Sorts} (s : Ref → Ref)

mutual
def onVal : Val S → Val S
  | .undefined => .undefined
  | .null => .null
  | .bool b => .bool b
  | .str x => .str x
  | .sym r => .sym (s r)
  | .num n => .num n
  | .big n => .big n
  | .obj r => .obj (s r)
  | .math x => .math x
  | .enum e => .enum e
  | .list r => .list (s r)
  | .record r => .record (s r)
  | .completion t v w => .completion t (onVal v) (onVal w)
  | .closure a vs => .closure a (onVals vs)
  | .alg a => .alg a
  | .node t n => .node (s t) n
  | .text x => .text x
  | .real x => .real x
  | .charSet A => .charSet A
  | .interval a n d => .interval a n d
  | .prop o k => .prop (s o) (onVal k)
  | .rest vs => .rest (onVals vs)
  | .absent => .absent
def onVals : List (Val S) → List (Val S)
  | [] => []
  | v :: vs => onVal v :: onVals vs
end

theorem onVals_eq : ∀ vs : List (Val S), onVals s vs = vs.map (onVal s)
  | [] => rfl
  | v :: vs => by rw [onVals, onVals_eq vs, List.map_cons]

mutual
theorem onVal_id : ∀ v : Val S, onVal id v = v
  | .completion t v w => by rw [onVal, onVal_id v, onVal_id w]
  | .closure a vs => by rw [onVal, onVals_id vs]
  | .prop o k => by rw [onVal, onVal_id k]; rfl
  | .rest vs => by rw [onVal, onVals_id vs]
  | .undefined | .null | .bool _ | .str _ | .sym _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _ | .real _ | .charSet _
  | .interval _ _ _ | .absent => rfl
theorem onVals_id : ∀ vs : List (Val S), onVals id vs = vs
  | [] => rfl
  | v :: vs => by rw [onVals, onVal_id v, onVals_id vs]
end

mutual
theorem onVal_onVal (t : Ref → Ref) : ∀ v : Val S, onVal s (onVal t v) = onVal (s ∘ t) v
  | .completion _ v w => by rw [onVal, onVal, onVal, onVal_onVal t v, onVal_onVal t w]
  | .closure _ vs => by rw [onVal, onVal, onVal, onVals_onVals t vs]
  | .prop _ k => by rw [onVal, onVal, onVal, onVal_onVal t k]; rfl
  | .rest vs => by rw [onVal, onVal, onVal, onVals_onVals t vs]
  | .undefined | .null | .bool _ | .str _ | .sym _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _ | .real _ | .charSet _
  | .interval _ _ _ | .absent => rfl
theorem onVals_onVals (t : Ref → Ref) : ∀ vs : List (Val S), onVals s (onVals t vs) = onVals (s ∘ t) vs
  | [] => rfl
  | v :: vs => by rw [onVals, onVals, onVals, onVal_onVal t v, onVals_onVals t vs]
end

mutual
theorem addRefs_onVal : ∀ (v : Val S) (acc : List Ref), (onVal s v).addRefs (acc.map s) = (v.addRefs acc).map s
  | .completion _ v w, acc => by rw [onVal, Val.addRefs, Val.addRefs, addRefs_onVal w, addRefs_onVal v]
  | .closure _ vs, acc => by rw [onVal, Val.addRefs, Val.addRefs, addRefsOfList_onVals vs]
  | .prop _ k, acc => by rw [onVal, Val.addRefs, Val.addRefs, addRefs_onVal k]; rfl
  | .rest vs, acc => by rw [onVal, Val.addRefs, Val.addRefs, addRefsOfList_onVals vs]
  | .undefined, _ | .null, _ | .bool _, _ | .str _, _ | .sym _, _ | .num _, _ | .big _, _ | .obj _, _ | .math _, _ | .enum _, _ | .list _, _ | .record _, _ | .alg _, _
  | .node _ _, _ | .text _, _ | .real _, _ | .charSet _, _ | .interval _ _ _, _ | .absent, _ => rfl
theorem addRefsOfList_onVals : ∀ (vs : List (Val S)) (acc : List Ref), Val.addRefsOfList (onVals s vs) (acc.map s) = (Val.addRefsOfList vs acc).map s
  | [], _ => rfl
  | v :: vs, acc => by rw [onVals, Val.addRefsOfList, Val.addRefsOfList, addRefs_onVal v, addRefsOfList_onVals vs]
end

theorem refs_onVal (v : Val S) : (onVal s v).refs = v.refs.map s := addRefs_onVal s v []

theorem refs_completion (t : Name) (v w : Val S) : (Val.completion t v w).refs = v.refs ++ w.refs := Val.addRefs_eq v w.refs
theorem refs_closure (a : AlgId) (vs : List (Val S)) : (Val.closure a vs).refs = Val.refsOfList vs := rfl
theorem refs_prop (o : Ref) (k : Val S) : (Val.prop o k).refs = o :: k.refs := rfl
theorem refs_rest (vs : List (Val S)) : (Val.rest vs).refs = Val.refsOfList vs := rfl

mutual
theorem onVal_congr {s t : Ref → Ref} : ∀ {v : Val S}, (∀ r ∈ v.refs, s r = t r) → onVal s v = onVal t v
  | .completion _ v w, h => by
    rw [refs_completion] at h
    rw [onVal, onVal, onVal_congr fun r hr => h r (List.mem_append_left _ hr), onVal_congr fun r hr => h r (List.mem_append_right _ hr)]
  | .closure _ vs, h => by rw [onVal, onVal, onVals_congr h]
  | .prop o k, h => by rw [onVal, onVal, h o (List.mem_cons_self ..), onVal_congr fun r hr => h r (List.mem_cons_of_mem _ hr)]
  | .rest vs, h => by rw [onVal, onVal, onVals_congr h]
  | .sym r, h | .obj r, h | .list r, h | .record r, h | .node r _, h => by rw [onVal, onVal, h r (List.mem_cons_self ..)]
  | .undefined, _ | .null, _ | .bool _, _ | .str _, _ | .num _, _ | .big _, _ | .math _, _ | .enum _, _ | .alg _, _ | .text _, _ | .real _, _ | .charSet _, _
  | .interval _ _ _, _ | .absent, _ => rfl
theorem onVals_congr {s t : Ref → Ref} : ∀ {vs : List (Val S)}, (∀ r ∈ Val.refsOfList vs, s r = t r) → onVals s vs = onVals t vs
  | [], _ => rfl
  | v :: vs, h => by
    have mem (w) (hw : w ∈ v :: vs) (r) (hr : r ∈ w.refs) := h r (Val.mem_refsOfList.2 ⟨w, hw, hr⟩)
    rw [onVals, onVals, onVal_congr (mem v (List.mem_cons_self ..)), onVals_congr fun r hr => by
      obtain ⟨w, hw, hr⟩ := Val.mem_refsOfList.1 hr
      exact mem w (List.mem_cons_of_mem _ hw) r hr]
end

instance : Holds (Val S) where
  on := onVal
  refs := Val.refs
  on_id := onVal_id
  on_on s t v := onVal_onVal s t v
  on_congr := onVal_congr
  refs_on := refs_onVal

theorem mem_refs_vals {vs : List (Val S)} {r : Ref} : r ∈ Holds.refs vs ↔ r ∈ Val.refsOfList vs := by
  rw [Val.mem_refsOfList]; exact List.mem_flatMap

/-! ## Properties, bindings and activations -/

/-- A value of the language stays one. -/
theorem onVal_language (v : Val S) (h : v.isLanguageValue = true) : (onVal s v).isLanguageValue = true := by cases v <;> first | (cases h; done) | rfl

def onLang (v : LanguageValue S) : LanguageValue S := ⟨onVal s v.val, onVal_language s _ v.isLanguageValue⟩

instance : Holds (LanguageValue S) where
  on := onLang
  refs v := v.val.refs
  on_id v := LanguageValue.same (onVal_id v.val)
  on_on s t v := LanguageValue.same (onVal_onVal s t v.val)
  on_congr h := LanguageValue.same (onVal_congr h)
  refs_on s v := refs_onVal s v.val

def onKey : Key S → Key S
  | .str x => .str x
  | .sym r => .sym (s r)

instance : Holds (Key S) where
  on := onKey
  refs k := k.val.refs
  on_id k := by cases k <;> rfl
  on_on s t k := by cases k <;> rfl
  on_congr {s t k} h := by
    cases k with
    | str => rfl
    | sym r => exact congrArg Key.sym (h r (List.mem_cons_self ..))
  refs_on s k := by cases k <;> rfl

def onProperty : Ecma.Property S → Ecma.Property S
  | .data v w e c => .data (onLang s v) w e c
  | .accessor g t e c => .accessor (onLang s g) (onLang s t) e c

instance : Holds (Ecma.Property S) where
  on := onProperty
  refs := Property.refs
  on_id p := by cases p <;> simp only [onProperty, show onLang id = id from funext fun v => Holds.on_id v, id]
  on_on s t p := by cases p <;> simp only [onProperty, show ∀ v : LanguageValue S, onLang s (onLang t v) = onLang (s ∘ t) v from fun v => Holds.on_on s t v]
  on_congr {s t p} h := by
    have lang {v : LanguageValue S} (h : ∀ r ∈ v.val.refs, s r = t r) : onLang s v = onLang t v := Holds.on_congr h
    cases p with
    | data v => simp only [onProperty, lang h]
    | accessor g a => simp only [onProperty, lang fun r hr => h r (List.mem_append_left _ hr), lang fun r hr => h r (List.mem_append_right _ hr)]
  refs_on s p := by
    have lang (v : LanguageValue S) : (onLang s v).val.refs = v.val.refs.map s := refs_onVal s v.val
    cases p <;> simp only [onProperty, Property.refs, lang, List.map_append]

def onBinding : Binding S → Binding S
  | .direct v m t d => .direct (onLang s v) m t d
  | .uninitialized m t d => .uninitialized m t d
  | .indirect m n => .indirect (onVal s m) n

instance : Holds (Binding S) where
  on := onBinding
  refs := Binding.refs
  on_id b := by cases b <;> simp only [onBinding, show onLang id = id from funext fun v => Holds.on_id v, onVal_id, id]
  on_on s t b := by cases b <;> simp only [onBinding, onVal_onVal, show ∀ v : LanguageValue S, onLang s (onLang t v) = onLang (s ∘ t) v from fun v => Holds.on_on s t v]
  on_congr {s t b} h := by
    cases b with
    | direct v => simp only [onBinding, show onLang s v = onLang t v from Holds.on_congr h]
    | uninitialized => rfl
    | indirect m => simp only [onBinding, onVal_congr h]
  refs_on s b := by
    cases b with
    | direct v => exact refs_onVal s v.val
    | uninitialized => rfl
    | indirect m => exact refs_onVal s m

def onFrame : Frame S → Frame S
  | .alg id pc L d => .alg id pc ⟨L.toList.map (onVal s)⟩ d
  | .resumed c d => .resumed (s c) d

instance : Holds (Frame S) where
  on := onFrame
  refs := Frame.refs
  on_id f := by
    cases f with
    | alg id pc L d => simp only [onFrame, show L.toList.map (onVal _root_.id) = L.toList from Holds.on_id L.toList]
    | resumed => rfl
  on_on s t f := by
    cases f with
    | alg id pc L d => simp only [onFrame, show (L.toList.map (onVal t)).map (onVal s) = L.toList.map (onVal (s ∘ t)) from Holds.on_on s t L.toList]
    | resumed => rfl
  on_congr {s t f} h := by
    cases f with
    | alg id pc L d => simp only [onFrame, show L.toList.map (onVal s) = L.toList.map (onVal t) from Holds.on_congr fun r hr => h r (mem_refs_vals.1 hr)]
    | resumed c d => simp only [onFrame, h c (List.mem_cons_self ..)]
  refs_on s f := by
    cases f with
    | alg id pc L d => rw [onFrame, Frame.refs, Frame.refs, ← onVals_eq]; exact addRefsOfList_onVals s L.toList []
    | resumed => rfl

end

/-! ## What is in an object -/

/-- All that the store says about an address. -/
structure Cell (M : Model) where
  kind : Name
  fields : List (Name × Value M)
  elems : List (Value M)
  props : List (Key M.toSorts × Ecma.Property M.toSorts)
  bindings : List (M.Str × Binding M.toSorts)
  /-- The activations that wait in it, for a context that goes on later. -/
  suspended : List (Frame M.toSorts)

section
variable {M : Model}

instance : Holds (Name × Value M) := Holds.named Name
instance : Holds (M.Str × Binding M.toSorts) := Holds.named M.Str

def Cell.on (s : Ref → Ref) (c : Cell M) : Cell M where
  kind := c.kind
  fields := Holds.on s c.fields
  elems := Holds.on s c.elems
  props := Holds.on s c.props
  bindings := Holds.on s c.bindings
  suspended := Holds.on s c.suspended

instance : Holds (Cell M) where
  on := Cell.on
  refs c := Holds.refs c.fields ++ (Holds.refs c.elems ++ (Holds.refs c.props ++ (Holds.refs c.bindings ++ Holds.refs c.suspended)))
  on_id c := by simp only [Cell.on, Holds.on_id]
  on_on s t c := by simp only [Cell.on, Holds.on_on]
  on_congr {s t c} h := by
    simp only [List.mem_append] at h
    simp only [Cell.on, Holds.on_congr fun r hr => h r (.inl hr), Holds.on_congr fun r hr => h r (.inr (.inl hr)), Holds.on_congr fun r hr => h r (.inr (.inr (.inl hr))),
      Holds.on_congr fun r hr => h r (.inr (.inr (.inr (.inl hr)))), Holds.on_congr fun r hr => h r (.inr (.inr (.inr (.inr hr))))]
  refs_on s c := by simp only [Cell.on, Holds.refs_on, List.map_append]

/-- What is at an address, if there is something. -/
def cellAt (σ : M.Store) (r : Ref) : Option (Cell M) :=
  (M.kind σ r).map fun kind => { kind, fields := M.fields σ r, elems := M.elems σ r, props := M.props σ r, bindings := M.bindings σ r, suspended := M.suspended σ r }

/-- The address that the next cell gets. -/
def next (σ : M.Store) : Ref := (M.alloc σ 0 []).1

/-- The store has given out this address. There is a cell at it in every store that a run makes. -/
def Has (σ : M.Store) (r : Ref) : Prop := r < next σ

end

/-! ## A filling without unknowns moves the objects -/

section
variable {S : Sorts} {F : Filling S}

theorem pure_behind (hF : F.Pure) (x : RealTerm) : F.behind x = none := Option.bind_eq_none_iff.2 fun r _ => hF.marks r

mutual
theorem onVal_eq (hF : F.Pure) : ∀ v : Val S, onVal F.addr v = F.val v
  | .sym r => by rw [F.val_sym (hF.unknown r)]; rfl
  | .real x => by rw [F.val_real (pure_behind hF x)]; rfl
  | .completion t v w => by rw [onVal, Filling.val, onVal_eq hF v, onVal_eq hF w]
  | .closure a vs => by rw [onVal, Filling.val, onVals_same hF vs]
  | .prop o k => by rw [onVal, Filling.val, onVal_eq hF k]
  | .rest vs => by rw [onVal, Filling.val, onVals_same hF vs]
  | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _ | .charSet _
  | .interval _ _ _ | .absent => rfl
theorem onVals_same (hF : F.Pure) : ∀ vs : List (Val S), onVals F.addr vs = F.vals vs
  | [] => rfl
  | v :: vs => by rw [onVals, Filling.vals, onVal_eq hF v, onVals_same hF vs]
end

theorem onVal_fun (hF : F.Pure) : onVal F.addr = F.val := funext (onVal_eq hF)

theorem onLang_eq (hF : F.Pure) (v : LanguageValue S) : onLang F.addr v = F.lang v := LanguageValue.same (onVal_eq hF v.val)

theorem onKey_eq (k : Key S) : onKey F.addr k = F.key k := by cases k <;> rfl

theorem onProperty_eq (hF : F.Pure) (p : Ecma.Property S) : onProperty F.addr p = F.property p := by cases p <;> simp only [onProperty, Filling.property, onLang_eq hF]

theorem onBinding_eq (hF : F.Pure) (b : Binding S) : onBinding F.addr b = F.binding b := by cases b <;> simp only [onBinding, Filling.binding, onLang_eq hF, onVal_eq hF]

theorem onFrame_eq (hF : F.Pure) (f : Frame S) : onFrame F.addr f = F.frame f := by
  cases f with
  | alg id pc L d => simp only [onFrame, Filling.frame, Filling.locals, onVal_fun hF]
  | resumed c d => rfl

end

/-- The store that has the cells elsewhere has in each what was in it. -/
theorem cell_moves {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (r : Ref) :
    cellAt τ (F.addr r) = (cellAt σ r).map (Cell.on F.addr) := by
  simp only [cellAt, h.kind r hR, h.fields r hR (hF.secret r), h.elems r hR, h.props r hR (hF.unsaid r), h.bindings r hR (hF.unsaid r), h.suspended r hR, Option.map_map]
  refine congrArg (Option.map · _) (funext fun k => ?_)
  have pairs {A X : Type} [Holds X] {f : X → X} (hf : ∀ x, Holds.on F.addr x = f x) (ps : List (A × X)) : ps.map (fun p => (p.1, Holds.on F.addr p.2)) = ps.map fun p => (p.1, f p.2) :=
    List.map_congr_left fun p _ => by rw [hf]
  refine (Cell.mk.injEq ..).mpr ⟨rfl, (pairs (onVal_eq hF) _).symm, (congrArg (List.map · _) (onVal_fun hF)).symm, ?_, (pairs (onBinding_eq hF) _).symm,
    (congrArg (List.map · _) (funext (onFrame_eq hF))).symm⟩
  exact List.map_congr_left fun p _ => by
    show (F.key p.1, F.property p.2) = (onKey F.addr p.1, onProperty F.addr p.2)
    rw [onKey_eq, onProperty_eq hF]

end Facts.Memory
