import Facts.JsonStore
import Facts.Referring

/-!
# An object with any names and values, in the store of an engine

The theorems of `Facts.Own`, `Facts.Setting`, `Facts.Looking` and `Facts.Referring` are about any model. Here they are for the store of an engine and for an object as `{}`, an object literal or `JSON.parse` makes it:
its cell is given (`Only c n%"Object" (objectFields proto l) (named ps)`), with any names and values `ps`. So a proof about a program can keep the whole object as a list of pairs, and a name that nobody knows is
any text (spec 025 FR5).

What the objects above have is a condition of its own (`found`, `answersTo`, `isFreeAbove`), for with a name that nobody knows it can be one of theirs: `cache["toString"]` is a function.
-/

namespace Facts.PlainObjects

open Ecma Ecma.Machine EcmaEngine EcmaEngine.Pairs EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties Facts.Json Facts.Exact Facts.Own Facts.Setting Facts.Looking Facts.Referring

variable {p : Profile} {answers : Answers}

/-- The model of an engine. -/
local notation "Js" => withAnswers p answers

variable {P : Machine.Program} {H : HostOps (withAnswers p answers)} {cx : List Ref} {ag : Ref} {σ τ : (withAnswers p answers).Store}

/-- The object at `o` has these names and values, and nothing else. Its prototype is at `proto`. -/
structure IsPlainAt (σ : Store) (o proto : Ref) (ps : List (Text × Lang)) : Prop where
  cell : ∃ c l, σ.cell? o = some c ∧ Only c n%"Object" (objectFields proto l) (named ps)

/-- The value of a name in a list of pairs. -/
def valueIn (s : Text) (ps : List (Text × Lang)) : Option Lang := lookup Hashed.same s ps

theorem IsPlainAt.prop {o proto : Ref} {ps : List (Text × Lang)} (h : IsPlainAt σ o proto ps) (s : Text) : (Js).prop σ o (.str s) = (valueIn s ps).map plain := by
  obtain ⟨c, l, hc, only⟩ := h.cell
  show (Store.props σ o).get? (Key.str s) = _
  unfold Store.props
  rw [show Store.cell? σ o = some c from hc]
  rw [Pairs.get?_eq, show c.props.toList = _ from only.props]
  exact lookup_named s ps

theorem IsPlainAt.field {o proto : Ref} {ps : List (Text × Lang)} (h : IsPlainAt σ o proto ps) : ∃ l, ∀ f, (Js).field σ o f = (find? f (objectFields proto l)).getD .absent := by
  obtain ⟨c, l, hc, only⟩ := h.cell
  refine ⟨l, fun f => ?_⟩
  rw [(Js).laws.fields_eq]
  show (find? f (Store.fields σ o)).getD .absent = _
  unfold Store.fields
  rw [show Store.cell? σ o = some c from hc]
  exact congrArg (fun fs => (find? f fs).getD .absent) only.fields

theorem IsPlainAt.kind {o proto : Ref} {ps : List (Text × Lang)} (h : IsPlainAt σ o proto ps) : (Js).kind σ o = some n%"Object" := by
  obtain ⟨c, l, hc, only⟩ := h.cell
  show Store.kind σ o = _
  unfold Store.kind
  rw [show Store.cell? σ o = some c from hc]
  exact congrArg some only.kind

theorem IsPlainAt.there {o proto : Ref} {ps : List (Text × Lang)} (h : IsPlainAt σ o proto ps) : There (M := Js) σ o := there_of_kind (by rw [h.kind]; exact nofun)

/-- Its internal methods are the ordinary ones. -/
theorem IsPlainAt.ordinary {o proto : Ref} {ps : List (Text × Lang)} (h : IsPlainAt σ o proto ps) {m : Name} (hm : ∀ l, find? m (objectFields proto l) = none) : hasOrdinary (M := Js) σ o m = true := by
  obtain ⟨l, field⟩ := h.field (p := p) (answers := answers)
  unfold hasOrdinary
  rw [field m, hm l]; rfl

theorem IsPlainAt.takes {o proto : Ref} {ps : List (Text × Lang)} (h : IsPlainAt σ o proto ps) : Takes (M := Js) σ o true := by
  obtain ⟨l, field⟩ := h.field (p := p) (answers := answers)
  exact ⟨⟨by rw [h.kind]; exact nofun, h.ordinary fun _ => rfl, h.ordinary fun _ => rfl, field _⟩, h.ordinary fun _ => rfl⟩

theorem IsPlainAt.proto {o proto : Ref} {ps : List (Text × Lang)} (h : IsPlainAt σ o proto ps) : (Js).field σ o n%"Prototype" = .obj proto := by
  obtain ⟨l, field⟩ := h.field (p := p) (answers := answers)
  exact field _

/-! ## Asking -/

/-- spec 025 FR5: **`hasOwnProperty.call(o, s)` is whether the name `s` is among the names of `o`.** -/
theorem hasOwn {o proto : Ref} {ps : List (Text × Lang)} (h : IsPlainAt σ o proto ps) {s : Text} {new : Value Js} (asks : Asks P σ H o (.str s)) :
    EndsIn P H cx ag σ n%"%Object.prototype.hasOwnProperty%" [.obj o, new, .str s] fun v τ => v = .normal (.bool (valueIn s ps).isSome) ∧ Adds σ τ := by
  have given := hasOwnProperty (M := Js) (cx := cx) (ag := ag) (new := new) (k := .str s) asks
  have own : ((Js).prop σ o (.str s)).isSome = (valueIn s ps).isSome := by rw [h.prop s]; cases valueIn s ps <;> rfl
  rw [own] at given; exact given

/-- On a page it's asked like that, for it is no function and no error. -/
theorem IsPlainAt.common {o proto : Ref} {ps : List (Text × Lang)} (h : IsPlainAt σ o proto ps) (ordinary : (P.plain.objects.find? n%"ordinary object").bind (find? n%"Call") = none) :
    IsCommon (M := Js) P.plain σ o := by
  obtain ⟨l, field⟩ := h.field (p := p) (answers := answers)
  refine ⟨h.ordinary fun _ => rfl, fun E hE => ?_, field _⟩
  show Machine.isThere (internalMethodOf E σ o n%"Call") = false
  unfold internalMethodOf Prim.methodOf
  rw [field n%"Call", hE]
  show Machine.isThere (match P.plain.objects.find? n%"ordinary object" with | some ms => _ | none => _) = false
  cases ho : P.plain.objects.find? n%"ordinary object" with
  | none => rfl
  | some ms =>
    rw [ho] at ordinary
    have : find? n%"Call" ms = none := ordinary
    simp only [this]; rfl

/-- spec 025 FR5: **`o[s]` is the value that the names of `o` have for `s`**, or what the objects above `o` give (`found`), which is *undefined* when none of them has the name. -/
theorem reads {ref o proto : Ref} {ps : List (Text × Lang)} {s : Text} {v : Lang} {fuel : Nat} (has : HasReferring P) (refers : Refers (M := Js) σ ref o (.str s)) (h : IsPlainAt σ o proto ps)
    (gives : match valueIn s ps with | some w => v = w | none => found (M := Js) σ (.str s) fuel (.obj proto) = some v) :
    EndsIn P H cx ag σ n%"GetValue" [.record ref] fun x τ => x = .normal v.val ∧ Adds σ τ := by
  refine get_value has refers (fuel := fuel + 1) ?_
  unfold found
  rw [h.ordinary fun _ => rfl, h.ordinary fun _ => rfl, h.ordinary fun _ => rfl, h.prop s, h.proto]
  cases hv : valueIn s ps with
  | some w => rw [hv] at gives; subst gives; rfl
  | none => rw [hv] at gives; exact gives

/-- spec 025 FR5: **`s in o` is whether `o` has the name `s`**, or an object above it has. -/
theorem isIn {o proto : Ref} {ps : List (Text × Lang)} {s : Text} {b : Bool} {fuel : Nat} (has : HasLooking P) (h : IsPlainAt σ o proto ps)
    (gives : match valueIn s ps with | some _ => b = true | none => answersTo (M := Js) σ (.str s) fuel (.obj proto) = some b) :
    EndsIn P H cx ag σ n%"HasProperty" [.obj o, .str s] fun x τ => x = .normal (.bool b) ∧ Adds σ τ := by
  refine has_property (M := Js) has (k := .str s) (fuel := fuel + 1) ?_
  unfold answersTo
  rw [h.ordinary fun _ => rfl, h.ordinary fun _ => rfl, h.ordinary fun _ => rfl, h.prop s, h.proto]
  cases hv : valueIn s ps with
  | some w => rw [hv] at gives; subst gives; rfl
  | none => rw [hv] at gives; exact gives

/-! ## Writing -/

/-- The names and values after `o[s] = v`: the value of the name is another one, or the name is new and comes last. -/
def writeIn (s : Text) (v : Lang) (ps : List (Text × Lang)) : List (Text × Lang) := write Hashed.same s v ps

theorem same_text (s t : Text) : Hashed.same s t = decide (s = t) := by
  cases h : Hashed.same s t with
  | true => exact (decide_eq_true ((Hashed.same_iff s t).1 h)).symm
  | false => exact (decide_eq_false fun e => by rw [(Hashed.same_iff s t).2 e] at h; cases h).symm

/-- After `o[s] = v` the name `s` has the value `v`, and every other name has what it had. -/
theorem valueIn_writeIn (s t : Text) (v : Lang) : ∀ ps : List (Text × Lang), valueIn t (writeIn s v ps) = if t = s then some v else valueIn t ps
  | [] => by
    show (match Hashed.same t s with | true => some v | false => none) = _
    rw [same_text]
    by_cases e : t = s
    · rw [decide_eq_true e, ite_eq_left e]
    · rw [decide_eq_false e, ite_eq_right e]; rfl
  | (u, w) :: ps => by
    have ih := valueIn_writeIn s t v ps
    unfold valueIn writeIn at *
    rw [show write Hashed.same s v ((u, w) :: ps) = (match Hashed.same s u with | true => (u, v) :: ps | false => (u, w) :: write Hashed.same s v ps) from rfl]
    rw [show lookup Hashed.same t ((u, w) :: ps) = (match Hashed.same t u with | true => some w | false => lookup Hashed.same t ps) from rfl]
    rw [same_text s u, same_text t u]
    by_cases e : s = u
    · subst e
      rw [decide_eq_true rfl]
      show (match Hashed.same t s with | true => some v | false => lookup Hashed.same t ps) = _
      rw [same_text]
      by_cases e : t = s
      · rw [decide_eq_true e, ite_eq_left e]
      · rw [decide_eq_false e, ite_eq_right e]
    · rw [decide_eq_false e]
      show (match Hashed.same t u with | true => some w | false => lookup Hashed.same t (write Hashed.same s v ps)) = _
      rw [same_text, ih]
      by_cases e' : t = u
      · have ne : ¬ t = s := fun h => e (h.symm.trans e')
        rw [decide_eq_true e']
        exact (ite_eq_right ne).symm
      · rw [decide_eq_false e']

/-- The names without their values. -/
def namesOf (ps : List (Text × Lang)) : List Text := ps.map (·.1)

theorem mem_writeIn {s t : Text} {v : Lang} : ∀ {ps : List (Text × Lang)}, t ∈ namesOf (writeIn s v ps) ↔ t = s ∨ t ∈ namesOf ps
  | [] => by show t ∈ [s] ↔ t = s ∨ t ∈ []; simp
  | (u, w) :: ps => by
    have ih := mem_writeIn (s := s) (t := t) (v := v) (ps := ps)
    unfold writeIn at ih ⊢
    rw [show write Hashed.same s v ((u, w) :: ps) = (match Hashed.same s u with | true => (u, v) :: ps | false => (u, w) :: write Hashed.same s v ps) from rfl]
    cases h : Hashed.same s u with
    | true =>
      obtain rfl := (Hashed.same_iff s u).1 h
      show t ∈ s :: namesOf ps ↔ t = s ∨ t ∈ s :: namesOf ps
      rw [List.mem_cons]; exact ⟨.inr, fun h => h.elim .inl id⟩
    | false =>
      show t ∈ u :: namesOf (write Hashed.same s v ps) ↔ t = s ∨ t ∈ u :: namesOf ps
      rw [List.mem_cons, List.mem_cons, ih]
      constructor
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)

/-- Names that are all different are so after `o[s] = v`, too. -/
theorem nodup_writeIn {s : Text} {v : Lang} : ∀ {ps : List (Text × Lang)}, (namesOf ps).Nodup → (namesOf (writeIn s v ps)).Nodup
  | [], _ => List.nodup_cons.2 ⟨nofun, .nil⟩
  | (u, w) :: ps, h => by
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.1 (show (u :: namesOf ps).Nodup from h)
    have ih := nodup_writeIn (s := s) (v := v) h₂
    have mem := mem_writeIn (s := s) (t := u) (v := v) (ps := ps)
    unfold writeIn at ih mem ⊢
    rw [show write Hashed.same s v ((u, w) :: ps) = (match Hashed.same s u with | true => (u, v) :: ps | false => (u, w) :: write Hashed.same s v ps) from rfl]
    cases e : Hashed.same s u with
    | true => exact h
    | false =>
      refine List.nodup_cons.2 ⟨fun m => ?_, ih⟩
      rcases mem.1 m with rfl | m
      · rw [(Hashed.same_iff u u).2 rfl] at e; cases e
      · exact h₁ m

theorem named_write (s : Text) (v : Lang) : ∀ ps : List (Text × Lang), write Hashed.same (Key.str s : Key sorts) (plain v) (named ps) = named (writeIn s v ps)
  | [] => rfl
  | (t, w) :: ps => by
    have ih := named_write s v ps
    have same : Hashed.same (Key.str s : Key sorts) (.str t) = Hashed.same s t := rfl
    simp only [named, writeIn, List.map_cons, write, same] at ih ⊢
    cases Hashed.same s t with
    | true => rfl
    | false => simp only [List.map_cons]; exact congrArg _ ih

/-- The store `τ` is `σ` with another list of names and values at `o`, and more cells behind. -/
structure Rewrites (σ : Store) (o proto : Ref) (ps : List (Text × Lang)) (τ : Store) : Prop where
  size : σ.size ≤ τ.size
  here : IsPlainAt τ o proto ps
  /-- The object's other cell, the List of its private elements, is the same one. -/
  slots : ∀ c, σ.cell? o = some c → ∃ c', τ.cell? o = some c' ∧ c'.fields = c.fields
  others : ∀ r : Nat, r < σ.size → r ≠ o → τ.cell? r = σ.cell? r

/-- The cells after a property of `o` was set, and the store got more. -/
theorem set_between {σ τ : Store} {o : Ref} {c : Cell} {k : Key sorts} {a : Property sorts} (g : Grows (σ.setProp o k a) τ) (hc : σ.cell? o = some c) :
    σ.size ≤ τ.size ∧ τ.cell? o = some { c with props := c.props.set k a } ∧ ∀ r : Nat, r < σ.size → r ≠ o → τ.cell? r = σ.cell? r := by
  have ho : (o : Nat) < σ.size := Nat.lt_of_not_le fun le => by rw [show σ.cell? o = none from Memory.get?_none _ le] at hc; cases hc
  refine ⟨g.size, ?_, fun r hr ne => ?_⟩
  · refine (g.same o ho).trans ?_
    unfold Store.setProp
    rw [Store.cell?_change, ite_eq_left rfl, hc]; rfl
  · refine (g.same r hr).trans ?_
    unfold Store.setProp
    rw [Store.cell?_change, ite_eq_right ne]

/-- One change of a property, and new cells, in the store of an engine. -/
theorem rewrites {o proto : Ref} {ps : List (Text × Lang)} {s : Text} {v : Lang} (h : IsPlainAt σ o proto ps) (wrote : Wrote (M := Js) [.prop o (.str s) (plain v)] σ τ) :
    Rewrites σ o proto (writeIn s v ps) τ := by
  obtain ⟨c, l, hc, only⟩ := h.cell
  obtain ⟨size, at_, others⟩ := set_between (show Grows (Store.setProp σ o (.str s) (plain v)) τ from wrote.grows (by intro w hw; cases List.mem_singleton.1 hw; rfl)) hc
  refine ⟨size, ⟨_, l, at_, ⟨only.kind, only.fields, only.elems, ?_, only.bindings, only.suspended⟩⟩, fun c' hc' => ?_, others⟩
  · show (c.props.set (Key.str s) (plain v)).toList = _
    rw [Pairs.toList_set, only.props]; exact named_write s v ps
  · rw [hc] at hc'; cases hc'
    exact ⟨_, at_, rfl⟩

/-- spec 025 FR5: **`o[s] = v` gives the name `s` of `o` the value `v`**: the names and values are `writeIn s v ps` then, the name keeps its place or comes last, every other cell is as it was, and new ones are
behind. Nothing above `o` may keep the property from being written. -/
theorem writes {ref o proto : Ref} {ps : List (Text × Lang)} {s : Text} {v : Lang} {fuel : Nat} (has : HasReferring P) (refers : Refers (M := Js) σ ref o (.str s)) (h : IsPlainAt σ o proto ps)
    (free : valueIn s ps = none → isFreeAbove (M := Js) σ (.str s) fuel (.obj proto) = true) :
    EndsIn P H cx ag σ n%"PutValue" [.record ref, v.val] fun x τ => x = .normal (.enum n%"unused") ∧ Rewrites σ o proto (writeIn s v ps) τ := by
  have takes := h.takes (p := p) (answers := answers)
  have own := h.prop (p := p) (answers := answers) s
  have sets_ : Sets (M := Js) σ o (.str s) v true (plain v) := by
    cases hv : valueIn s ps with
    | none => exact .new rfl (by rw [own, hv]; rfl)
    | some w => exact .old (v₀ := w) (by rw [own, hv]; rfl)
  refine (put_value (M := Js) has refers takes sets_ (fuel := fuel + 1) ?_).imp fun x τ ⟨e, wrote⟩ => ⟨e, rewrites h wrote⟩
  unfold isFreeAbove
  rw [h.ordinary fun _ => rfl, h.ordinary fun _ => rfl, h.ordinary fun _ => rfl, own, h.proto]
  cases hv : valueIn s ps with
  | none => exact free hv
  | some w => rfl

end Facts.PlainObjects
