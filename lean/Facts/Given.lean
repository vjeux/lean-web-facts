import Facts.Quantities
import Facts.Terms

/-!
# The unknowns of a state

What isn't known in a state of a page: some values of which only the shape is known, and some that are computed of these. The number of the last timer is an integer, and what the script has
of it is the Number of that integer. So both are unknown, and only one of them is free: whoever knows that one knows the other (spec 027 FR3).

`Given.known` is what is known of them. A page comes to such a state again when each free one has a value of its shape, and each of the others has the value that its operation gives for
them (`Given.arrives`).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model}

/-! ## Two fillings that say the same of what is known -/

/-- What is known with one filling is so with another one that says the same of it. -/
theorem Filling.Knows.transport {F G : Filling M.toSorts} {K : Knowledge M.toSorts} (hF : F.Knows K) (hK : K.Closed) (unknown : ∀ r, (K.shape r).isSome = true → F.unknown r = G.unknown r)
    (marks : ∀ r, (K.marks r).isKnown = true → F.marks r = G.marks r) (other : ∀ r, K.shape r = none → G.unknown r = none) (used : ∀ r, K.marks r ≠ .unused) (nb : G.both = false)
    (says : ∀ r s, G.unsaid r s = false) (free : ∀ r, G.fixed r = false) (tells : ∀ r, G.secret r = false) : G.Knows K where
  known := other
  has r s hs := by
    obtain ⟨w, hw, has⟩ := hF.has r s hs
    exact ⟨w, by rw [← unknown r (by rw [hs]; rfl)]; exact hw, has⟩
  made op vs v w hm hv := by
    have hc := hK op vs v hm
    rw [← shapesOf_map unknown hF.unknown_ne marks hc.1] at hv
    rw [← shapeOf_val unknown hF.unknown_ne marks hc.2]
    exact hF.made op vs v w hm hv
  marks r := by
    have hm := hF.marks r
    cases hr : K.marks r with
    | anything => trivial
    | integer l m => rw [hr] at hm; rw [← marks r (by rw [hr]; rfl)]; exact hm
    | unused => exact absurd hr (used r)
  unsaid r s h := by rw [says] at h; cases h
  shared r h := by rw [G.shared_of_fixed (free r)] at h; cases h
  stays r h := by rw [(Bool.or_eq_false_iff.1 (free r)).2] at h; cases h
  secret r h := by rw [tells r] at h; cases h
  both both := by rw [nb] at both; cases both

/-- What a filling has for the Symbol or for the mark with a number. -/
def Filling.at? {S : Sorts} (F : Filling S) (isMarked : Bool) (r : Nat) : Option (Val S) :=
  match isMarked with
  | false => (F.unknown r).map (·.val)
  | true => (F.marks r).map (·.val)

/-- The same filling, with nothing for the Symbols of which nothing is known. -/
def Filling.only (F : Filling M.toSorts) (K : Knowledge M.toSorts) : Filling M.toSorts where
  addr := F.addr
  shared := F.shared
  addr_inj := F.addr_inj
  stays := F.stays
  unknown r := if (K.shape r).isSome = true then F.unknown r else none
  marks := F.marks
  unsaid := F.unsaid
  secret := F.secret

/-! ## What is known of the unknowns -/

/-- The unknowns of a state. Each has a number, that of its Symbol, or of its mark when it is an integer. -/
structure Given (S : Sorts) where
  /-- those of which only the shape is known -/
  free : List (Nat × Shape) := []
  /-- and those that are computed of the ones before them -/
  terms : List (Term S) := []

namespace Given

/-- What is known of the free ones. -/
def ofFree (us : List (Nat × Shape)) : Knowledge M.toSorts where
  shape r := (us.find? fun u => Nat.beq u.1 r && !u.2.isMarked).map (·.2)
  make _ _ := none
  marks r := match us.find? fun u => Nat.beq u.1 r && u.2.isMarked with
    | some u => u.2.ofMark .anything
    | none => .anything

/-- All unknowns, each with its number and its shape. -/
def spots {S : Sorts} (us : Given S) : List (Nat × Shape) := us.free ++ us.terms.map fun t => (t.ref, t.shape)

/-- The value in the place of an unknown with this number. -/
def valueAt {S : Sorts} (isMarked : Bool) (r : Nat) : List (Nat × Shape) → List (Val S) → Option (Val S)
  | u :: us, v :: vs => match Nat.beq u.1 r && (u.2.isMarked == isMarked) with
    | true => some v
    | false => valueAt isMarked r us vs
  | _, _ => none

/-- What the unknowns with a Symbol are, by these values. -/
def symbols {S : Sorts} (us : Given S) (vs : List (Val S)) (r : Ref) : Option (LanguageValue S) := (valueAt false r us.spots vs).bind Val.language?

/-- And those with a mark. -/
def marks {S : Sorts} (us : Given S) (vs : List (Val S)) (r : Nat) : Option (Thing S) := (valueAt true r us.spots vs).bind thing?

theorem valueAt_none {S : Sorts} {b : Bool} {r : Nat} : ∀ {us : List (Nat × Shape)} {vs : List (Val S)}, (∀ u ∈ us, u.1 = r → u.2.isMarked = !b) → valueAt b r us vs = none
  | [], _, _ => by unfold valueAt; rfl
  | _ :: _, [], _ => by unfold valueAt; rfl
  | u :: us, v :: vs, h => by
    unfold valueAt
    cases hu : Nat.beq u.1 r with
    | true => rw [h u (.head _) (Nat.eq_of_beq_eq_true hu)]; cases b <;> exact valueAt_none fun u hu => h u (.tail _ hu)
    | false => exact valueAt_none fun u hu => h u (.tail _ hu)

/-- Nothing is for a Symbol with a number that no unknown has. -/
theorem symbols_none {S : Sorts} {us : Given S} {vs : List (Val S)} {r : Nat} (h : ∀ u ∈ us.spots, u.1 ≠ r) : us.symbols vs r = none := by
  unfold symbols; rw [valueAt_none fun u hu e => absurd e (h u hu)]; rfl

theorem valueAt_some {S : Sorts} {b : Bool} {r : Nat} {v : Val S} : ∀ {us : List (Nat × Shape)} {vs : List (Val S)}, valueAt b r us vs = some v → ∃ u ∈ us, u.1 = r ∧ u.2.isMarked = b
  | [], _, h => by unfold valueAt at h; cases h
  | _ :: _, [], h => by unfold valueAt at h; cases h
  | u :: us, _ :: vs, h => by
    unfold valueAt at h
    split at h
    · next hu => rw [Bool.and_eq_true] at hu; exact ⟨u, .head _, Nat.eq_of_beq_eq_true hu.1, eq_of_beq hu.2⟩
    · obtain ⟨u', hm, hu⟩ := valueAt_some h; exact ⟨u', .tail _ hm, hu⟩

theorem valueAt_map {S : Sorts} {b : Bool} {r : Nat} (f : Val S → Val S) : ∀ (us : List (Nat × Shape)) (vs : List (Val S)), valueAt b r us (vs.map f) = (valueAt b r us vs).map f
  | [], _ => by unfold valueAt; rfl
  | _ :: _, [] => by unfold valueAt; rfl
  | u :: us, v :: vs => by
    rw [List.map_cons]
    unfold valueAt
    split
    · rfl
    · exact valueAt_map f us vs

/-- A filling says that the unknowns are these values. -/
structure Are {S : Sorts} (us : Given S) (vs : List (Val S)) (F : Filling S) : Prop where
  symbols : F.unknown = us.symbols vs
  marks : ∀ u ∈ us.spots, u.2.isMarked = true → F.marks u.1 = us.marks vs u.1

theorem symbols_map {S : Sorts} {us : Given S} {vs : List (Val S)} (G : Filling S) (h : ∀ u ∈ us.spots, u.2.isMarked = false → (us.symbols vs u.1).isSome = true) (r : Nat) :
    us.symbols (vs.map G.val) r = (us.symbols vs r).map G.lang := by
  unfold symbols
  rw [valueAt_map]
  cases hv : valueAt false r us.spots vs with
  | none => rfl
  | some v =>
    obtain ⟨u, hu, rfl, hm⟩ := valueAt_some hv
    have hs := h u hu hm
    unfold symbols at hs
    rw [hv] at hs
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hs
    have hl : Val.language? v = some l := hl
    have e := Val.language?_eq_some.1 hl
    subst e
    show Val.language? (G.val l.val) = (Val.language? l.val).map G.lang
    rw [hl]
    exact Val.language?_eq_some.2 rfl

theorem marks_map {S : Sorts} {us : Given S} {vs : List (Val S)} (G : Filling S) (r : Nat) : us.marks (vs.map G.val) r = (us.marks vs r).map G.thing := by
  unfold marks
  rw [valueAt_map]
  cases valueAt true r us.spots vs with
  | none => rfl
  | some v =>
    show thing? (G.val v) = (thing? v).map G.thing
    unfold thing?
    by_cases hv : isThing v = true
    · rw [dite_eq_left hv, dite_eq_left ((G.isThing_eq v).trans hv)]; rfl
    · rw [dite_eq_right hv, dite_eq_right (by rw [G.isThing_eq]; exact hv)]; rfl

variable [DecidableEq (Value M)]

/-- What is known of all of them, when each term fits. -/
def known (us : Given M.toSorts) : Knowledge M.toSorts := ((ofFree us.free).withTerms us.terms).getD .nothing

/-- Whether the terms fit, and all numbers are `n` at least. -/
def fits (us : Given M.toSorts) (n : Nat) : Bool := ((ofFree us.free).withTerms us.terms).isSome && us.spots.all fun u => Nat.ble n u.1

variable {us : Given M.toSorts}

theorem known_of {n : Nat} (h : us.fits n = true) : (ofFree us.free).withTerms us.terms = some us.known := by
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 h).1
  rw [known, hK]; rfl

theorem spots_above {n : Nat} (h : us.fits n = true) {r : Nat} (hr : r < n) : ∀ u ∈ us.spots, u.1 ≠ r := fun u hu e => by
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 u hu
  rw [Nat.ble_eq] at this; omega

/-! ### Which unknowns there are -/

/-- Something is known of no others than these unknowns, and no mark is known to be none. -/
structure Lists (K : Knowledge M.toSorts) (us : List (Nat × Shape)) : Prop where
  shape : ∀ r, (K.shape r).isSome = true ↔ ∃ u ∈ us, u.1 = r ∧ u.2.isMarked = false
  marks : ∀ r, (K.marks r).isKnown = true → ∃ u ∈ us, u.1 = r ∧ u.2.isMarked = true
  used : ∀ r, K.marks r ≠ .unused
  closed : K.Closed

omit [DecidableEq (Value M)] in
theorem ofFree_lists (us : List (Nat × Shape)) : Lists (ofFree us : Knowledge M.toSorts) us where
  shape r := by
    show ((us.find? fun u => Nat.beq u.1 r && !u.2.isMarked).map (·.2)).isSome = true ↔ _
    rw [Option.isSome_map, List.find?_isSome]
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true']
  marks r h := by
    have h : (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && u.2.isMarked with | some u => u.2.ofMark .anything | none => OfMark.anything).isKnown = true := h
    split at h
    · next u hu =>
      have := List.find?_some hu
      simp only [Bool.and_eq_true, Nat.beq_eq] at this
      exact ⟨u, List.mem_of_find?_eq_some hu, this.1, this.2⟩
    · cases h
  used r h := by
    have h : (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && u.2.isMarked with | some u => u.2.ofMark .anything | none => OfMark.anything) = .unused := h
    split at h
    · next u _ => cases hs : u.2 <;> rw [hs] at h <;> cases h
    · cases h
  closed _ _ _ h := by cases h

theorem Lists.also {K : Knowledge M.toSorts} {us : List (Nat × Shape)} (h : Lists K us) {t : Term M.toSorts} (ht : t.fits K = true) : Lists (K.also t) (us ++ [(t.ref, t.shape)]) where
  shape r := by
    show (if (r : Nat) = t.ref ∧ t.shape.isMarked = false then some t.shape else K.shape r).isSome = true ↔ _
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
    split
    · next c => exact iff_of_true rfl (.inr ⟨c.1.symm, c.2⟩)
    · next c => exact ((h.shape r).trans ⟨.inl, fun h => h.resolve_right fun e => c ⟨e.1.symm, e.2⟩⟩)
  marks r hr := by
    have hr : (if r = t.ref then t.shape.ofMark (K.marks r) else K.marks r).isKnown = true := hr
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
    split at hr
    · next c =>
      cases hs : t.shape <;> rw [hs] at hr <;> first
        | exact .inl (h.marks r hr)
        | exact .inr ⟨c.symm, rfl⟩
    · exact .inl (h.marks r hr)
  used r hr := by
    have hr : (if r = t.ref then t.shape.ofMark (K.marks r) else K.marks r) = .unused := hr
    split at hr
    · cases hs : t.shape <;> rw [hs] at hr <;> first
        | exact h.used r hr
        | cases hr
    · exact h.used r hr
  closed op vs v hm := by
    have hs := of_decide_eq_true (Bool.and_eq_true_iff.1 ht).2
    have hm : (if op = t.op ∧ vs = t.args then some t.val else K.make op vs) = some v := hm
    split at hm
    · next e =>
      cases hm
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨shapesOf_also (shapeOfTerm_args hs), ?_⟩
      unfold Term.val
      cases hk : t.shape.isMarked with
      | false => show (if (t.ref : Nat) = t.ref ∧ t.shape.isMarked = false then some t.shape else _).isSome = true; rw [ite_eq_left ⟨rfl, hk⟩]; rfl
      | true =>
        show ((K.also t).marks t.ref).isKnown = true
        show (if (t.ref : Nat) = t.ref then t.shape.ofMark (K.marks t.ref) else _).isKnown = true
        rw [ite_eq_left rfl]
        have new := (Bool.and_eq_true_iff.1 ht).1
        unfold Term.isNew at new
        cases hs : t.shape <;> rw [hs] at hk new <;> first | rfl | (cases hk; done) | cases new
    · have hc := h.closed op vs v hm
      exact ⟨shapesOf_also hc.1, settled_also hc.2⟩

theorem Lists.withTerms : ∀ {ts : List (Term M.toSorts)} {K K' : Knowledge M.toSorts} {us : List (Nat × Shape)}, Lists K us → K.withTerms ts = some K' →
    Lists K' (us ++ ts.map fun t => (t.ref, t.shape))
  | [], _, _, _, h, hK => by cases hK; rw [List.map_nil, List.append_nil]; exact h
  | t :: ts, K, K', us, h, hK => by
    unfold Knowledge.withTerms at hK
    split at hK
    · next ht => have := (h.also ht).withTerms hK; rwa [List.append_assoc] at this
    · cases hK

theorem known_lists {n : Nat} (h : us.fits n = true) : Lists us.known us.spots := (ofFree_lists us.free).withTerms (known_of h)

/-- A Symbol of which nothing is known is none of the unknowns. -/
theorem symbols_unknown {n : Nat} (h : us.fits n = true) {vs : List (Value M)} {r : Ref} (hr : us.known.shape r = none) : us.symbols vs r = none := by
  unfold symbols
  rw [valueAt_none fun u hu e => ?_]; · rfl
  cases hm : u.2.isMarked with
  | true => rfl
  | false => have := ((known_lists h).shape r).2 ⟨u, hu, e, hm⟩; rw [hr] at this; cases this

/-- Two fillings with the same values for the unknowns say the same of them. -/
theorem Are.same {n : Nat} (h : us.fits n = true) {vs : List (Value M)} {F G : Filling M.toSorts} (hF : us.Are vs F) (hG : us.Are vs G) :
    F.unknown = G.unknown ∧ ∀ r, (us.known.marks r).isKnown = true → F.marks r = G.marks r := by
  refine ⟨hF.symbols.trans hG.symbols.symm, fun r hr => ?_⟩
  obtain ⟨u, hu, rfl, hm⟩ := (known_lists h).marks r hr
  rw [hF.marks u hu hm, hG.marks u hu hm]

/-! ### A filling that has the values of all of them -/

/-- A filling has a value of its shape for each free unknown, and for each term what its operation gives. -/
structure Holds (us : Given M.toSorts) (F : Filling M.toSorts) : Prop where
  free : ∀ u ∈ us.free, ∃ w, F.at? u.2.isMarked u.1 = some w ∧ u.2.Has w
  terms : ∀ t ∈ us.terms, ∃ w, F.at? t.shape.isMarked t.ref = some w ∧ t.op.value (t.args.map F.val) = some w

omit [DecidableEq (Value M)] in
theorem free_knows {us : List (Nat × Shape)} {F : Filling M.toSorts} (h : ∀ u ∈ us, ∃ w, F.at? u.2.isMarked u.1 = some w ∧ u.2.Has w) (says : ∀ r s, F.unsaid r s = false)
    (free : ∀ r, F.fixed r = false) (tells : ∀ r, F.secret r = false) : (F.only (ofFree us)).Knows (ofFree us) where
  known r hr := by show (if ((ofFree us : Knowledge M.toSorts).shape r).isSome = true then F.unknown r else none) = none; rw [hr]; rfl
  has r s hs := by
    have e : (us.find? fun u => Nat.beq u.1 r && !u.2.isMarked).map (·.2) = some s := hs
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
    have hr := List.find?_some hu
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hr
    obtain ⟨w, hw, has⟩ := h u (List.mem_of_find?_eq_some hu)
    rw [hr.2, hr.1] at hw
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact ⟨l, by show (if ((ofFree us : Knowledge M.toSorts).shape r).isSome = true then F.unknown r else none) = some l; rw [hs]; exact hl, has⟩
  made _ _ _ _ hm := by cases hm
  marks r := by
    show (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && u.2.isMarked with | some u => u.2.ofMark .anything | none => OfMark.anything).Says (F.marks r)
    split
    · next u hu =>
      have hr := List.find?_some hu
      simp only [Bool.and_eq_true, Nat.beq_eq] at hr
      obtain ⟨w, hw, has⟩ := h u (List.mem_of_find?_eq_some hu)
      rw [hr.2, hr.1] at hw
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hw
      rw [hl]
      cases hs : u.2 <;> rw [hs] at has <;> first
        | trivial
        | (obtain ⟨v, hv⟩ := l
           cases has
           exact ⟨_, rfl, by assumption⟩)
    · trivial
  unsaid r s h := by have h : F.unsaid r s = true := h; rw [says] at h; cases h
  shared r h := by have h : F.shared r = true := h; rw [F.shared_of_fixed (free r)] at h; cases h
  stays r h := by have h : F.stays r = true := h; rw [(Bool.or_eq_false_iff.1 (free r)).2] at h; cases h
  secret r h := by have h : F.secret r = true := h; rw [tells r] at h; cases h

theorem terms_know {F : Filling M.toSorts} (says : ∀ r s, F.unsaid r s = false) (free : ∀ r, F.fixed r = false) (tells : ∀ r, F.secret r = false) :
    ∀ {ts : List (Term M.toSorts)} {K K' : Knowledge M.toSorts} {us : List (Nat × Shape)}, Lists K us → (F.only K).Knows K → K.withTerms ts = some K' →
      (∀ t ∈ ts, ∃ w, F.at? t.shape.isMarked t.ref = some w ∧ t.op.value (t.args.map F.val) = some w) → (F.only K').Knows K'
  | [], _, _, _, _, hF, hK, _ => by cases hK; exact hF
  | t :: ts, K, K', us, hl, hF, hK, h => by
    unfold Knowledge.withTerms at hK
    split at hK
    case h_2 => cases hK
    next ht =>
    refine terms_know says free tells (hl.also ht) ?_ hK fun t ht => h t (.tail _ ht)
    obtain ⟨w, hw, hv⟩ := h t (.head _)
    have args := shapeOfTerm_args (of_decide_eq_true (Bool.and_eq_true_iff.1 ht).2)
    have same : t.args.map (F.only K).val = t.args.map F.val :=
      shapesOf_map (G := F) (fun r hr => by show (if (K.shape r).isSome = true then F.unknown r else none) = _; rw [ite_eq_left hr]) hF.unknown_ne (fun _ _ => rfl) args
    obtain ⟨next, closed⟩ := hF.also hl.closed ht
    refine next.transport closed (fun r hr => ?_) (fun r _ => ?_) (fun r hr => ?_) (hl.also ht).used rfl says free tells
    · show (if (r : Nat) = t.ref ∧ t.shape.isMarked = false then t.value (F.only K) else if (K.shape r).isSome = true then F.unknown r else none) =
        if ((K.also t).shape r).isSome = true then F.unknown r else none
      rw [ite_eq_left hr]
      split
      · next c =>
        rw [c.2] at hw
        obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hw
        rw [Term.value, same, hv, show (r : Nat) = t.ref from c.1, hl]
        exact Val.language?_eq_some.2 rfl
      · next c =>
        have hr : (if (r : Nat) = t.ref ∧ t.shape.isMarked = false then some t.shape else K.shape r).isSome = true := hr
        rw [ite_eq_right c] at hr
        rw [ite_eq_left hr]
    · show (if (r : Nat) = t.ref ∧ t.shape.isMarked = true then t.thing (F.only K) else F.marks r) = F.marks r
      split
      · next c =>
        rw [c.2] at hw
        obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hw
        rw [Term.thing, same, hv, show (r : Nat) = t.ref from c.1, hl]
        show thing? l.val = some l
        unfold thing?; rw [dite_eq_left l.isThing]
      · rfl
    · show (if ((K.also t).shape r).isSome = true then F.unknown r else none) = none
      rw [hr]; rfl

end Given

/-- The same filling, where the unknowns are these values, and no other Symbol is unknown. -/
def Filling.having {S : Sorts} (F : Filling S) (us : Given S) (vs : List (Val S)) : Filling S where
  addr := F.addr
  shared := F.shared
  addr_inj := F.addr_inj
  stays := F.stays
  unknown := us.symbols vs
  marks := F.marks
  unsaid := F.unsaid
  secret := F.secret

/-- What is known of the unknowns of a state is so for every filling that has their values. -/
theorem Given.Holds.knows [DecidableEq (Value M)] {us : Given M.toSorts} {n : Nat} (fits : us.fits n = true) {F : Filling M.toSorts} (h : us.Holds F) {vs : List (Value M)}
    (same : ∀ r, (us.known.shape r).isSome = true → F.unknown r = us.symbols vs r) (says : ∀ r s, F.unsaid r s = false) (free : ∀ r, F.fixed r = false) (tells : ∀ r, F.secret r = false) :
    (F.having us vs).Knows us.known := by
  have hl := known_lists fits
  refine (terms_know says free tells (ofFree_lists us.free) (free_knows h.free says free tells) (known_of fits) h.terms).transport hl.closed (fun r hr => ?_) (fun _ _ => rfl)
    (fun r hr => symbols_unknown fits hr) hl.used rfl says free tells
  show (if (us.known.shape r).isSome = true then F.unknown r else none) = _
  rw [ite_eq_left hr]; exact same r hr

/-! ## Values that fit -/

section
variable {F : Filling M.toSorts} {K : Knowledge M.toSorts}

/-- Whether a shape has all integers between two bounds. -/
def spans (a b l m : Option Int) : Bool :=
  (match l, a with | none, _ => true | some l, some a => decide (l ≤ a) | some _, none => false) && match m, b with | none, _ => true | some m, some b => decide (b ≤ m) | some _, none => false

theorem spans_sound {a b l m : Option Int} {n : Int} (h : spans a b l m = true) (hn : liesIn a b n = true) : liesIn l m n = true := by
  rw [liesIn_iff] at hn ⊢
  simp only [spans, Bool.and_eq_true] at h
  refine ⟨fun c e => ?_, fun c e => ?_⟩
  · subst e
    cases a with
    | none => cases h.1
    | some a => have := of_decide_eq_true h.1; have := hn.1 a rfl; omega
  · subst e
    cases b with
    | none => cases h.2
    | some b => have := of_decide_eq_true h.2; have := hn.2 b rfl; omega

/-- Whether a value has a shape, by what is known of it. Of an integer that are its bounds, with what was answered. -/
def Knowledge.hasShape (K : Knowledge M.toSorts) (v : Value M) (s : Shape) : Bool :=
  (K.shapeOf v).any (·.le s) || match s with
    | .integer l m => K.isInteger v && (K.span v).any fun (a, b) => spans a b l m
    | .whole l m => (K.shapeOf v).isSome && (K.isNumber v && (K.limits v).isSome && (K.span v).any fun (a, b) => spans a b l m)
    | _ => false

theorem hasShape_sound (hF : F.Knows K) {v : Value M} {s : Shape} (h : K.hasShape v s = true) : s.Has (F.val v) ∧ K.settled v = true := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain ⟨s', hs, hl⟩ := (Option.any_eq_true _ _).1 h
    exact ⟨(shapeOf_has hF hs).le hl, settled_of hs⟩
  · split at h
    case h_3 => cases h
    case h_2 =>
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨hs, ⟨hv, hl⟩, h⟩ := h
      obtain ⟨⟨a, b⟩, hl⟩ := Option.isSome_iff_exists.1 hl
      obtain ⟨n, hn, -⟩ := limits_sound hF hl
      obtain ⟨⟨a, b⟩, hab, hs'⟩ := (Option.any_eq_true _ _).1 h
      obtain ⟨x, hx⟩ := isNumber_sound hF hv
      have lies := spans_sound hs' (span_sound hF hn hab)
      rw [hx] at hn ⊢
      exact ⟨.whole x n lies (wholeOf_iff.1 hn), settled_iff.2 (.inr hs)⟩
    next l m =>
    rw [Bool.and_eq_true] at h
    obtain ⟨n, hn⟩ := isInteger_sound hF h.1
    obtain ⟨⟨a, b⟩, hab, hs⟩ := (Option.any_eq_true _ _).1 h.2
    refine ⟨by rw [hn]; exact .integer n (spans_sound hs (span_sound hF (by rw [hn]; rfl) hab)), ?_⟩
    have hi := h.1
    unfold Knowledge.isInteger at hi
    split at hi
    · rfl
    · next x =>
      unfold Knowledge.limits at hi
      simp only [show integerOf (.real x : Value M) = none from rfl] at hi
      split at hi
      · next hx =>
        have hx : (K.ofReal x).shape = some (.whole _ _) := hx
        cases ho : K.ofReal x <;> rw [ho] at hx <;> cases hx
      · next hx =>
        have hx : (K.ofReal x).shape = some (.integer _ _) := hx
        show (K.ofReal x).known.isSome = true
        cases ho : K.ofReal x <;> rw [ho] at hx <;> first | rfl | cases hx
      · cases hi
    · cases hi

variable [DecidableEq (Value M)]

/-- Whether an operation gives this value for these arguments. Nobody asks for other operations than the Number of an integer, and the sum of two integers. -/
def Knowledge.gives (K : Knowledge M.toSorts) (op : Op) (args : List (Value M)) (v : Value M) : Bool :=
  (K.shapeOf v).isSome && match op, args with
    | .toNumber, [u] => K.isInteger u && match K.asNumber u with
      | .ok w => decide (w = v)
      | .error _ => false
    | .sum, [u, t] => (K.isInteger u && K.isInteger t) && match K.plus u t with
      | .ok w => decide (w = v)
      | .error _ => false
    | _, _ => false

theorem gives_sound (hF : F.Knows K) {op : Op} {args : List (Value M)} {v : Value M} (h : K.gives op args v = true) :
    op.value (args.map F.val) = some (F.val v) ∧ K.settled v = true := by
  obtain ⟨hv, h⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨?_, settled_iff.2 (.inr hv)⟩
  split at h
  case h_3 => cases h
  · next u =>
    rw [Bool.and_eq_true] at h
    obtain ⟨n, hn⟩ := isInteger_sound hF h.1
    have h := h.2
    split at h
    case h_2 => cases h
    next w hw =>
    obtain rfl := of_decide_eq_true h
    rw [List.map_cons, List.map_nil, hn, asNumber_sound hF hn hw]; rfl
  · next u t =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨n, hn⟩ := isInteger_sound hF h.1.1
    obtain ⟨m, hm⟩ := isInteger_sound hF h.1.2
    have h := h.2
    split at h
    case h_2 => cases h
    next w hw =>
    obtain rfl := of_decide_eq_true h
    rw [List.map_cons, List.map_cons, List.map_nil, hn, hm, plus_sound hF hn hm hw]; rfl

/-- Whether a filling has for each unknown of a state a value that fits, by what is known: a free one has its shape, and the others are what their operations give. `F` says what the
unknowns are, and what it says can have unknowns of `K` in it. -/
def Given.arrives (us : Given M.toSorts) (K : Knowledge M.toSorts) (F : Filling M.toSorts) : Bool :=
  (us.free.all fun u => (F.at? u.2.isMarked u.1).any fun v => K.hasShape v u.2) &&
    us.terms.all fun t => (F.at? t.shape.isMarked t.ref).any fun v => K.gives t.op (t.args.map F.val) v

omit [DecidableEq (Value M)] in
theorem Filling.comp_at? {S : Sorts} (G F : Filling S) {b : Bool} {r : Nat} {v : Val S} (h : F.at? b r = some v) : (G.comp F).at? b r = some (G.val v) := by
  cases b with
  | false =>
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 (h : (F.unknown r).map (·.val) = some v)
    show ((G.comp F).unknown r).map (·.val) = _
    simp only [Filling.comp, hw]; rfl
  | true =>
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 (h : (F.marks r).map (·.val) = some v)
    show ((G.comp F).marks r).map (·.val) = _
    simp only [Filling.comp, hw]; rfl

/-- spec 027 FR3: where a run with unknowns comes to a state, every page comes to it that has values in their place. -/
theorem Given.arrives_sound {us : Given M.toSorts} {G : Filling M.toSorts} (hG : G.Knows K) (h : us.arrives K F = true) : us.Holds (G.comp F) := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨fun u hu => ?_, fun t ht => ?_⟩
  · obtain ⟨v, hv, hs⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 h₁ u hu)
    exact ⟨_, G.comp_at? F hv, (hasShape_sound hG hs).1⟩
  · obtain ⟨v, hv, hs⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 h₂ t ht)
    exact ⟨_, G.comp_at? F hv, by rw [Filling.comp_map]; exact (gives_sound hG hs).1⟩

/-- The same for values that say at once what the unknowns are. -/
def Given.fitsHere (us : Given M.toSorts) (K : Knowledge M.toSorts) (vs : List (Value M)) : Bool :=
  us.arrives K { addr := fun r => r, addr_inj := .inl, unknown := us.symbols vs, marks := us.marks vs }

/-- There is a value for each. -/
theorem Given.arrives_all {us : Given M.toSorts} (h : us.arrives K F = true) : ∀ u ∈ us.spots, ∃ v, F.at? u.2.isMarked u.1 = some v := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  · obtain ⟨v, hv, -⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 h₁ u hu)
    exact ⟨v, hv⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    obtain ⟨v, hv, -⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 h₂ t ht)
    exact ⟨v, hv⟩

/-- Two fillings that say the same of what is known give the same for the values of the unknowns of a state. So two runs that come to it have the same values there. -/
theorem Given.arrives_same {us : Given M.toSorts} {G G' : Filling M.toSorts} (hG : G.Knows K) (h : us.arrives K F = true) (hu : G.unknown = G'.unknown)
    (hm : ∀ r, (K.marks r).isKnown = true → G.marks r = G'.marks r) :
    ∀ u ∈ us.spots, ∃ v, F.at? u.2.isMarked u.1 = some v ∧ G.val v = G'.val v := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
  have same {v : Value M} (hs : K.settled v = true) : G.val v = G'.val v := shapeOf_val (fun r _ => congrFun hu r) hG.unknown_ne hm hs
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  · obtain ⟨v, hv, hs⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 h₁ u hu)
    exact ⟨v, hv, same (hasShape_sound hG hs).2⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    obtain ⟨v, hv, hs⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 h₂ t ht)
    exact ⟨v, hv, same (gives_sound hG hs).2⟩

/-- So the values of one of two such runs are those of the other one. -/
theorem Given.Are.swap {us : Given M.toSorts} {vs : List (Value M)} {G G' H : Filling M.toSorts} (hG : G.Knows K) (hF : us.Are vs F) (h : us.arrives K F = true)
    (hu : G.unknown = G'.unknown) (hm : ∀ r, (K.marks r).isKnown = true → G.marks r = G'.marks r) (hH : us.Are (vs.map G'.val) H) : us.Are (vs.map G.val) H := by
  have same := Given.arrives_same hG h hu hm
  refine ⟨hH.symbols.trans (funext fun (r : Nat) => ?_), fun u hs hk => (hH.marks u hs hk).trans ?_⟩
  · show (Given.valueAt false r us.spots (vs.map G'.val)).bind Val.language? = (Given.valueAt false r us.spots (vs.map G.val)).bind Val.language?
    rw [Given.valueAt_map, Given.valueAt_map]
    cases hv : Given.valueAt false r us.spots vs with
    | none => rfl
    | some v =>
      obtain ⟨u, hs, rfl, hk⟩ := Given.valueAt_some hv
      obtain ⟨v', e, he⟩ := same u hs
      rw [hk] at e
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 (e : (F.unknown u.1).map (·.val) = some v')
      rw [hF.symbols] at hl
      have hl : Val.language? v = some l := by rw [← hl]; show _ = (Given.valueAt false u.1 us.spots vs).bind Val.language?; rw [hv]; rfl
      obtain rfl := Val.language?_eq_some.1 hl
      show Val.language? (G'.val l.val) = Val.language? (G.val l.val)
      rw [he]
  · show (Given.valueAt true u.1 us.spots (vs.map G'.val)).bind thing? = (Given.valueAt true u.1 us.spots (vs.map G.val)).bind thing?
    rw [Given.valueAt_map, Given.valueAt_map]
    obtain ⟨v', e, he⟩ := same u hs
    rw [hk] at e
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 (e : (F.marks u.1).map (·.val) = some v')
    rw [hF.marks u hs hk] at hl
    have hl : (Given.valueAt true u.1 us.spots vs).bind thing? = some l := hl
    obtain ⟨v, hv, ht⟩ := Option.bind_eq_some_iff.1 hl
    rw [hv]
    have e : l.val = v := by
      unfold thing? at ht
      split at ht
      · cases ht; rfl
      · cases ht
    show thing? (G'.val v) = thing? (G.val v)
    rw [← e, he]

/-- Where nothing is unknown, a filling has these values as they are. -/
theorem Given.arrives_here {us : Given M.toSorts} (h : us.arrives Knowledge.nothing F = true) : us.Holds F := by
  have hG : (Filling.same : Filling M.toSorts).Knows Knowledge.nothing := Filling.Pure.knows ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨fun u hu => ?_, fun t ht => ?_⟩
  · obtain ⟨v, hv, hs⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 h₁ u hu)
    exact ⟨_, hv, by have := (hasShape_sound hG hs).1; rwa [Filling.same_val] at this⟩
  · obtain ⟨v, hv, hs⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 h₂ t ht)
    exact ⟨_, hv, by have := (gives_sound hG hs).1; rwa [Filling.same_val, Filling.same_map] at this⟩

/-- `F` says what the unknowns of a state are, in a run with unknowns, and `G` what the unknowns of that run are. So the unknowns of the state are these values with `G` filled in. -/
theorem Given.comes {us : Given M.toSorts} {n : Nat} (fits : us.fits n = true) {vs : List (Value M)} {G : Filling M.toSorts} (hG : G.Knows K) (hF : us.Are vs F) (h : us.arrives K F = true)
    (says : ∀ r s, (G.comp F).unsaid r s = false) (free : ∀ r, (G.comp F).fixed r = false) (tells : ∀ r, (G.comp F).secret r = false) :
    (∀ r, us.symbols (vs.map G.val) r = (F.unknown r).map G.lang) ∧ us.Are (vs.map G.val) ((G.comp F).having us (vs.map G.val)) ∧ ((G.comp F).having us (vs.map G.val)).Knows us.known := by
  have symbols (r : Nat) : us.symbols (vs.map G.val) r = (F.unknown r).map G.lang := by
    rw [hF.symbols]
    refine us.symbols_map G (fun u hu hm => ?_) r
    obtain ⟨v, hv⟩ := Given.arrives_all h u hu
    rw [hm] at hv
    obtain ⟨l, hl, -⟩ := Option.map_eq_some_iff.1 hv
    rw [← hF.symbols, hl]; rfl
  refine ⟨symbols, ⟨rfl, fun u hu hm => ?_⟩, (Given.arrives_sound hG h).knows fits (fun r hr => ?_) says free tells⟩
  · obtain ⟨v, hv⟩ := Given.arrives_all h u hu
    rw [hm] at hv
    obtain ⟨l, hl, -⟩ := Option.map_eq_some_iff.1 hv
    rw [us.marks_map G, ← hF.marks u hu hm]
    show (G.comp F).marks u.1 = _
    simp only [Filling.comp, hl]; rfl
  · rw [symbols]
    obtain ⟨u, hu, rfl, hm⟩ := ((known_lists fits).shape r).1 hr
    obtain ⟨v, hv⟩ := Given.arrives_all h u hu
    rw [hm] at hv
    obtain ⟨l, hl, -⟩ := Option.map_eq_some_iff.1 hv
    have hl : F.unknown u.1 = some l := hl
    simp only [Filling.comp, hl]; rfl

end

end Facts
