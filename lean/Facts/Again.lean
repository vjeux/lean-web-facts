import Facts.Compose
import Facts.Ground
import Facts.Opened

/-!
# Back at the beginning of a round

A run with unknowns went through one round of a loop and is at the same place again. What the rounds change has other values now, and the cells that come next are behind those that the round has
made. `Again.filling` says what the unknowns of the round's beginning are then. All that was known there is so again (`again_knows`), and the real store is the one of that beginning
(`again_filled`, spec 028 DEC-5). The cells that were there before the loop stay where they are. So a loop that makes a new Environment Record for each round isn't one of these yet.
-/

namespace Facts.Exact

open Ecma Ecma.Machine EcmaEngine

namespace Again

/-- What the unknowns are at the next beginning: those of the round have the values `ys`, and the others stand for themselves. -/
def unknown (K : Knowledge sorts) (us : List (Nat × Shape)) (ys : List (Val sorts)) (r : Ref) : Option (LanguageValue sorts) :=
  ((Given.valueAt false r us ys).bind Val.language?).or (if (K.shape r).isSome = true then some ⟨.sym r, rfl⟩ else none)

def marks (K : Knowledge sorts) (us : List (Nat × Shape)) (ys : List (Val sorts)) (r : Nat) : Option (Thing sorts) :=
  ((Given.valueAt true r us ys).bind thing?).or (if (K.marks r).isKnown = true then some ⟨mark r, rfl⟩ else none)

/-- The filling that says it for the real run, where `G` says it for the run with unknowns at the end of the round, and `T` where the cells of its beginning are then. -/
def filling (L : Knowledge sorts) (T G : Filling sorts) : Filling sorts where
  addr := (G.comp T).addr
  shared := (G.comp T).shared
  stays := (G.comp T).stays
  addr_inj := (G.comp T).addr_inj
  unknown r := if (L.shape r).isSome = true then (G.comp T).unknown r else none
  marks := (G.comp T).marks
  unsaid := (G.comp T).unsaid
  secret := (G.comp T).secret

end Again

variable {p : Profile} {answers : Answers} {K L : Knowledge sorts} {T G : Filling sorts} {us : List (Nat × Shape)} {ys : List (Val sorts)}

/-- Where something is known of an unknown, it is what it is for the filling before. -/
theorem again_old (hT : T.unknown = Again.unknown K us ys) {r : Ref} (new : Given.valueAt false r us ys = none) (hr : (K.shape r).isSome = true) (hG : G.unknown r ≠ none) :
    (G.comp T).unknown r = G.unknown r := by
  have e : T.unknown r = some ⟨.sym r, rfl⟩ := by rw [hT]; unfold Again.unknown; rw [new, ite_eq_left hr]; rfl
  simp only [Filling.comp, e]
  cases hu : G.unknown r with
  | none => exact absurd hu hG
  | some w => exact congrArg some (LanguageValue.same (G.val_sym_unknown hu))

theorem again_marks (hT : T.marks = Again.marks K us ys) {r : Nat} (new : Given.valueAt true r us ys = none) (hr : (K.marks r).isKnown = true) (hG : G.marks r ≠ none) :
    (G.comp T).marks r = G.marks r := by
  have e : T.marks r = some ⟨mark r, rfl⟩ := by rw [hT]; unfold Again.marks; rw [new, ite_eq_left hr]; rfl
  simp only [Filling.comp, e]
  cases hu : G.marks r with
  | none => exact absurd hu hG
  | some w =>
    refine congrArg some ?_
    have h := G.val_mark hu
    cases w
    simp only [Filling.thing, h]

/-- An unknown of the round is the value that the round has for it. -/
theorem again_new (hT : T.unknown = Again.unknown K us ys) {r : Ref} {l : LanguageValue sorts} (h : Given.valueAt false r us ys = some l.val) :
    (G.comp T).unknown r = some (G.lang l) := by
  have e : T.unknown r = some l := by
    rw [hT]; unfold Again.unknown
    rw [h, show (some l.val).bind Val.language? = some l from Val.language?_eq_some.2 rfl]; rfl
  simp only [Filling.comp, e]

theorem again_new_marks (hT : T.marks = Again.marks K us ys) {r : Nat} {w : Thing sorts} (h : Given.valueAt true r us ys = some w.val) : (G.comp T).marks r = some (G.thing w) := by
  have e : T.marks r = some w := by
    rw [hT]; unfold Again.marks
    rw [h, show (some w.val).bind thing? = some w from thing_of w]; rfl
  simp only [Filling.comp, e]

/-! ## What is known there -/

/-- What the unknowns are for the real run at the next beginning is what they were before, but for those of the round, which have their new values. `F` is the filling before the loop. -/
theorem again_opening {F : Filling sorts} (hF : Filling.Knows (M := withAnswers p answers) F K)
    (later : ∀ r, (K.shape r).isSome = true → G.unknown r = F.unknown r) (laterMarks : ∀ r, (K.marks r).isKnown = true → G.marks r = F.marks r)
    (fit : Fits (M := withAnswers p answers) G us ys) (hT : T.unknown = Again.unknown K us ys) (hM : T.marks = Again.marks K us ys) :
    (∀ r, ((Knowledge.opening (M := withAnswers p answers) K us).shape r).isSome = true → (Filling.opening (M := withAnswers p answers) F us (ys.map G.val)).unknown r = (G.comp T).unknown r) ∧
      ∀ r, ((Knowledge.opening (M := withAnswers p answers) K us).marks r).isKnown = true → (Filling.opening (M := withAnswers p answers) F us (ys.map G.val)).marks r = (G.comp T).marks r := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have hr : (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && !u.2.isMarked with | some u => some u.2 | none => K.shape r).isSome = true := hr
    show ((Given.valueAt false r us (ys.map G.val)).bind Val.language?).or (F.unknown r) = _
    split at hr
    · next u hu =>
      have e := List.find?_some hu
      simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at e
      have hm := List.mem_of_find?_eq_some hu
      obtain ⟨v, hv, lang⟩ : ∃ v : Val sorts, Given.valueAt false r us ys = some v ∧ v.isLanguageValue = true := by
        obtain ⟨v, hv, _, _, lang⟩ := fit u hm
        rw [e.1, e.2] at hv
        exact ⟨v, hv, lang e.2⟩
      rw [again_new hT (l := ⟨v, lang⟩) hv, Given.valueAt_map, hv]
      show (Val.language? (G.val v)).or _ = _
      rw [show Val.language? (G.val v) = some (G.lang ⟨v, lang⟩) from Val.language?_eq_some.2 rfl]; rfl
    · next hn =>
      have none_ : ∀ vs, Given.valueAt (S := sorts) false r us vs = none := fun vs => Given.valueAt_none fun u hu e => by
        have := List.find?_eq_none.1 hn u hu
        simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', not_and, Bool.not_eq_false] at this
        exact this e
      rw [none_, again_old hT (none_ ys) hr (by rw [later r hr]; exact hF.unknown_ne r hr), later r hr]; rfl
  · have hr : (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && u.2.isMarked with | some u => u.2.ofMark (K.marks r) | none => K.marks r).isKnown = true := hr
    show ((Given.valueAt true r us (ys.map G.val)).bind thing?).or (F.marks r) = _
    split at hr
    · next u hu =>
      have e := List.find?_some hu
      simp only [Bool.and_eq_true, Nat.beq_eq] at e
      have hm := List.mem_of_find?_eq_some hu
      obtain ⟨w, hv⟩ : ∃ w : Thing sorts, Given.valueAt true r us ys = some w.val := by
        obtain ⟨v, hv, _, there, _⟩ := fit u hm
        rw [e.1, e.2] at hv
        exact ⟨⟨v, there⟩, hv⟩
      rw [again_new_marks hM hv, Given.valueAt_map, hv]
      show (thing? (G.val w.val)).or _ = _
      rw [show thing? (G.val w.val) = some (G.thing w) from thing_of (G.thing w)]; rfl
    · next hn =>
      have none_ : ∀ vs, Given.valueAt (S := sorts) true r us vs = none := fun vs => Given.valueAt_none fun u hu e => by
        have := List.find?_eq_none.1 hn u hu
        simp only [Bool.and_eq_true, Nat.beq_eq, not_and, Bool.not_eq_true] at this
        exact this e
      have there : G.marks r ≠ none := by
        rw [laterMarks r hr]
        have said := hF.marks r
        cases hk : K.marks r with
        | integer a b => rw [hk] at said; obtain ⟨n, hn, _⟩ := said; rw [hn]; exact nofun
        | _ => rw [hk] at hr; cases hr
      rw [none_, again_marks hM (none_ ys) hr there, laterMarks r hr]; rfl

/-- spec 028 DEC-5: at the next beginning all that was known at the first one is so, for the values that the round has made. In the run with unknowns no cell is shared, none has to stay, and
of each field something is said, and `T` says nothing else. The names of which nothing is said are the same. -/
theorem again_knows {F : Filling sorts} (hF : Filling.Knows (M := withAnswers p answers) F K) (closed : Knowledge.Closed (M := withAnswers p answers) K)
    (new : Knowledge.areNew (M := withAnswers p answers) K us = true) (later : ∀ r, (K.shape r).isSome = true → G.unknown r = F.unknown r)
    (laterMarks : ∀ r, (K.marks r).isKnown = true → G.marks r = F.marks r) (fit : Fits (M := withAnswers p answers) G us ys) (hT : T.unknown = Again.unknown K us ys)
    (hM : T.marks = Again.marks K us ys) (used : ∀ r, K.marks r ≠ .unused) (says : ∀ r s, (G.comp T).unsaid r s = true → K.saysOf r s = false)
    (free : ∀ r, (G.comp T).fixed r = false) (tells : ∀ r, (G.comp T).secret r = false) :
    Filling.Knows (M := withAnswers p answers) (Again.filling (Knowledge.opening (M := withAnswers p answers) K us) T G) (Knowledge.opening (M := withAnswers p answers) K us) := by
  obtain ⟨knows, closed'⟩ := hF.opening closed new fit.have
  obtain ⟨unknown, marks⟩ := again_opening (answers := answers) (p := p) hF later laterMarks fit hT hM
  let L := Knowledge.opening (M := withAnswers p answers) K us
  have unknown' (r : Ref) (hr : (L.shape r).isSome = true) : (Filling.opening (M := withAnswers p answers) F us (ys.map G.val)).unknown r = (Again.filling L T G).unknown r := by
    rw [unknown r hr]; exact (ite_eq_left hr).symm
  refine ⟨fun r hr => ?_, fun r s hr => ?_, fun op vs v w hm hv => ?_, fun r => ?_, fun r s h => says r s h, fun r h => ?_, fun r h => ?_, fun r h => ?_, nofun⟩
  · show (if (L.shape r).isSome = true then _ else none) = none
    rw [show L.shape r = none from hr]; rfl
  · obtain ⟨w, hw, hs⟩ := knows.has r s hr
    exact ⟨w, by rw [← unknown' r (by rw [show L.shape r = some s from hr]; rfl)]; exact hw, hs⟩
  · have hc := closed' op vs v hm
    rw [← shapesOf_map (M := withAnswers p answers) unknown' knows.unknown_ne marks hc.1] at hv
    rw [← shapeOf_val (M := withAnswers p answers) unknown' knows.unknown_ne marks hc.2]
    exact knows.made op vs v w hm hv
  · show (L.marks r).Says ((G.comp T).marks r)
    have said := knows.marks r
    cases hk : L.marks r with
    | anything => trivial
    | integer a b => rw [← marks r (by rw [show (Knowledge.opening (M := withAnswers p answers) K us).marks r = _ from hk]; rfl)]; rw [show (Knowledge.opening (M := withAnswers p answers) K us).marks r = _ from hk] at said; exact said
    | unused =>
      have hk : (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && u.2.isMarked with | some u => u.2.ofMark (K.marks r) | none => K.marks r) = .unused := hk
      split at hk
      · next u _ => cases hs : u.2 <;> rw [hs] at hk <;> first | exact absurd hk (used r) | cases hk
      · exact absurd hk (used r)
  · have h : (G.comp T).shared r = true := h
    rw [(G.comp T).shared_of_fixed (free r)] at h; cases h
  · have h : (G.comp T).stays r = true := h
    rw [(Bool.or_eq_false_iff.1 (free r)).2] at h; cases h
  · have h : (G.comp T).secret r = true := h
    rw [tells r] at h; cases h

/-- The filling that says so has the same values as the two one after the other, for everything that is at the beginning of a round: for its cells, and for the unknowns of which something is
known. -/
theorem again_agree {K' : Knowledge sorts} {n : Nat} (L : Knowledge sorts) (has : ∀ r, (L.shape r).isSome = true → (G.comp T).unknown r ≠ none)
    (cells : ∀ r : Nat, r < n → (L.shape r).isSome = false → T.unknown r = none ∧ (K'.shape (T.addr r)).isSome = false) (hG : Filling.Knows (M := withAnswers p answers) G K') :
    Agree L n (G.comp T) (Again.filling L T G) where
  addr _ _ := rfl
  sym r hr := by
    by_cases hs : (L.shape r).isSome = true
    · cases hu : (G.comp T).unknown r with
      | none => exact absurd hu (has r hs)
      | some w => rw [(G.comp T).val_sym_unknown hu, (Again.filling L T G).val_sym_unknown (show (if (L.shape r).isSome = true then _ else none) = some w by rw [ite_eq_left hs]; exact hu)]
    · have hs : (L.shape r).isSome = false := by simpa using hs
      have lt := hr.resolve_left (by rw [hs]; exact nofun)
      obtain ⟨h₁, h₂⟩ := cells r lt hs
      have none_ : (G.comp T).unknown r = none := by
        simp only [Filling.comp, h₁]
        exact hG.known _ (Option.isNone_iff_eq_none.1 (by simpa using h₂))
      rw [(G.comp T).val_sym none_, (Again.filling L T G).val_sym (show (if (L.shape r).isSome = true then _ else none) = none by rw [hs]; rfl)]; rfl

/-! ## Where the cells are -/

/-- The cells of a round's beginning, `n` of them, are where they were, and all that come later are behind the `m` cells that there are at its end. -/
def Again.place (K : Knowledge sorts) (us : List (Nat × Shape)) (ys : List (Val sorts)) (n m : Nat) (h : n ≤ m) : Filling sorts where
  addr := laterAddr id n m
  addr_inj e := (laterAddr_inj (f := id) (s := fun _ => false) (fun _ _ => .inl) (fun _ hr => Nat.lt_of_lt_of_le hr h) e).imp id fun h => Bool.noConfusion h.1
  unknown := Again.unknown K us ys
  marks := Again.marks K us ys

theorem place_below {n m : Nat} {h : n ≤ m} {r : Nat} (hr : r < n) : (Again.place K us ys n m h).addr r = r := laterAddr_below id hr

theorem place_above {n m : Nat} {h : n ≤ m} (k : Nat) : (Again.place K us ys n m h).addr (n + k) = m + k := laterAddr_above id n m k

/-- All that was there before the loop is the same at the end of the round and at the next beginning. -/
theorem again_same {K' : Knowledge sorts} {n m : Nat} {h : n ≤ m} (hT : T = Again.place K us ys n m h) (L : Knowledge sorts) (more : ∀ r, (K.shape r).isSome = true → (L.shape r).isSome = true)
    (apart : ∀ r, (K.shape r).isSome = true ∨ r < n → Given.valueAt (S := sorts) false r us ys = none) (apartMarks : ∀ r, (K.marks r).isKnown = true ∨ r < n → Given.valueAt (S := sorts) true r us ys = none)
    (few : ∀ r : Nat, r < n → (K.shape r).isSome = false → (L.shape r).isSome = false ∧ (K'.shape r).isSome = false) (hG : Filling.Knows (M := withAnswers p answers) G K')
    (known : ∀ r, (K.shape r).isSome = true → G.unknown r ≠ none) (knownMarks : ∀ r, (K.marks r).isKnown = true → G.marks r ≠ none) (says : ∀ r : Nat, n ≤ r → ∀ s, G.unsaid r s = false)
    (tells : ∀ r, G.secret r = false) : Agree K n G (Again.filling L T G) := by
  subst hT
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r s hs => ?_, fun r hs => ?_⟩
  · show G.addr r = G.addr _
    rw [place_below hr]
  · by_cases hs : (K.shape r).isSome = true
    · have e : (Again.filling L (Again.place K us ys n m h) G).unknown r = G.unknown r := by
        show (if (L.shape r).isSome = true then _ else none) = _
        rw [ite_eq_left (more r hs)]
        exact again_old rfl (apart r (.inl hs)) hs (known r hs)
      cases hu : G.unknown r with
      | none => exact absurd hu (known r hs)
      | some w => rw [G.val_sym_unknown hu, Filling.val_sym_unknown _ (e.trans hu)]
    · have hr := hr.resolve_left hs
      obtain ⟨hl, hk⟩ := few r hr (by simpa using hs)
      rw [G.val_sym (hG.known r (Option.isNone_iff_eq_none.1 (by simpa using hk))), Filling.val_sym _ (show (if (L.shape r).isSome = true then _ else none) = none by rw [hl]; rfl)]
      show _ = Val.sym (G.addr _)
      rw [place_below hr]
  · show G.marks r = (G.comp _).marks r
    by_cases hk : (K.marks r).isKnown = true
    · exact (again_marks rfl (apartMarks r (.inl hk)) hk (knownMarks r hk)).symm
    · have lt : r < n := by
        cases hm : K.marks r with
        | unused => rw [hm] at hr; cases hr
        | anything => rw [hm] at hr; exact Nat.blt_eq.mp hr
        | integer a b => rw [hm] at hk; exact absurd rfl hk
      have e : (Again.place K us ys n m h).marks r = none := by
        show ((Given.valueAt true r us ys).bind thing?).or _ = _
        rw [apartMarks r (.inr lt), ite_eq_right hk]; rfl
      simp only [Filling.comp, e]
  · show (false || G.unsaid _ s) = true
    by_cases lt : (r : Nat) < n
    · rw [place_below lt]; exact hs
    · rw [says r (Nat.le_of_not_lt lt) s] at hs; cases hs
  · rw [tells r] at hs; cases hs

/-- spec 020 FR2, spec 028 DEC-5: the real store is the one of the next beginning with its unknowns filled in. `a` is the store of the run with unknowns before the loop, `s` that of a round's
beginning, and `w` the one at the end of the round. Only where `s` or `w` has another cell than `a` somebody has to look. -/
theorem again_filled {a s w τ : Store} {F₂ : Filling sorts} (hG : Filled G w τ) (size : s.size = a.size) {h : a.size ≤ w.size} (hT : T = Again.place K us ys a.size w.size h)
    (addr : F₂.addr = (G.comp T).addr) (free : ∀ r, F₂.fixed r = false) {here : Nat → Bool} (fits : ∀ r : Nat, r < a.size → here r = true → AtFilled T r (s.cell? r) (w.cell? r))
    (h₁ : changed a s here = true) (h₂ : changed a w here = true) (old : Agree K a.size G F₂) (new : Agree L a.size (G.comp T) F₂) (ha : withinStore K a.size a = true)
    (hs : withinStore L s.size s = true) : Filled F₂ s τ := by
  subst hT
  obtain ⟨-, c₁, -⟩ := changed_spec h₁
  obtain ⟨-, c₂, -⟩ := changed_spec h₂
  have keys {c : Cell} : ∀ p ∈ c.props.toList, F₂.sharesKey p.1 = false := fun p _ => by cases p.1 <;> first | rfl | exact F₂.shared_of_fixed (free _)
  refine ⟨fun k => ?_, fun k => free _, fun (r : Nat) => ?_⟩
  · rw [addr, size]
    show G.addr _ = _
    rw [place_above]; exact hG.next k
  · by_cases hr : r < a.size
    · have at_ : F₂.addr r = G.addr r := by rw [addr]; show G.addr _ = _; rw [place_below hr]
      have hc := hG.cells r
      rw [at_]
      -- where nobody has changed anything, it is the cell of before
      have same (e₁ : s.cell? r = a.cell? r) (e₂ : w.cell? r = a.cell? r) : AtFilled F₂ r (s.cell? r) (τ.cell? (G.addr r)) := by
        rw [e₂] at hc
        rw [e₁]
        revert hc
        cases hσ : a.cell? r with
        | none => intro hc; cases hd : τ.cell? (G.addr r) <;> rw [hd] at hc <;> cases hc; exact .none
        | some c =>
          intro hc
          cases hd : τ.cell? (G.addr r) <;> rw [hd] at hc <;> cases hc
          next hc => exact .some (hc.agree old keys (withinStore_spec ha hσ))
      have looked (hh : here r = true) : AtFilled F₂ r (s.cell? r) (τ.cell? (G.addr r)) := by
        have hf := fits r hr hh
        revert hf hc
        cases hσ : s.cell? r with
        | none => intro hc hf; cases hw : w.cell? r <;> rw [hw] at hf <;> cases hf; rw [hw] at hc; cases hd : τ.cell? (G.addr r) <;> rw [hd] at hc <;> cases hc; exact .none
        | some c =>
          intro hc hf
          cases hw : w.cell? r <;> rw [hw] at hf <;> cases hf
          next c' hf =>
          rw [hw] at hc
          cases hd : τ.cell? (G.addr r) <;> rw [hd] at hc <;> cases hc
          next d hc =>
          have hc' : CellFilled G ((Again.place K us ys a.size w.size h).addr r) c' d := by rw [place_below hr]; exact hc
          exact .some ((hf.comp hc').agree new keys (withinStore_spec (by rw [← size]; exact hs) hσ))
      rcases c₁ r hr with e₁ | e₁
      · rcases c₂ r hr with e₂ | e₂
        · exact same e₁ e₂
        · exact looked e₂
      · exact looked e₁
    · obtain ⟨k, rfl⟩ : ∃ k, r = a.size + k := ⟨r - a.size, by omega⟩
      rw [show s.cell? (a.size + k) = none from Memory.get?_none _ (by rw [← size]; exact Nat.le_add_right _ _)]
      have : F₂.addr (a.size + k) = τ.size + k := by rw [addr]; show G.addr _ = _; rw [place_above]; exact hG.next k
      rw [this, show τ.cell? (τ.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _)]
      exact .none

end Facts.Exact
