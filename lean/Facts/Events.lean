import Facts.Evaluate

/-!
# Memory events

What the events of an agent say of each other (§29), where the store has unknowns. The bytes that are written can come from outside, and they are only passed on. But where an event has its
place, and which bytes it touches, has to be known: a race depends on that (spec 020 FR8, spec 025 FR2).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## What an event says -/

theorem seenOf_eq (hF : F.Knows K) {v : Value M} (hv : K.clear v = true) : Memory.seenOf (F.val v) = Memory.seenOf v := by
  cases v with
  | rest vs => simp only [Filling.val, Memory.seenOf, F.vals_eq, natsOf_eq (hF.of_clears hv)]
  | sym r => rw [hF.sym (hF.clear_sym hv)]; rfl
  | real x => rw [hF.real (hF.clear_real hv)]
  | _ => rfl

theorem natOf_eq (hF : F.Knows K) {v : Value M} (hv : K.clear v = true) : Memory.natOf (F.val v) = Memory.natOf v := by
  cases v with
  | sym r => rw [hF.sym (hF.clear_sym hv)]; rfl
  | real x => rw [hF.real (hF.clear_real hv)]
  | _ => rfl

/-- Whether it is known where an event has its place, what its agent has seen, in which order it is, and which bytes it touches (`Memory.accessOf`). -/
def Knowledge.clearEvent (K : Knowledge M.toSorts) (σ : M.Store) (e : Ref) : Bool :=
  [n%"Index", n%"Position", n%"Seen", n%"ByteIndex", n%"ElementSize", n%"Order"].all fun f => K.clear (M.field σ e f)

theorem val_seenVal (ns : List Nat) : F.val (Memory.seenVal ns) = Memory.seenVal ns := by
  simp only [Memory.seenVal, Filling.val, F.vals_eq, List.map_map]
  rfl

theorem accessOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {e : Ref} (he : K.clearEvent σ e = true) : Memory.accessOf τ (F.addr e) = Memory.accessOf σ e := by
  simp only [Knowledge.clearEvent, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at he
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := he
  have order := F.hides_known (hF.isUnknown h₆)
  simp only [notSecret, Memory.accessOf, h.said e _ hR, natOf_eq hF h₁, natOf_eq hF h₂, seenOf_eq hF h₃, natOf_eq hF h₄, natOf_eq hF h₅]
  congr 1
  revert order
  generalize M.field σ e n%"Order" = v
  intro order
  by_kind v order

theorem kindOf_eq (h : Fills M F R) (hR : R σ τ) (e : Ref) : Memory.kindOf τ (F.addr e) = Memory.kindOf σ e := by
  unfold Memory.kindOf
  rw [h.kind e hR]

theorem clearEvent_nothing (σ : M.Store) (e : Ref) : (Knowledge.nothing : Knowledge M.toSorts).clearEvent σ e = true := List.all_eq_true.2 fun _ _ => clear_none _

/-! ## The writes of a byte -/

/-- Whether it is known that what is kept for a byte is a list of events, or something else. An unknown could be such a list. -/
def Knowledge.tellsWrites (K : Knowledge M.toSorts) (σ : M.Store) (writes : Ref) (i : Nat) : Bool :=
  match M.elem σ writes i with
  | some v => !K.isHidden v
  | none => true

theorem tellsWrites_nothing (σ : M.Store) (writes : Ref) (i : Nat) : (Knowledge.nothing : Knowledge M.toSorts).tellsWrites σ writes i = true := by
  unfold Knowledge.tellsWrites; split <;> first | (rw [isHidden_none]; rfl) | rfl

theorem writesOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (writes : Ref) (i : Nat) (hk : K.tellsWrites σ writes i = true) :
    Memory.writesOf τ (F.addr writes) i = (Memory.writesOf σ writes i).map F.val := by
  unfold Memory.writesOf
  rw [h.elem writes i hR]
  unfold Knowledge.tellsWrites at hk
  revert hk
  cases M.elem σ writes i with
  | none => exact fun _ => rfl
  | some v => cases v with
    | rest es => exact fun _ => F.vals_eq es
    | sym r => intro _; simp only [Option.map_some]; by_unknown
    | real x =>
      intro hk
      simp only [Option.map_some]
      rcases hF.real_cases (x := x) (Bool.not_eq_true' _ |>.mp hk) with e | ⟨_, e⟩ <;> rw [e] <;> rfl
    | _ => exact fun _ => rfl

/-- Whether each event among some values says what it is known for, and none is hidden. -/
def Knowledge.clearEvents (K : Knowledge M.toSorts) (σ : M.Store) (vs : List (Value M)) : Bool :=
  vs.all fun v => match v with
    | .record w => K.clearEvent σ w
    | v => !K.isHidden v

/-- The same of the events that an agent finds when it reads `n` bytes from index `i` on. -/
def Knowledge.clearReads (K : Knowledge M.toSorts) (σ : M.Store) (writes : Ref) : (n i : Nat) → Bool
  | 0, _ => true
  | n + 1, i => K.tellsWrites σ writes i && K.clearEvents σ (Memory.writesOf σ writes i) && K.clearReads σ writes n (i + 1)

theorem clearEvents_nothing (σ : M.Store) (vs : List (Value M)) : (Knowledge.nothing : Knowledge M.toSorts).clearEvents σ vs = true :=
  List.all_eq_true.2 fun _ _ => by split <;> first | exact clearEvent_nothing _ _ | (rw [isHidden_none]; rfl)

theorem clearReads_nothing (σ : M.Store) (writes : Ref) : ∀ n i : Nat, (Knowledge.nothing : Knowledge M.toSorts).clearReads σ writes n i = true
  | 0, _ => rfl
  | n + 1, i => by rw [Knowledge.clearReads, tellsWrites_nothing, clearEvents_nothing, clearReads_nothing σ writes n (i + 1)]; rfl

theorem readBytes_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (writes : Ref) (e : Memory.Access) : ∀ {n i : Nat} (seen : List Nat), K.clearReads σ writes n i = true →
    Memory.readBytes τ (F.addr writes) e n i seen = Memory.readBytes σ writes e n i seen
  | 0, _, _, _ => rfl
  | n + 1, i, seen, hc => by
    simp only [Knowledge.clearReads, Bool.and_eq_true] at hc
    obtain ⟨⟨hk, hv⟩, hc⟩ := hc
    have ih (seen : List Nat) := readBytes_eq h hF hR writes e seen hc
    simp only [Memory.readBytes, writesOf_eq h hF hR _ _ hk, ih]
    revert hv
    cases Memory.writesOf σ writes i with
    | nil => exact fun _ => rfl
    | cons v vs =>
      intro hv
      cases v with
      | record w =>
        simp only [Knowledge.clearEvents, List.all_cons, Bool.and_eq_true] at hv
        simp only [List.map_cons, Filling.val, accessOf_eq h hF hR hv.1]
      | sym r => simp only [List.map_cons]; by_unknown
      | real x =>
        simp only [List.map_cons]
        rcases hF.real_cases (x := x) (Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.1 hv).1) with e | ⟨_, e⟩ <;> rw [e]
      | _ => rfl

theorem stillLast_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (e : Memory.Access) (seen : List Nat) : ∀ {vs : List (Value M)}, K.clearEvents σ vs = true →
    Memory.stillLast τ e seen (vs.map F.val) = (Memory.stillLast σ e seen vs).map (List.map F.val)
  | [], _ => rfl
  | v :: vs, hc => by
    have rest : K.clearEvents σ vs = true := (Bool.and_eq_true_iff.1 hc).2
    cases v with
    | record w =>
      simp only [List.map_cons, Filling.val, Memory.stillLast, accessOf_eq h hF hR (Bool.and_eq_true_iff.1 hc).1, stillLast_eq h hF hR e seen rest]
      cases (Memory.accessOf σ w).isBefore e.agent seen <;> cases e.races (Memory.accessOf σ w) <;> cases e.standsFor (Memory.accessOf σ w) <;>
        cases Memory.stillLast σ e seen vs <;> rfl
    | sym r => rw [List.map_cons]; by_unknown
    | real x => rw [List.map_cons]; by_real (hF.hides (Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.1 hc).1))
    | _ => rfl

/-! ## What an event leaves in the store -/

theorem storeElems_keeps (h : Fills M F R) (r : Ref) (alone : F.fixed r = false) : ∀ (i : Nat) (vs : List (Value M)) {σ τ : M.Store}, R σ τ →
    R (Memory.storeElems r i vs σ) (Memory.storeElems (F.addr r) i (vs.map F.val) τ)
  | _, [], _, _, hR => hR
  | i, v :: vs, _, _, hR => storeElems_keeps h r alone (i + 1) vs (h.setElem r i v hR alone)

theorem follow_keeps (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {record : Ref} (alone : F.fixed record = false) (hs : K.clear (M.field σ record n%"Seen") = true) (before : List Nat) :
    R (Memory.follow record before σ) (Memory.follow (F.addr record) before τ) := by
  have := h.setField record n%"Seen" (Memory.seenVal (Memory.join (Memory.seenOf (M.field σ record n%"Seen")) before)) hR alone
  rw [val_seenVal] at this
  unfold Memory.follow
  rw [h.plain record _ hR, seenOf_eq hF hs]
  exact this

/-- When the first operation gives a store, the second gives that store with its unknowns filled in. Where both runs have to fail alike, the second gives none when the first gives none. -/
inductive StoresAlike (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) : Except Fault M.Store → Except Fault M.Store → Prop
  | ok {σ τ : M.Store} (h : R σ τ) : StoresAlike F R (.ok σ) (.ok τ)
  | error {why : Fault} {y : Except Fault M.Store} (h : F.fails why = true → y.FailsWith why := by fails) : StoresAlike F R (.error why) y

/-- Whether each event that one meets when it writes says what it is known for (`Memory.writeBytes`). -/
def Knowledge.clearWrites (K : Knowledge M.toSorts) (r writes : Ref) (e : Memory.Access) (seen : List Nat) : (n i : Nat) → M.Store → Bool
  | 0, _, _ => true
  | n + 1, i, σ => K.tellsWrites σ writes i && K.clearEvents σ (Memory.writesOf σ writes i) && match Memory.stillLast σ e seen (Memory.writesOf σ writes i) with
    | some ws => K.clearWrites r writes e seen n (i + 1) (M.setElem σ writes i (.rest (.record r :: ws)))
    | none => true

theorem clearWrites_nothing (r writes : Ref) (e : Memory.Access) (seen : List Nat) : ∀ (n i : Nat) (σ : M.Store),
    (Knowledge.nothing : Knowledge M.toSorts).clearWrites r writes e seen n i σ = true
  | 0, _, _ => rfl
  | n + 1, i, σ => by
    unfold Knowledge.clearWrites
    rw [tellsWrites_nothing, clearEvents_nothing, Bool.and_self, Bool.true_and]
    split <;> first | exact clearWrites_nothing r writes e seen n (i + 1) _ | rfl

theorem writeBytes_keeps (h : Fills M F R) (hF : F.Knows K) {writes : Ref} (alone : F.fixed writes = false) (r : Ref) (e : Memory.Access) (seen : List Nat) : ∀ {n i : Nat} {σ τ σ' : M.Store}, R σ τ →
    K.clearWrites r writes e seen n i σ = true → Memory.writeBytes r writes e seen n i σ = some σ' →
      ∃ τ', Memory.writeBytes (F.addr r) (F.addr writes) e seen n i τ = some τ' ∧ R σ' τ'
  | 0, _, _, τ, _, hR, _, hw => by cases hw; exact ⟨τ, rfl, hR⟩
  | n + 1, i, σ, τ, σ', hR, hc, hw => by
    unfold Knowledge.clearWrites at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨hk, hv⟩, hc⟩ := hc
    unfold Memory.writeBytes at hw ⊢
    rw [writesOf_eq h hF hR _ _ hk, stillLast_eq h hF hR e seen hv]
    revert hw hc
    cases Memory.stillLast σ e seen (Memory.writesOf σ writes i) with
    | none => intro _ hw; cases hw
    | some vs =>
      intro hc hw
      have := h.setElem writes i (.rest (.record r :: vs)) hR alone
      simp only [Filling.val, Filling.vals, F.vals_eq] at this
      exact writeBytes_keeps h hF alone r e seen this hc hw

/-- Where the writes of an event race with others in one store, they do in the other. -/
theorem writeBytes_none (h : Fills M F R) (hF : F.Knows K) {writes : Ref} (alone : F.fixed writes = false) (r : Ref) (e : Memory.Access) (seen : List Nat) : ∀ {n i : Nat} {σ τ : M.Store}, R σ τ →
    K.clearWrites r writes e seen n i σ = true → Memory.writeBytes r writes e seen n i σ = none → Memory.writeBytes (F.addr r) (F.addr writes) e seen n i τ = none
  | 0, _, _, _, _, _, hw => by cases hw
  | n + 1, i, σ, τ, hR, hc, hw => by
    unfold Knowledge.clearWrites at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨hk, hv⟩, hc⟩ := hc
    unfold Memory.writeBytes at hw ⊢
    rw [writesOf_eq h hF hR _ _ hk, stillLast_eq h hF hR e seen hv]
    revert hw hc
    cases Memory.stillLast σ e seen (Memory.writesOf σ writes i) with
    | none => exact fun _ _ => rfl
    | some vs =>
      intro hc hw
      have := h.setElem writes i (.rest (.record r :: vs)) hR alone
      simp only [Filling.val, Filling.vals, F.vals_eq] at this
      exact writeBytes_none h hF alone r e seen this hc hw

/-- The store when an event has its place among those of its agent, before it takes effect. -/
def placed (record events e : Ref) (σ : M.Store) : M.Store :=
  let σ := M.setField σ e n%"Index" (M.field σ record n%"Index")
  let σ := M.setField σ e n%"Position" (Prim.nat (M.length σ events))
  M.push σ events (.record e)

theorem placed_keeps (h : Fills M F R) (alone : ∀ r, F.fixed r = false) (hR : R σ τ) (record events e : Ref) :
    R (placed record events e σ) (placed (F.addr record) (F.addr events) (F.addr e) τ) := by
  have h₁ := h.setField e n%"Index" (M.field σ record n%"Index") hR (alone e)
  simp only [notSecret, placed, h.said record _ hR, h.length events h₁]
  exact h.push events (.record e) (h.setField e n%"Position" (Prim.nat _) h₁ (alone e)) (alone events)

/-- The store when an event and its agent have what the agent has seen. -/
def informed (record e : Ref) (seen : List Nat) (σ : M.Store) : M.Store :=
  M.setField (M.setField σ e n%"Seen" (Memory.seenVal seen)) record n%"Seen" (Memory.seenVal seen)

theorem informed_keeps (h : Fills M F R) (alone : ∀ r, F.fixed r = false) (hR : R σ τ) (record e : Ref) (seen : List Nat) :
    R (informed record e seen σ) (informed (F.addr record) (F.addr e) seen τ) := by
  have := h.setField record n%"Seen" (Memory.seenVal seen) (h.setField e n%"Seen" (Memory.seenVal seen) hR (alone e)) (alone record)
  rwa [val_seenVal] at this

/-- What an event does that has its place, when its agent has seen so much before it (`Memory.add`). -/
def effect (record e : Ref) (seen : List Nat) (σ : M.Store) : Except Fault M.Store :=
  match Memory.kindOf σ e, M.field σ e n%"Block" with
  | (reads, writes), .record block => match M.field σ block n%"Writes" with
    | .list ws =>
      match Nat.ble ((Memory.accessOf σ e).start + (Memory.accessOf σ e).size) (M.length σ block), (match reads with
        | true => Memory.readBytes σ ws (Memory.accessOf σ e) (Memory.accessOf σ e).size (Memory.accessOf σ e).start seen
        | false => some seen) with
      | false, _ => .error (.stuck n%"block index")
      | _, none => .error (.unsupported n%"data race")
      | true, some seen => match writes with
        | false => .ok (informed record e seen σ)
        | true => match Memory.writeBytes e ws (Memory.accessOf σ e) seen (Memory.accessOf σ e).size (Memory.accessOf σ e).start σ, M.field σ e n%"Payload", reads with
          | some σ', .list payload, false => .ok (informed record e seen (Memory.storeElems block (Memory.accessOf σ e).start (M.elems σ' payload) σ'))
          | some σ', _, true => .ok (informed record e seen σ')
          | none, _, _ => .error (.unsupported n%"data race")
          | _, _, _ => .error (.stuck n%"Payload")
    | _ => .error (.stuck n%"Writes")
  | _, _ => .ok (informed record e seen σ)

theorem add_eq (record events e : Ref) (σ : M.Store) :
    Memory.add record events e σ = effect record e (Memory.seenOf (M.field σ record n%"Seen")) (placed record events e σ) := rfl

/-- What the agent has seen after the event, if it reads. -/
def heardBy (σ : M.Store) (e ws : Ref) (seen : List Nat) : Option (List Nat) :=
  match (Memory.kindOf σ e).1 with
  | true => Memory.readBytes σ ws (Memory.accessOf σ e) (Memory.accessOf σ e).size (Memory.accessOf σ e).start seen
  | false => some seen

/-- Whether each event that one meets when it takes effect says what it is known for, and the event itself does. -/
def Knowledge.clearEffect (K : Knowledge M.toSorts) (e : Ref) (seen : List Nat) (σ : M.Store) : Bool :=
  K.clearEvent σ e && match M.field σ e n%"Block" with
    | .record block => match M.field σ block n%"Writes" with
      | .list ws => K.clearReads σ ws (Memory.accessOf σ e).size (Memory.accessOf σ e).start && match heardBy σ e ws seen with
        | some seen => K.clearWrites e ws (Memory.accessOf σ e) seen (Memory.accessOf σ e).size (Memory.accessOf σ e).start σ
        | none => true
      | _ => true
    | v => !K.isHidden v

theorem effect_alike (h : Fills M F R) (hF : F.Knows K) (alone : ∀ r, F.fixed r = false) (hR : R σ τ) (record e : Ref) (seen : List Nat) (hc : K.clearEffect e seen σ = true) :
    StoresAlike F R (effect record e seen σ) (effect (F.addr record) (F.addr e) seen τ) := by
  unfold Knowledge.clearEffect heardBy at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨he, hc⟩ := hc
  unfold effect
  rw [kindOf_eq h hR, accessOf_eq h hF hR he, h.plain e _ hR, h.plain e _ hR]
  have done : StoresAlike F R (.ok (informed record e seen σ)) (.ok (informed (F.addr record) (F.addr e) seen τ)) := .ok (informed_keeps h alone hR record e seen)
  revert hc
  generalize Memory.accessOf σ e = a, M.field σ e n%"Payload" = p
  obtain ⟨reads, writes⟩ := Memory.kindOf σ e
  cases M.field σ e n%"Block" with
  | record block =>
    simp only [notSecret, Filling.val, h.said block _ hR]
    cases M.field σ block n%"Writes" with
    | list ws =>
      intro hc
      obtain ⟨hr, hc⟩ := Bool.and_eq_true_iff.1 hc
      simp only [Filling.val, h.length block hR, readBytes_eq h hF hR ws a seen hr]
      revert hc
      cases Nat.ble (a.start + a.size) (M.length σ block) with
      | false => exact fun _ => .error
      | true =>
        generalize (match reads with | true => Memory.readBytes σ ws a a.size a.start seen | false => some seen) = heard
        cases heard with
        | none => exact fun _ => .error
        | some seen => cases writes with
          | false => exact fun _ => .ok (informed_keeps h alone hR record e seen)
          | true =>
            intro hc
            simp only at hc ⊢
            cases hb : Memory.writeBytes e ws a seen a.size a.start σ with
            | none => rw [writeBytes_none h hF (alone ws) e a seen hR hc hb]; exact .error
            | some σ₁ =>
              obtain ⟨τ₁, ht, hR₁⟩ := writeBytes_keeps h hF (alone ws) e a seen hR hc hb
              rw [ht]
              cases reads with
              | true =>
                have := StoresAlike.ok (F := F) (informed_keeps h alone hR₁ record e seen)
                generalize F.val p = q
                cases p <;> cases q <;> exact this
              | false => cases p with
                | list payload =>
                  simp only [Filling.val, h.elems payload hR₁]
                  exact .ok (informed_keeps h alone (storeElems_keeps h block (alone block) a.start _ hR₁) record e seen)
                | _ => exact .error
    | _ => exact fun _ => .error
  | sym r => intro _; obtain ⟨⟨w, hw⟩, e'⟩ := F.val_sym_lang r; rw [e']; cases w <;> first | (cases hw; done) | exact done
  | real x => intro hk; rcases hF.real_cases (x := x) (Bool.not_eq_true' _ |>.mp hk) with e' | ⟨_, e'⟩ <;> rw [e'] <;> exact done
  | _ => exact fun _ => done

/-- Whether it is known of an event, and of each one that it meets, where it has its place and which bytes it touches. It changes several cells, so each has to be alone at its address. -/
def Knowledge.clearAdd (K : Knowledge M.toSorts) (σ : M.Store) (record events e : Ref) : Bool :=
  K.fixesNone && K.clear (M.field σ record n%"Seen") && K.clearEffect e (Memory.seenOf (M.field σ record n%"Seen")) (placed record events e σ)

theorem clearAdd_nothing (σ : M.Store) (record events e : Ref) : (Knowledge.nothing : Knowledge M.toSorts).clearAdd σ record events e = true := by
  rw [Knowledge.clearAdd, clear_none, show (Knowledge.nothing : Knowledge M.toSorts).fixesNone = true from rfl, Bool.true_and, Bool.true_and]
  generalize Memory.seenOf (M.field σ record n%"Seen") = seen, placed record events e σ = σ
  unfold Knowledge.clearEffect
  rw [clearEvent_nothing, Bool.true_and]
  split
  · split
    · rw [clearReads_nothing, Bool.true_and]
      split <;> first | exact clearWrites_nothing _ _ _ _ _ _ _ | rfl
    · rfl
  · rw [isHidden_none]; rfl

/-- spec 020 FR8: an event takes effect with unknowns as it does with the values in their place. -/
theorem add_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {record events e : Ref} (hc : K.clearAdd σ record events e = true) :
    StoresAlike F R (Memory.add record events e σ) (Memory.add (F.addr record) (F.addr events) (F.addr e) τ) := by
  rw [Knowledge.clearAdd, Bool.and_eq_true, Bool.and_eq_true] at hc
  have alone := hF.mayAll hc.1.1
  rw [add_eq, add_eq, h.plain record _ hR, seenOf_eq hF hc.1.2]
  exact effect_alike h hF alone (placed_keeps h alone hR record events e) record e _ hc.2

end Facts
