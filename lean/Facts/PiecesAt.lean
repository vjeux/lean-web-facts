import Facts.Pieces

/-!
# Where a real run is

`At` says where a real run is, when the one with unknowns is at some place of a piece and the unknowns are these data (spec 031 DEC-4, DEC-5). Here is what follows for the values, and that it's still so
with a term for what an operation gives, and with the answer to a question.
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

/-- A term that comes after all cells and all other unknowns changes nothing of them. -/
theorem new_agree {M : Model} {K : Knowledge M.toSorts} {F : Filling M.toSorts} {t : Term M.toSorts} {n : Nat} (new : t.isNew K = true) (known : ∀ r : Nat, (K.shape r).isSome = true → r < t.ref)
    (size : n ≤ t.ref) : Agree K n F (F.also t) := by
  refine { addr := fun _ _ => rfl, sym := fun r hr => ?_, marks := fun r hr => ?_ }
  · have hu : (F.also t).unknown r = F.unknown r := ite_eq_right fun c => by
      have e : (r : Nat) = t.ref := c.1
      rcases hr with hr | hr
      · have := known r hr; omega
      · omega
    cases hv : F.unknown r with
    | some w => rw [F.val_sym_unknown hv, (F.also t).val_sym_unknown (hu.trans hv)]
    | none => rw [F.val_sym hv, (F.also t).val_sym (hu.trans hv)]; rfl
  · show F.marks r = if r = t.ref ∧ t.shape.isMarked = true then t.thing F else F.marks r
    rw [ite_eq_right]
    rintro ⟨rfl, hm⟩
    unfold Term.isNew at new
    cases hs : t.shape with
    | integer l m =>
      rw [hs] at new
      have new : (!(K.marks t.ref).isKnown) = true := new
      cases hk : K.marks t.ref with
      | unused => rw [hk] at hr; cases hr
      | anything => rw [hk] at hr; exact absurd (show t.ref < n from Nat.blt_eq.mp hr) (Nat.not_lt.2 size)
      | integer => rw [hk] at new; cases new
    | hidden => rw [hs] at new; cases new
    | number | whole | string | any => rw [hs] at hm; cases hm

section
variable {p : Profile} {answers : Answers}

theorem opaque_twice : opaqueFrom + opaqueFrom = unknownsFrom := rfl

theorem opaque_less : opaqueFrom ≤ unknownsFrom := by rw [← opaque_twice]; exact Nat.le_add_right _ _

/-- Where the things of a place are in a real store `τ`: thing `i` is made of the cells `A i`, and nobody else has one of these. -/
structure Placed (W : World p answers) (B F : Filling sorts) (Φ : Heap) (τ : Store) (env : List Data) (size : Nat) (things : List Thing) (A : Nat → List Nat) : Prop where
  holds : ∀ (i : Nat) (t : Thing), things[i]? = some t → ∃ (k : Kind) (ds : List Data), W.kinds[t.kind]? = some k ∧ (∃ m, t.content = .sym (unknownsFrom + m) ∧ env[m]? = some (.content ds)) ∧
    k.holds B W.protos Φ τ.cell? (F.val (.sym (opaqueFrom + t.value))) (A i) ds
  there : ∀ i : Nat, i < things.length → ∀ a ∈ A i, a < τ.size
  data : ∀ i : Nat, i < things.length → ∀ a ∈ A i, Φ a = none
  small : ∀ i : Nat, i < things.length → ∀ a ∈ A i, ∀ r : Nat, r < size → (F.addr r : Nat) ≠ a
  once : ∀ i j : Nat, i < things.length → j < things.length → i ≠ j → ∀ a ∈ A i, a ∉ A j

/-- A real run is at a place of the piece `q`. The cells of the loaded program are where `B` says, and the data are in `Φ`. When the piece began, the store was `first`, and the run with unknowns had `n`
cells. The things that the piece may change were made of cells of `Own` then. -/
structure At (W : World p answers) (B : Filling sorts) (q : Piece) (Own : Nat → Prop) (first : Store) (n : Nat) (Φ : Heap) (s : Sit) (env : List Data) (F : Filling sorts)
    (d : Config (withAnswers p answers) nobody) : Prop where
  knows : Filling.Knows (M := withAnswers p answers) F s.K
  closed : Knowledge.Closed (M := withAnswers p answers) s.K
  both : F.both = false
  unsaid : ∀ r t, F.unsaid r t = false
  secret : ∀ r, F.secret r = false
  under : Under (M := withAnswers p answers) F (Filled F) (fun _ _ _ _ => True) (s.conf W.agent) d
  /-- Every cell that was there at the beginning is as it was, but for those that the piece may change. -/
  bigger : first.size ≤ Store.size d.store
  rest : ∀ t : Nat, t < first.size → (∀ r ∈ q.mine, (F.addr r : Nat) ≠ t) → ¬ Own t → Store.cell? d.store t = first.cell? t
  within : ∀ r ∈ q.mine, r < n
  low : ∀ r : Nat, r < n → (F.addr r : Nat) < first.size
  stays : ∀ r : Nat, r < n → r ∉ q.mine → F.fixed r = true
  /-- A cell that came later and can change is one that the piece has made, and each other one is one of the data. -/
  high : ∀ r : Nat, n ≤ r → F.fixed r = false → first.size ≤ (F.addr r : Nat)
  owned : ∀ r : Nat, n ≤ r → F.fixed r = true → (Φ (F.addr r)).isSome = true
  size : n ≤ s.store.size
  above : W.ground.store.size ≤ n
  ground : Agree (Knowledge.nothing (S := sorts)) W.ground.store.size B F
  stands : ∀ (i : Nat) (e : Data), env[i]? = some e → ((s.K.shape (unknownsFrom + i)).isSome = true → Stands B W.protos Φ (F.val (.sym (unknownsFrom + i))) e) ∧
    ((s.K.marks (unknownsFrom + i)).isKnown = true → Stands B W.protos Φ (F.val (mark (unknownsFrom + i))) e)
  next : s.next = unknownsFrom + env.length
  known : ∀ r : Nat, (s.K.shape r).isSome = true → (unknownsFrom ≤ r ∧ r < s.next) ∨ (opaqueFrom ≤ r ∧ r < opaqueFrom + s.passes)
  marks : ∀ r : Nat, (s.K.marks r).isKnown = true → unknownsFrom ≤ r ∧ r < s.next
  /-- The cells of the loaded program are alone, and no cell that is alone is one of the data. -/
  solid : ∀ r : Nat, r < W.ground.store.size → F.shared r = false
  heap : ∀ (t : Nat) (c : Cell), Φ t = some c → Store.cell? d.store t = some c
  apart : ∀ r : Nat, F.shared r = false → Φ (F.addr r) = none
  bare : ∀ r : Nat, B.unknown r = none ∧ B.marks r = none
  /-- The values that are only passed on are those of the beginning, and then those that the piece has got. -/
  passes : q.passes ≤ s.passes
  most : s.passes ≤ opaqueFrom
  count : q.things.length ≤ s.things.length
  values : ∀ r : Nat, opaqueFrom ≤ r → r < opaqueFrom + s.passes → (s.K.shape r).isSome = true
  known_thing : ∀ {i : Nat} {t : Thing}, s.things[i]? = some t → t.value < s.passes
  /-- A thing that the piece may change is made of cells that it had at the beginning, or of new ones. -/
  things : ∃ A : Nat → List Nat, Placed W B F Φ d.store env s.store.size s.things A ∧ ∀ i : Nat, i < s.things.length → q.mayChange i = true → ∀ a ∈ A i, Own a ∨ first.size ≤ a

/-- What is as it was where a piece began: where its first `m` cells are, what these hide, and the first `o` of the values that it only passes on. There can be more data, and these are new. -/
structure Since (first : Store) (m o : Nat) (F₀ F : Filling sorts) (Φ₀ Φ : Heap) : Prop where
  addr : ∀ r : Nat, r < m → F.addr r = F₀.addr r
  marks : ∀ r : Nat, r < m → F.marks r = F₀.marks r
  passes : ∀ r : Nat, r < opaqueFrom + o → F.unknown r = F₀.unknown r
  shared : ∀ r : Nat, r < m → F₀.shared r = true → F.shared r = true
  more : ∀ t c, Φ₀ t = some c → Φ t = some c
  new : ∀ t c, Φ t = some c → Φ₀ t = some c ∨ first.size ≤ t

theorem Since.refl {first : Store} {m o : Nat} {F : Filling sorts} {Φ : Heap} : Since first m o F F Φ Φ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => .inl h⟩

theorem Since.trans {first : Store} {m m' o o' : Nat} {F₀ F G : Filling sorts} {Φ₀ Φ Φ' : Heap} (h : Since first m o F₀ F Φ₀ Φ) (h' : Since first m' o' F G Φ Φ') (le : m ≤ m') (le' : o ≤ o') :
    Since first m o F₀ G Φ₀ Φ' where
  addr r hr := (h'.addr r (Nat.lt_of_lt_of_le hr le)).trans (h.addr r hr)
  marks r hr := (h'.marks r (Nat.lt_of_lt_of_le hr le)).trans (h.marks r hr)
  passes r hr := (h'.passes r (Nat.lt_of_lt_of_le hr (Nat.add_le_add_left le' _))).trans (h.passes r hr)
  shared r hr hs := h'.shared r (Nat.lt_of_lt_of_le hr le) (h.shared r hr hs)
  more t c ht := h'.more t c (h.more t c ht)
  new t c ht := (h'.new t c ht).elim (h.new t c) .inr

theorem Since.also {first : Store} {m o : Nat} {F : Filling sorts} {Φ : Heap} {t : Term sorts} (le : m ≤ t.ref) (le' : opaqueFrom + o ≤ t.ref) :
    Since first m o F (Filling.also (M := withAnswers p answers) F t) Φ Φ where
  addr _ _ := rfl
  marks r hr := by
    show (if (r : Nat) = t.ref ∧ t.shape.isMarked = true then t.thing (M := withAnswers p answers) F else F.marks r) = F.marks r
    exact ite_eq_right fun h => by have := h.1; omega
  passes r hr := ite_eq_right fun h => absurd h.1 (Nat.ne_of_lt (Nat.lt_of_lt_of_le hr le'))
  shared _ _ h := h
  more _ _ h := h
  new _ _ h := .inl h

/-- The same where only addresses of cells that were made later are others. -/
theorem Since.moved {first : Store} {m o : Nat} {F G : Filling sorts} {Φ : Heap} (h : F.Moved G) (same : ∀ r : Nat, r < m → G.addr r = F.addr r) : Since first m o F G Φ Φ :=
  ⟨same, fun r _ => by rw [h.marks], fun r _ => by rw [h.unknown], fun r _ hs => by rw [h.shared]; exact hs, fun _ _ h => h, fun _ _ h => .inl h⟩

/-- No address leads out of a place. -/
structure Whole (agent : Ref) (s : Sit) : Prop where
  store : withinStore s.K s.store.size s.store = true
  frames : s.frames.all (s.K.withinFrame s.store.size) = true
  context : s.context.all (fun r => Nat.blt r s.store.size) = true
  agent : agent < s.store.size
  size : s.store.size ≤ opaqueFrom
  passes : s.passes ≤ opaqueFrom

theorem whole_spec {agent : Ref} {s : Sit} {K : Knowledge sorts} {seen : Store} (hs : withinStore K seen.size seen = true) (hK : K.Less s.K) (h : s.whole agent seen = true) :
    Whole agent s ∧ seen.size ≤ s.store.size := by
  simp only [Sit.whole, Bool.and_eq_true] at h
  exact ⟨⟨withinSince_sound hs hK h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, Nat.blt_eq.mp h.1.1.2, Nat.ble_eq.mp h.1.2, Nat.ble_eq.mp h.2⟩, withinSince_size h.1.1.1.1.1⟩

theorem free_val (B : Filling sorts) {v : Val sorts} (h : isFree v = true) : B.val v = v := by cases v <;> first | rfl | cases h

variable {W : World p answers} {B : Filling sorts} {q : Piece} {Own : Nat → Prop} {Φ : Heap} {first : Store} {n : Nat} {s : Sit} {env : List Data} {F : Filling sorts} {d : Config (withAnswers p answers) nobody}

/-- The numbers of the unknowns, and of the values that are only passed on, come behind those of all cells. -/
theorem At.unknown_less (h : At W B q Own first n Φ s env F d) {r : Nat} (hr : r < opaqueFrom) : F.unknown r = none := h.knows.known r (by
  cases hs : s.K.shape r with
  | none => rfl
  | some =>
    rcases h.known r (by rw [hs]; rfl) with ⟨le, _⟩ | ⟨le, _⟩
    · exact absurd (Nat.lt_of_lt_of_le hr opaque_less) (Nat.not_lt.2 le)
    · exact absurd hr (Nat.not_lt.2 le))

theorem At.next_le (h : At W B q Own first n Φ s env F d) : opaqueFrom + s.passes ≤ s.next := by
  rw [h.next, ← opaque_twice]; exact Nat.le_trans (Nat.add_le_add_left h.most _) (Nat.le_add_right _ _)

theorem At.known_less (h : At W B q Own first n Φ s env F d) {r : Nat} (hk : (s.K.shape r).isSome = true) : r < s.next :=
  (h.known r hk).elim (·.2) fun h' => Nat.lt_of_lt_of_le h'.2 h.next_le

theorem dataOf_unknown (env : List Data) (m : Nat) : dataOf env (.sym (unknownsFrom + m)) = env[m]? := by
  show (if unknownsFrom ≤ unknownsFrom + m then env[unknownsFrom + m - unknownsFrom]? else _) = _
  rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem dataOf_more {env ds : List Data} {v : Val sorts} {e : Data} (h : dataOf env v = some e) : dataOf (env ++ ds) v = some e := by
  unfold dataOf at h ⊢
  split at h
  · split at h
    · next le => rw [ite_eq_left le]; exact getElem?_left h
    · next le => rw [ite_eq_right le]; exact h
  · split at h
    · split at h
      · next le => rw [ite_eq_left le]; exact getElem?_left h
      · cases h
    · cases h
  · exact h

/-- The value of a thing is known. -/
theorem At.passed (h : At W B q Own first n Φ s env F d) {i : Nat} {t : Thing} (ht : s.things[i]? = some t) : ∃ w, F.unknown (opaqueFrom + t.value) = some w :=
  Option.ne_none_iff_exists'.1 (h.knows.unknown_ne _ (h.values _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (h.known_thing ht) _)))

/-- What a value stands for, of which the check knows that it stands for something. -/
theorem At.data (h : At W B q Own first n Φ s env F d) {v : Val sorts} {e : Data} (hv : says s.K W.ground.store.size v = true) (hd : dataOf env v = some e) : Stands B W.protos Φ (F.val v) e := by
  have ground {v : Val sorts} (hv : (Knowledge.nothing (S := sorts)).within W.ground.store.size v = true) : Stands B W.protos Φ (F.val v) (.val v) := by
    rw [← h.ground.val hv]; exact .val v
  cases v with
  | sym r =>
    simp only [says, dataOf] at hv hd
    split at hd
    · next le =>
      rw [ite_eq_left le] at hv
      have := (h.stands (r - unknownsFrom) e hd).1
      rw [show unknownsFrom + (r - unknownsFrom) = r from Nat.add_sub_cancel' le] at this
      exact this hv
    · next nl =>
      rw [ite_eq_right nl] at hv
      cases hd
      exact ground (by show ((none : Option Shape).isSome || _) = true; rw [hv, Bool.or_true])
  | real x =>
    simp only [says, dataOf] at hv hd
    cases hm : marked x with
    | none => rw [hm] at hv; cases hv
    | some r =>
      simp only [hm, Bool.and_eq_true, Nat.ble_eq] at hv hd
      rw [ite_eq_left hv.1] at hd
      have := (h.stands (r - unknownsFrom) e hd).2
      rw [show unknownsFrom + (r - unknownsFrom) = r from Nat.add_sub_cancel' hv.1] at this
      rw [marked_some hm]
      exact this hv.2
  | _ => cases hd; exact ground hv

theorem At.allData (h : At W B q Own first n Φ s env F d) : ∀ {vs : List (Val sorts)} {es : List Data}, vs.all (says s.K W.ground.store.size) = true → allData env vs = some es →
    es.length = vs.length ∧ ∀ (i : Nat) (v : Val sorts) (e : Data), vs[i]? = some v → es[i]? = some e → Stands B W.protos Φ (F.val v) e
  | [], es, _, hd => by cases hd; exact ⟨rfl, fun _ _ _ hv => by cases hv⟩
  | v :: vs, es, hs, hd => by
    obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.1 hs
    unfold Pieces.allData at hd
    split at hd
    case h_2 => cases hd
    next e es' he hes =>
    cases hd
    obtain ⟨size, each⟩ := h.allData hs hes
    refine ⟨congrArg Nat.succ size, fun i w e' hw he' => ?_⟩
    cases i with
    | zero => cases hw; cases he'; exact h.data hv he
    | succ i => exact each i w e' hw he'

/-- Of values without an address the data are the values themselves. -/
theorem free_args : ∀ {vs us : List (Val sorts)} {es : List Data}, es.length = vs.length → (∀ (i : Nat) (v : Val sorts) (e : Data), vs[i]? = some v → es[i]? = some e → Stands B W.protos Φ (F.val v) e) →
    asFree es = some us → vs.map F.val = us
  | [], us, es, size, _, hu => by
    cases es with
    | nil => cases hu; rfl
    | cons => cases size
  | v :: vs, us, es, size, each, hu => by
    cases es with
    | nil => cases size
    | cons e es => cases e with
      | object | list | content => cases hu
      | val w =>
        unfold asFree at hu
        split at hu
        case h_2 => cases hu
        next us' hw hus =>
        cases hu
        rw [List.map_cons, free_args (Nat.succ.inj size) (fun i v e hv he => each (i + 1) v e hv he) hus, (each 0 v _ rfl rfl).val_eq, free_val B hw]

/-- What an operation gives in the small program, it gives in the real run, too. -/
theorem At.value (h : At W B q Own first n Φ s env F d) {op : Op} {args : List (Val sorts)} {w : Val sorts} (hs : args.all (says s.K W.ground.store.size) = true)
    (hv : valueOf p answers env op args = some w) : op.value (M := withAnswers p answers) (args.map F.val) = some w ∧ isFree w = true := by
  unfold valueOf at hv
  split at hv
  case h_2 => cases hv
  next es hes =>
  split at hv
  case h_2 => cases hv
  next us hus =>
  split at hv
  case h_2 => cases hv
  next u hu =>
  split at hv
  case isFalse => cases hv
  next free =>
  cases hv
  obtain ⟨size, each⟩ := h.allData hs hes
  exact ⟨(congrArg (fun vs => op.value (M := withAnswers p answers) vs) (free_args size each hus)).trans hu, free⟩

/-- What stands for data and has no address in it is the data. -/
theorem stands_free {O : Protos} {u : Val sorts} {e : Data} (bare : ∀ r : Nat, B.unknown r = none ∧ B.marks r = none) (h : Stands B O Φ u e) (free : isFree u = true) : e = .val u := by
  cases h with
  | object | list => cases free
  | content _ _ no => rw [no] at free; cases free
  | val v =>
    cases v with
    | sym r => rw [B.val_sym (bare r).1] at free; cases free
    | real x =>
      have none_ : B.behind x = none := by
        unfold Filling.behind
        cases marked x with
        | none => rfl
        | some r => exact (bare r).2
      rw [Filling.val, none_] at free; cases free
    | _ => first | rfl | cases free

theorem get_from {env : List Data} {r k : Nat} (le : k ≤ r) (lt : r < k + env.length) : ∃ e, env[r - k]? = some e := ⟨env[r - k]'(by omega), List.getElem?_eq_getElem _⟩

theorem valueOf_of {op : Op} {args us : List (Val sorts)} {es : List Data} {w : Val sorts} (he : Pieces.allData env args = some es) (hu : asFree es = some us)
    (hw : op.value (M := withAnswers p answers) us = some w) (free : isFree w = true) : valueOf p answers env op args = some w := by
  unfold valueOf
  rw [he]
  dsimp only
  rw [hu]
  dsimp only
  rw [hw]
  exact ite_eq_left free

/-- So is the value of an unknown, when it has no address in it. -/
theorem At.free_data (h : At W B q Own first n Φ s env F d) {v : Val sorts} (hv : says s.K W.ground.store.size v = true) (free : isFree (F.val v) = true) : dataOf env v = some (.val (F.val v)) := by
  cases v with
  | sym r =>
    simp only [says, dataOf] at hv ⊢
    split at hv
    · next le =>
      rw [ite_eq_left le]
      have lt := h.known_less hv
      rw [h.next] at lt
      obtain ⟨e, hi⟩ := get_from le lt
      have := (h.stands (r - unknownsFrom) _ hi).1
      rw [show unknownsFrom + (r - unknownsFrom) = r from Nat.add_sub_cancel' le] at this
      rw [hi, stands_free h.bare (this hv) free]
    · have same : F.val (.sym r) = B.val (.sym r) := (h.ground.sym r (.inr (Nat.blt_eq.mp hv))).symm
      rw [same, B.val_sym (h.bare r).1] at free; cases free
  | real x =>
    simp only [says, dataOf] at hv ⊢
    cases hm : marked x with
    | none => rw [hm] at hv; cases hv
    | some r =>
      simp only [hm, Bool.and_eq_true, Nat.ble_eq] at hv ⊢
      rw [ite_eq_left hv.1]
      have lt := (h.marks r hv.2).2
      rw [h.next] at lt
      obtain ⟨e, hi⟩ := get_from hv.1 lt
      have := (h.stands (r - unknownsFrom) _ hi).2
      rw [show unknownsFrom + (r - unknownsFrom) = r from Nat.add_sub_cancel' hv.1] at this
      rw [marked_some hm] at free ⊢
      rw [hi, stands_free h.bare (this hv.2) free]; rfl
  | _ => first | rfl | cases free

theorem At.free_all (h : At W B q Own first n Φ s env F d) : ∀ {vs : List (Val sorts)}, vs.all (says s.K W.ground.store.size) = true → (vs.map F.val).all isFree = true →
    ∃ es, Pieces.allData env vs = some es ∧ asFree es = some (vs.map F.val)
  | [], _, _ => ⟨[], rfl, rfl⟩
  | v :: vs, hs, hf => by
    obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.1 hs
    obtain ⟨f, fs⟩ := Bool.and_eq_true_iff.1 hf
    obtain ⟨es, he, hes⟩ := h.free_all hs fs
    refine ⟨.val (F.val v) :: es, by simp only [Pieces.allData, h.free_data hv f, he], ?_⟩
    simp only [asFree, f, hes]; rfl

/-! ## Terms and questions -/

/-- Whether an operation computes something of values without an address. Whether two values are the same can be asked of all. -/
def computes : Op → Bool
  | .same _ | .rounds .. => false
  | _ => true

theorem strings_free {M : Model} {f : Value M → Bool} (hf : ∀ s, f (.str s) = true) : ∀ {vs : List (Value M)} {ss : List M.Str}, strings vs = some ss → vs.all f = true
  | [], _, _ => rfl
  | v :: vs, ss, h => by
    cases v with
    | str s =>
      simp only [strings, Option.map_eq_some_iff] at h
      obtain ⟨ts, hts, -⟩ := h
      exact Bool.and_eq_true_iff.2 ⟨hf s, strings_free hf hts⟩
    | _ => cases h

/-- Such an operation is one of values without an address, and gives one. -/
theorem value_free {M : Model} {op : Op} {vs : List (Value M)} {w : Value M} (h : op.value vs = some w) (hc : computes op = true) : vs.all isFree = true ∧ isFree w = true := by
  rw [Op.value.eq_def] at h
  split at h <;> first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl⟩)
    | (cases hc; done)
    | (obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨ss, hs, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨strings_free (fun _ => rfl) hs, rfl⟩)

theorem also_less (K : Knowledge sorts) (t : Term sorts) : K.Less (Knowledge.also (M := withAnswers p answers) K t) := by
  refine ⟨fun r h => ?_, fun n r h => ?_⟩
  · show (if (r : Nat) = t.ref ∧ t.shape.isMarked = false then some t.shape else K.shape r).isSome = true
    split
    · rfl
    · exact h
  · show (if (r : Nat) = t.ref then t.shape.ofMark (K.marks r) else K.marks r).isIn n r = true
    split
    · cases t.shape <;> first | exact h | rfl
    · exact h

theorem assume_less (K : Knowledge sorts) (op : Op) (args : List (Val sorts)) (b : Bool) : K.Less (Knowledge.assume (M := withAnswers p answers) K op args b) := ⟨fun _ h => h, fun _ _ h => h⟩

theorem withinStore_less {K K' : Knowledge sorts} {σ : Store} (hK : K.Less K') (h : withinStore K σ.size σ = true) : withinStore K' σ.size σ = true := by
  refine List.all_eq_true.2 fun r hr => ?_
  have := List.all_eq_true.1 h r hr
  revert this
  cases σ.cell? r with
  | none => exact id
  | some c => exact withinCell_mono hK (Nat.le_refl _)

theorem Whole.less {agent : Ref} {s s' : Sit} (h : Whole agent s) (hK : s.K.Less s'.K) (hf : s'.frames = s.frames) (hc : s'.context = s.context) (hs : s'.store = s.store) (hp : s'.passes = s.passes) : Whole agent s' := by
  refine ⟨by rw [hs]; exact withinStore_less hK h.store, by rw [hf, hs]; exact List.all_eq_true.2 fun f hm => Knowledge.withinFrame_mono hK (Nat.le_refl _) (List.all_eq_true.1 h.frames f hm),
    by rw [hc, hs]; exact h.context, by rw [hs]; exact h.agent, by rw [hs]; exact h.size, by rw [hp]; exact h.passes⟩

/-- The real run is at the same place under another filling that says the same of what is there. -/
theorem under_agree {G : Filling sorts} {agent : Ref} (hu : Under (M := withAnswers p answers) F (Filled F) (fun _ _ _ _ => True) (s.conf agent) d) (hw : Whole agent s)
    (hA : Agree s.K s.store.size F G) (addr : F.addr = G.addr) (shared : ∀ r, G.shared r = F.shared r) (fixed : ∀ r, G.fixed r = F.fixed r) :
    Under (M := withAnswers p answers) G (Filled G) (fun _ _ _ _ => True) (s.conf agent) d where
  frames := hu.frames.trans (hA.frames hw.frames)
  context := hu.context.trans (context_agree hA hw.context)
  agent := hu.agent.trans (hA.addr _ hw.agent)
  store := Filled.agree hu.store hA addr (fun r h => by rw [← shared]; exact h) (fun k => by rw [fixed]; exact hu.store.alone k) hw.store
  host := trivial

/-- A term that fits has a value. -/
theorem At.has_value (h : At W B q Own first n Φ s env F d) {t : Term sorts} (ht : Term.fits (M := withAnswers p answers) s.K t = true) (hs : t.args.all (says s.K W.ground.store.size) = true) :
    ∃ w, valueOf p answers env t.op t.args = some w := by
  have fits := ((Term.fits_iff (M := withAnswers p answers)).1 ht).2
  obtain ⟨w, hw, -⟩ := shapeOfTerm_sound h.knows fits
  have computed : computes t.op = true := by
    unfold Knowledge.shapeOfTerm at fits
    split at fits
    case h_2 => cases fits
    cases hop : t.op with
    | same | rounds => rw [hop] at fits; cases fits
    | _ => rfl
  have free := value_free hw computed
  obtain ⟨es, he, hes⟩ := h.free_all hs free.1
  exact ⟨w, valueOf_of he hes hw free.2⟩

/-- With a term for the value of an operation. -/
theorem At.also (h : At W B q Own first n Φ s env F d) (hw : Whole W.agent s) {t : Term sorts} (ht : Term.fits (M := withAnswers p answers) s.K t = true)
    (hr : t.ref = s.next) (hs : t.args.all (says s.K W.ground.store.size) = true) {w : Val sorts} (hv : valueOf p answers env t.op t.args = some w) :
    At W B q Own first n Φ { s with K := Knowledge.also (M := withAnswers p answers) s.K t, next := s.next + 1 } (env ++ [.val w]) (Filling.also (M := withAnswers p answers) F t) d := by
  have fits := (Term.fits_iff (M := withAnswers p answers)).1 ht
  have next := h.knows.also h.closed ht
  have term := also_term h.knows h.closed ht
  obtain ⟨hv, free⟩ := h.value hs hv
  have above : s.store.size ≤ t.ref := by rw [hr]; exact Nat.le_trans (Nat.le_trans hw.size (Nat.le_add_right _ _)) h.next_le
  have hA : Agree s.K s.store.size F (Filling.also (M := withAnswers p answers) F t) := new_agree (M := withAnswers p answers) fits.1 (fun r hr' => by rw [hr]; exact h.known_less hr') above
  let G : Filling sorts := Filling.also (M := withAnswers p answers) F t
  have value : G.val t.val = w := Option.some.inj (term.1.symm.trans hv)
  have here : Stands B W.protos Φ (G.val t.val) (.val w) := by rw [value]; have := Stands.val (B := B) (O := W.protos) (Φ := Φ) w; rwa [free_val B free] at this
  have last : t.ref = unknownsFrom + env.length := hr.trans h.next
  have shape (r : Nat) : (Knowledge.also (M := withAnswers p answers) s.K t).shape r = if r = t.ref ∧ t.shape.isMarked = false then some t.shape else s.K.shape r := rfl
  have marks (r : Nat) : (Knowledge.also (M := withAnswers p answers) s.K t).marks r = if r = t.ref then t.shape.ofMark (s.K.marks r) else s.K.marks r := rfl
  refine { knows := next.1, closed := next.2, both := rfl, unsaid := h.unsaid, secret := h.secret, bigger := h.bigger, rest := h.rest, within := h.within, low := h.low, stays := h.stays, high := h.high, owned := h.owned, size := h.size, above := h.above, heap := h.heap,
           under := under_agree (s := s) h.under hw hA rfl (fun _ => rfl) (fun _ => rfl), ground := ?_, stands := fun i e he => ?_, next := ?_, known := fun r hr' => ?_, marks := fun r hr' => ?_, solid := h.solid, apart := h.apart, bare := h.bare, passes := h.passes, known_thing := h.known_thing, values := fun r h₁ h₂ => (also_less _ t).1 r (h.values r h₁ h₂),
           most := h.most, count := h.count, things := ?_ }
  · refine ⟨h.ground.addr, fun r hr' => ?_, fun r hr' => (by cases hr'), fun r t hr' => h.ground.unsaid r t hr', fun r hr' => h.ground.secret r hr'⟩
    have lt : r < W.ground.store.size := hr'.resolve_left (by exact Bool.noConfusion)
    exact (h.ground.sym r (.inr lt)).trans (hA.sym r (.inr (Nat.lt_of_lt_of_le lt (Nat.le_trans h.above h.size))))
  · rcases getElem?_either he with old | ⟨j, rfl, new⟩
    · have lt : i < env.length := (List.getElem?_eq_some_iff.1 old).1
      have ne : unknownsFrom + i ≠ t.ref := fun e => by
        have e : unknownsFrom + i = unknownsFrom + env.length := e.trans last
        omega
      obtain ⟨hs', hm⟩ := h.stands i e old
      constructor
      · intro hk
        rw [shape, ite_eq_right (fun c => ne c.1)] at hk
        have same : F.val (.sym (unknownsFrom + i)) = G.val (.sym (unknownsFrom + i)) := also_val (M := withAnswers p answers) h.knows fits ((settled_iff (M := withAnswers p answers)).2 (.inr hk))
        show Stands B W.protos Φ (G.val (.sym (unknownsFrom + i))) e
        rw [← same]
        exact hs' hk
      · intro hk
        rw [marks, ite_eq_right ne] at hk
        have same : F.val (mark (unknownsFrom + i)) = G.val (mark (unknownsFrom + i)) := also_val (M := withAnswers p answers) h.knows fits ((settled_iff (M := withAnswers p answers)).2 (.inr (by
          show (Knowledge.ofReal s.K (markOf (unknownsFrom + i))).known.isSome = true
          unfold Knowledge.ofReal; rw [marked_markOf]; exact hk)))
        show Stands B W.protos Φ (G.val (mark (unknownsFrom + i))) e
        rw [← same]
        exact hm hk
    · cases j with
      | succ j => cases new
      | zero =>
        cases new
        show (((Knowledge.also (M := withAnswers p answers) s.K t).shape (unknownsFrom + env.length)).isSome = true → Stands B W.protos Φ (G.val (.sym (unknownsFrom + env.length))) _) ∧
          (((Knowledge.also (M := withAnswers p answers) s.K t).marks (unknownsFrom + env.length)).isKnown = true → Stands B W.protos Φ (G.val (mark (unknownsFrom + env.length))) _)
        rw [← last]
        constructor
        · intro hk
          rw [shape] at hk
          split at hk
          · next c =>
            have e : t.val = .sym t.ref := by unfold Term.val; rw [c.2]
            rw [← e]; exact here
          · have := h.known_less hk; rw [hr] at this; exact absurd this (Nat.lt_irrefl _)
        · intro hk
          rw [marks, ite_eq_left rfl] at hk
          have e : t.val = mark t.ref := by
            unfold Term.val
            cases hsh : t.shape <;> rw [hsh] at hk <;> first
              | rfl
              | (have := (h.marks _ hk).2; rw [hr] at this; exact absurd this (Nat.lt_irrefl _))
          rw [← e]; exact here
  · show s.next + 1 = _
    rw [h.next, List.length_append]; rfl
  · rw [shape] at hr'
    split at hr'
    · next c => rw [c.1, hr]; exact .inl ⟨by rw [h.next]; exact Nat.le_add_right _ _, Nat.lt_succ_self _⟩
    · exact (h.known r hr').imp_left fun this => ⟨this.1, Nat.lt_succ_of_lt this.2⟩
  · rw [marks] at hr'
    split at hr'
    · next c => rw [c, hr]; exact ⟨by rw [h.next]; exact Nat.le_add_right _ _, Nat.lt_succ_self _⟩
    · have := h.marks r hr'; exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩

  · obtain ⟨A, placed, own⟩ := h.things
    refine ⟨A, { placed with holds := fun i x hx => ?_ }, own⟩
    obtain ⟨k, ds, hk, ⟨m, hc, hm⟩, holds⟩ := placed.holds i x hx
    refine ⟨k, ds, hk, ⟨m, hc, getElem?_left hm⟩, ?_⟩
    have less : opaqueFrom + x.value < t.ref := by
      rw [hr]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (h.known_thing hx) _) h.next_le
    have same : F.val (.sym (opaqueFrom + x.value)) = G.val (.sym (opaqueFrom + x.value)) := by
      have hu : G.unknown (opaqueFrom + x.value) = F.unknown (opaqueFrom + x.value) := ite_eq_right fun c => absurd c.1 (Nat.ne_of_lt less)
      cases hv : F.unknown (opaqueFrom + x.value) with
      | some w => rw [F.val_sym_unknown hv, G.val_sym_unknown (hu.trans hv)]
      | none => rw [F.val_sym hv, G.val_sym (hu.trans hv)]; rfl
    rw [← same]; exact holds

/-- With the answer to a question. -/
theorem At.assume (h : At W B q Own first n Φ s env F d) {op : Op} {args : List (Val sorts)} {ss : List Shape} {b : Bool} (hk : Knowledge.shapesOf (M := withAnswers p answers) s.K args = some ss)
    (hs : args.all (says s.K W.ground.store.size) = true) (hv : valueOf p answers env op args = some (.bool b)) :
    At W B q Own first n Φ { s with K := Knowledge.assume (M := withAnswers p answers) s.K op args b } env F d := by
  obtain ⟨h₁, h₂⟩ := h.knows.assume h.both h.closed (by rw [hk]; rfl) (h.value hs hv).1
  exact { h with knows := h₁, closed := h₂, under := ⟨h.under.frames, h.under.context, h.under.agent, h.under.store, trivial⟩, stands := h.stands, known := h.known, marks := h.marks, known_thing := h.known_thing, values := h.values }

end

end Facts.Pieces
