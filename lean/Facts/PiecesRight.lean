import Facts.Pieces

/-!
# The real run does what the small program says

What `check` says yes to is so for all data (`pieces_right`, spec 031 DEC-3, DEC-4). `At` says where a real run is, when the one with unknowns is at some place and the unknowns are these data.
It stays so from one node of a plan to the next one. Where a piece is called, the real run is at the place where that one begins, for which all of this is known already, since the small
program takes less steps there.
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

/-- A real run is at a place. The cells of the loaded program are where `B` says, the data are in `Φ`, and when the piece began the store was `first`, and the run with unknowns had `n` cells. -/
structure At (W : World p answers) (B : Filling sorts) (Φ : Heap) (first : Store) (n : Nat) (s : Sit) (env : List Data) (F : Filling sorts) (d : Config (withAnswers p answers) nobody) : Prop where
  knows : Filling.Knows (M := withAnswers p answers) F s.K
  closed : Knowledge.Closed (M := withAnswers p answers) s.K
  both : F.both = false
  unsaid : ∀ r t, F.unsaid r t = false
  secret : ∀ r, F.secret r = false
  low : Low first n F
  stays : ∀ r : Nat, r < n → F.fixed r = true
  under : Under (M := withAnswers p answers) F (FilledIn first F) (fun _ _ _ _ => True) (s.conf W.agent) d
  ground : Agree (Knowledge.nothing (S := sorts)) W.ground.store.size B F
  stands : ∀ (i : Nat) (e : Data), env[i]? = some e → ((s.K.shape (unknownsFrom + i)).isSome = true → Stands B W.protos Φ (F.val (.sym (unknownsFrom + i))) e) ∧
    ((s.K.marks (unknownsFrom + i)).isKnown = true → Stands B W.protos Φ (F.val (mark (unknownsFrom + i))) e)
  next : s.next = unknownsFrom + env.length
  known : ∀ r : Nat, (s.K.shape r).isSome = true → unknownsFrom ≤ r ∧ r < s.next
  marks : ∀ r : Nat, (s.K.marks r).isKnown = true → unknownsFrom ≤ r ∧ r < s.next
  /-- The cells of the loaded program are alone, and no cell that is alone is one of the data. -/
  solid : ∀ r : Nat, r < W.ground.store.size → F.shared r = false
  apart : ∀ r : Nat, F.shared r = false → Φ (F.addr r) = none
  bare : ∀ r : Nat, B.unknown r = none ∧ B.marks r = none

/-- No address leads out of a place. -/
structure Whole (agent : Ref) (s : Sit) : Prop where
  store : withinStore s.K s.store.size s.store = true
  frames : s.frames.all (s.K.withinFrame s.store.size) = true
  context : s.context.all (fun r => Nat.blt r s.store.size) = true
  agent : agent < s.store.size
  size : s.store.size ≤ unknownsFrom

theorem whole_spec {agent : Ref} {s : Sit} {K : Knowledge sorts} {seen : Store} (hs : withinStore K seen.size seen = true) (hK : K.Less s.K) (h : s.whole agent seen = true) :
    Whole agent s ∧ seen.size ≤ s.store.size := by
  simp only [Sit.whole, Bool.and_eq_true] at h
  exact ⟨⟨withinSince_sound hs hK h.1.1.1.1, h.1.1.1.2, h.1.1.2, Nat.blt_eq.mp h.1.2, Nat.ble_eq.mp h.2⟩, withinSince_size h.1.1.1.1⟩

theorem free_val (B : Filling sorts) {v : Val sorts} (h : isFree v = true) : B.val v = v := by cases v <;> first | rfl | cases h

variable {W : World p answers} {B : Filling sorts} {Φ : Heap} {first : Store} {n : Nat} {s : Sit} {env : List Data} {F : Filling sorts} {d : Config (withAnswers p answers) nobody}

/-- What a value stands for, of which the check knows that it stands for something. -/
theorem At.data (h : At W B Φ first n s env F d) {v : Val sorts} {e : Data} (hv : says s.K W.ground.store.size v = true) (hd : dataOf env v = some e) : Stands B W.protos Φ (F.val v) e := by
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

theorem At.allData (h : At W B Φ first n s env F d) : ∀ {vs : List (Val sorts)} {es : List Data}, vs.all (says s.K W.ground.store.size) = true → allData env vs = some es →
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
      | object => cases hu
      | val w =>
        unfold asFree at hu
        split at hu
        case h_2 => cases hu
        next us' hw hus =>
        cases hu
        rw [List.map_cons, free_args (Nat.succ.inj size) (fun i v e hv he => each (i + 1) v e hv he) hus, (each 0 v _ rfl rfl).val_eq, free_val B hw]

/-- What an operation gives in the small program, it gives in the real run, too. -/
theorem At.value (h : At W B Φ first n s env F d) {op : Op} {args : List (Val sorts)} {w : Val sorts} (hs : args.all (says s.K W.ground.store.size) = true)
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
  | object => cases free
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
theorem At.free_data (h : At W B Φ first n s env F d) {v : Val sorts} (hv : says s.K W.ground.store.size v = true) (free : isFree (F.val v) = true) : dataOf env v = some (.val (F.val v)) := by
  cases v with
  | sym r =>
    simp only [says, dataOf] at hv ⊢
    split at hv
    · next le =>
      rw [ite_eq_left le]
      have lt := (h.known r hv).2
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

theorem At.free_all (h : At W B Φ first n s env F d) : ∀ {vs : List (Val sorts)}, vs.all (says s.K W.ground.store.size) = true → (vs.map F.val).all isFree = true →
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

theorem Whole.less {agent : Ref} {s s' : Sit} (h : Whole agent s) (hK : s.K.Less s'.K) (hf : s'.frames = s.frames) (hc : s'.context = s.context) (hs : s'.store = s.store) : Whole agent s' := by
  refine ⟨by rw [hs]; exact withinStore_less hK h.store, by rw [hf, hs]; exact List.all_eq_true.2 fun f hm => Knowledge.withinFrame_mono hK (Nat.le_refl _) (List.all_eq_true.1 h.frames f hm),
    by rw [hc, hs]; exact h.context, by rw [hs]; exact h.agent, by rw [hs]; exact h.size⟩

/-- The real run is at the same place under another filling that says the same of what is there. -/
theorem under_agree {G : Filling sorts} {agent : Ref} (hu : Under (M := withAnswers p answers) F (FilledIn first F) (fun _ _ _ _ => True) (s.conf agent) d) (hw : Whole agent s)
    (hA : Agree s.K s.store.size F G) (addr : F.addr = G.addr) (shared : ∀ r, G.shared r = F.shared r) (fixed : ∀ r, G.fixed r = F.fixed r) :
    Under (M := withAnswers p answers) G (FilledIn first G) (fun _ _ _ _ => True) (s.conf agent) d where
  frames := hu.frames.trans (hA.frames hw.frames)
  context := hu.context.trans (context_agree hA hw.context)
  agent := hu.agent.trans (hA.addr _ hw.agent)
  store := by
    obtain ⟨filled, size, rest⟩ := hu.store
    refine ⟨filled.agree hA addr (fun r h => by rw [← shared]; exact h) (fun k => by rw [fixed]; exact filled.alone k) hw.store, size, fun t ht no => rest t ht fun r hr => ?_⟩
    rw [addr]; exact no r (by rw [fixed]; exact hr)
  host := trivial

/-- A term that fits has a value. -/
theorem At.has_value (h : At W B Φ first n s env F d) {t : Term sorts} (ht : Term.fits (M := withAnswers p answers) s.K t = true) (hs : t.args.all (says s.K W.ground.store.size) = true) :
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
theorem At.also (h : At W B Φ first n s env F d) (hw : Whole W.agent s) (size : W.ground.store.size ≤ s.store.size) {t : Term sorts} (ht : Term.fits (M := withAnswers p answers) s.K t = true)
    (hr : t.ref = s.next) (hs : t.args.all (says s.K W.ground.store.size) = true) {w : Val sorts} (hv : valueOf p answers env t.op t.args = some w) :
    At W B Φ first n { s with K := Knowledge.also (M := withAnswers p answers) s.K t, next := s.next + 1 } (env ++ [.val w]) (Filling.also (M := withAnswers p answers) F t) d := by
  have fits := (Term.fits_iff (M := withAnswers p answers)).1 ht
  have next := h.knows.also h.closed ht
  have term := also_term h.knows h.closed ht
  obtain ⟨hv, free⟩ := h.value hs hv
  have above : s.store.size ≤ t.ref := by rw [hr, h.next]; exact Nat.le_trans hw.size (Nat.le_add_right _ _)
  have hA : Agree s.K s.store.size F (Filling.also (M := withAnswers p answers) F t) := new_agree (M := withAnswers p answers) fits.1 (fun r hr' => by rw [hr]; exact (h.known r hr').2) above
  let G : Filling sorts := Filling.also (M := withAnswers p answers) F t
  have value : G.val t.val = w := Option.some.inj (term.1.symm.trans hv)
  have here : Stands B W.protos Φ (G.val t.val) (.val w) := by rw [value]; have := Stands.val (B := B) (O := W.protos) (Φ := Φ) w; rwa [free_val B free] at this
  have last : t.ref = unknownsFrom + env.length := hr.trans h.next
  have shape (r : Nat) : (Knowledge.also (M := withAnswers p answers) s.K t).shape r = if r = t.ref ∧ t.shape.isMarked = false then some t.shape else s.K.shape r := rfl
  have marks (r : Nat) : (Knowledge.also (M := withAnswers p answers) s.K t).marks r = if r = t.ref then t.shape.ofMark (s.K.marks r) else s.K.marks r := rfl
  refine { knows := next.1, closed := next.2, both := rfl, unsaid := h.unsaid, secret := h.secret, low := ⟨h.low.low, h.low.high⟩, stays := h.stays,
           under := under_agree (s := s) h.under hw hA rfl (fun _ => rfl) (fun _ => rfl), ground := ?_, stands := fun i e he => ?_, next := ?_, known := fun r hr' => ?_, marks := fun r hr' => ?_, solid := h.solid, apart := h.apart, bare := h.bare }
  · refine ⟨h.ground.addr, fun r hr' => ?_, fun r hr' => (by cases hr'), fun r t hr' => h.ground.unsaid r t hr', fun r hr' => h.ground.secret r hr'⟩
    have lt : r < W.ground.store.size := hr'.resolve_left (by exact Bool.noConfusion)
    exact (h.ground.sym r (.inr lt)).trans (hA.sym r (.inr (Nat.lt_of_lt_of_le lt size)))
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
          · have := (h.known _ hk).2; rw [hr] at this; exact absurd this (Nat.lt_irrefl _)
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
    · next c => rw [c.1, hr]; exact ⟨by rw [h.next]; exact Nat.le_add_right _ _, Nat.lt_succ_self _⟩
    · have := h.known r hr'; exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
  · rw [marks] at hr'
    split at hr'
    · next c => rw [c, hr]; exact ⟨by rw [h.next]; exact Nat.le_add_right _ _, Nat.lt_succ_self _⟩
    · have := h.marks r hr'; exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩

/-- With the answer to a question. -/
theorem At.assume (h : At W B Φ first n s env F d) {op : Op} {args : List (Val sorts)} {ss : List Shape} {b : Bool} (hk : Knowledge.shapesOf (M := withAnswers p answers) s.K args = some ss)
    (hs : args.all (says s.K W.ground.store.size) = true) (hv : valueOf p answers env op args = some (.bool b)) :
    At W B Φ first n { s with K := Knowledge.assume (M := withAnswers p answers) s.K op args b } env F d := by
  obtain ⟨h₁, h₂⟩ := h.knows.assume h.both h.closed (by rw [hk]; rfl) (h.value hs hv).1
  exact ⟨h₁, h₂, h.both, h.unsaid, h.secret, h.low, h.stays, h.under, h.ground, h.stands, h.next, h.known, h.marks, h.solid, h.apart, h.bare⟩

/-! ## Where a piece begins -/

/-- Where nothing is hidden, the cell of a piece with values in the place of its unknowns is at the same address of the real store, when what the unknowns are is as before. -/
theorem cellWith_filled {F G T : Filling sorts} {r : Ref} {c e : Cell} (h : CellFilled F r c e) {K : Knowledge sorts} {m : Nat} (hA : Agree K m F (G.comp T)) (hc : withinCell K m c = true)
    (hF : ∀ r t, F.unsaid r t = false) (sF : ∀ r, F.secret r = false) (hG : ∀ r t, G.unsaid r t = false) (sG : ∀ r, G.secret r = false) (lone : ∀ r, G.shared r = false ∨ m ≤ r)
    (stays : ∀ r : Nat, r < m → T.addr r = r) : CellFilled G r (cellWith T c) e := by
  simp only [withinCell, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := hc
  have keys : ∀ p ∈ (cellWith T c).props.toList, G.sharesKey p.1 = false := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (show p ∈ c.props.toList.map fun p => (T.key p.1, T.property p.2) from hp)
    obtain ⟨k, q⟩ := q
    cases k with
    | str => rfl
    | sym t =>
      have lt : (t : Nat) < m := by
        have := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 h₃ _ hq)).1
        exact Nat.blt_eq.mp this
      show G.shared (T.addr t) = false
      rw [stays t lt]
      exact (lone t).resolve_right (Nat.not_le.2 lt)
  refine ⟨h.kind, ?_, ?_, .of_others keys ?_, ?_, ?_, keys⟩
  · rw [others_none (G.hidden_none (sG r)), others_none (G.hidden_none (sG r))]
    have := h.fields
    rw [others_none (F.hidden_none (sF r)), others_none (F.hidden_none (sF r))] at this
    rw [this, hA.fields h₁]; exact Filling.comp_fields G T c.fields
  · rw [h.elems, hA.map h₂]; exact Filling.comp_map G T c.elems.toList
  · rw [others_none (isNamed_none (hG r)), others_none (isNamed_none (hG r)), h.props.all (hF r)]
    show _ = (c.props.toList.map fun p => (T.key p.1, T.property p.2)).map _
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨hk, hv⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h₃ p hp)
    show (F.key p.1, F.property p.2) = (G.key (T.key p.1), G.property (T.property p.2))
    rw [hA.key hk, hA.property hv, Filling.comp_key, Filling.comp_property]
  · have := h.bindings
    rw [others_none (hF r), others_none (hF r)] at this
    rw [others_none (hG r), others_none (hG r), this]
    show _ = (c.bindings.toList.map fun p => (p.1, T.binding p.2)).map _
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    show (p.1, F.binding p.2) = (p.1, G.binding (T.binding p.2))
    rw [hA.binding (List.all_eq_true.1 h₄ p hp), Filling.comp_binding]
  · rw [h.suspended]
    show _ = (c.suspended.map T.frame).map _
    rw [List.map_map]
    refine List.map_congr_left fun f hf => ?_
    show F.frame f = G.frame (T.frame f)
    rw [hA.frame (List.all_eq_true.1 h₅ f hf), Filling.comp_frame]

/-! ## From one place to the next -/

/-- Where the run has come to, all is as it was, but for where the cells are that were made later. -/
theorem At.moved (h : At W B Φ first n s env F d) (size : W.ground.store.size ≤ n) (agent : W.agent < n) (heap : ∀ t c, Φ t = some c → first.cell? t = some c) {G : Filling sorts}
    {c d' : Config (withAnswers p answers) nobody} (moved : F.Moved G) (low : Low first n G) (same : ∀ r : Nat, r < n → G.addr r = F.addr r) (hK : Filling.Knows (M := withAnswers p answers) G s.K)
    (hu : Under (M := withAnswers p answers) G (FilledIn first G) (fun _ _ _ _ => True) c d') (ag : d'.agent = d.agent) :
    At W B Φ first n { s with frames := c.frames, context := c.context, store := c.store } env G d' where
  knows := hK
  closed := h.closed
  both := moved.both.trans h.both
  unsaid r t := by rw [moved.unsaid]; exact h.unsaid r t
  secret r := by rw [moved.secret]; exact h.secret r
  low := low
  stays r hr := by rw [moved.fixed]; exact h.stays r hr
  under := ⟨hu.frames, hu.context, ag.trans (h.under.agent.trans (same _ agent).symm), hu.store, trivial⟩
  ground := by
    have val (r : Nat) (hr : r < W.ground.store.size) : F.addr r = G.addr r := (same r (Nat.lt_of_lt_of_le hr size)).symm
    refine ⟨fun r hr => (h.ground.addr r hr).trans (val r hr), fun r hr => ?_, fun r hr => (by cases hr), fun r t hr => by rw [moved.unsaid]; exact h.ground.unsaid r t hr,
      fun r hr => by rw [moved.secret]; exact h.ground.secret r hr⟩
    have lt : r < W.ground.store.size := hr.resolve_left (by exact Bool.noConfusion)
    rw [h.ground.sym r (.inr lt)]
    cases hv : F.unknown r with
    | some w => rw [F.val_sym_unknown hv, G.val_sym_unknown (w := w) (by rw [moved.unknown]; exact hv)]
    | none => rw [F.val_sym hv, G.val_sym (r := r) (by rw [moved.unknown]; exact hv), val r lt]
  stands i e he := by
    obtain ⟨hs, hm⟩ := h.stands i e he
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (h.knows.unknown_ne _ hk)
      have := hs hk
      rw [F.val_sym_unknown hw] at this
      rw [G.val_sym_unknown (w := w) (by rw [moved.unknown]; exact hw)]; exact this
    · have := hm hk
      have says := h.knows.marks (unknownsFrom + i)
      cases hw : F.marks (unknownsFrom + i) with
      | none =>
        revert hk says
        cases s.K.marks (unknownsFrom + i) with
        | integer => intro _ says; rw [hw] at says; obtain ⟨_, e, _⟩ := says; cases e
        | unused => intro hk; cases hk
        | anything => intro hk; cases hk
      | some w =>
        have b : F.behind (markOf (unknownsFrom + i)) = some w := by unfold Filling.behind; rw [marked_markOf]; exact hw
        have b' : G.behind (markOf (unknownsFrom + i)) = some w := by unfold Filling.behind; rw [marked_markOf]; exact (congrFun moved.marks _).trans hw
        have e₁ : F.val (mark (unknownsFrom + i)) = w.val := F.val_real_unknown b
        have e₂ : G.val (mark (unknownsFrom + i)) = w.val := G.val_real_unknown b'
        rw [e₂, ← e₁]; exact this
  next := h.next
  known := h.known
  marks := h.marks
  bare := h.bare
  solid r hr := by rw [moved.shared]; exact h.solid r hr
  apart r hr := by
    rcases Nat.lt_or_ge r n with lt | ge
    · rw [same r lt]; exact h.apart r (by rw [← moved.shared]; exact hr)
    · cases hΦ : Φ (G.addr r) with
      | none => rfl
      | some c =>
        have := heap _ c hΦ
        rw [show first.cell? (G.addr r) = none from Memory.get?_none _ (low.high r ge)] at this; cases this

/-! ## Into a piece -/

section
variable {m size : Nat} {cells : List Nat} (ap : areApart m size cells = true) (args : List Lang) (hidden : List (Val sorts))

theorem enters_ground {r : Nat} (hr : r < m) : (enters ap args hidden).addr r = r := ite_eq_left hr

theorem enters_own {j t : Nat} (ht : cells[j]? = some t) : (enters ap args hidden).addr (m + j) = t := by
  show moreAddr (fun r => r) m size cells (m + j) = t
  unfold moreAddr
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ht]

theorem enters_later (k : Nat) : (enters ap args hidden).addr (m + cells.length + k) = size + k := by
  show moreAddr (fun r => r) m size cells (m + cells.length + k) = size + k
  unfold moreAddr
  rw [ite_eq_right (by omega), show m + cells.length + k - m = cells.length + k by omega, List.getElem?_eq_none (by omega)]
  show size + (cells.length + k - cells.length) = _
  omega

theorem enters_unknown (i : Nat) : (enters ap args hidden).unknown (unknownsFrom + i) = args[i]? := atFrom_add _ _ _

theorem enters_low {r : Nat} (hr : r < unknownsFrom) : (enters ap args hidden).unknown r = none := atFrom_below hr

/-- On the ground nothing is elsewhere. -/
theorem enters_same (le : m ≤ unknownsFrom) : Agree (Knowledge.nothing (S := sorts)) m .same (enters ap args hidden) := by
  refine ⟨fun r hr => (enters_ground ap args hidden hr).symm, fun r hr => ?_, fun r hr => (by cases hr), fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  have lt : r < m := hr.resolve_left (by exact Bool.noConfusion)
  rw [Filling.same.val_sym rfl, (enters ap args hidden).val_sym (r := r) (enters_low ap args hidden (Nat.lt_of_lt_of_le lt le)), enters_ground ap args hidden lt]; rfl

end

theorem storeOf_size (q : Piece) : (storeOf W q).size = W.ground.store.size + q.cells.length := grown_size _ _

/-- The store where a piece begins is that of its caller, with the caller's values in the place of the unknowns, and more beside it. -/
theorem enters_filled {q : Piece} {σ : Store} {cells : List Nat} (ap : areApart W.ground.store.size σ.size cells = true) {args : List Lang} {hidden : List (Val sorts)} (le : W.ground.store.size ≤ unknownsFrom)
    (h : cellsFit W q (enters ap args hidden) cells σ = true) : Filled (enters ap args hidden) (storeOf W q) σ := by
  simp only [cellsFit, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨hc, len⟩, each⟩ := h
  obtain ⟨hs, old, -⟩ := changed_spec hc
  have later (k : Nat) : (enters ap args hidden).addr ((storeOf W q).size + k) = σ.size + k := by rw [storeOf_size, ← len]; exact enters_later ap args hidden k
  refine ⟨later, fun _ => rfl, fun (r : Nat) => ?_⟩
  have cell : (storeOf W q).cell? r = if r < W.ground.store.size then W.ground.store.cell? r else q.cells[r - W.ground.store.size]? := grown_cell _ _ r
  by_cases hr : r < W.ground.store.size
  · rw [cell, ite_eq_left hr, enters_ground ap args hidden hr]
    have same : σ.cell? r = W.ground.store.cell? r := (old r hr).resolve_right fun le => absurd hr (Nat.not_lt.2 (Nat.ble_eq.mp le))
    rw [same]
    cases hg : W.ground.store.cell? r with
    | none => exact .none
    | some c =>
      refine .some ((CellFilled.same r c).agree (enters_same ap args hidden le) (fun p _ => by cases p.1 <;> rfl) ?_)
      exact withinStore_spec W.ground.closed hg
  · obtain ⟨j, rfl⟩ : ∃ j, r = W.ground.store.size + j := ⟨r - W.ground.store.size, by omega⟩
    rw [cell, ite_eq_right hr, Nat.add_sub_cancel_left]
    cases hq : q.cells[j]? with
    | some c =>
      have lt := (List.getElem?_eq_some_iff.1 hq).1
      have := List.all_eq_true.1 each j (List.mem_range.2 lt)
      rw [hq] at this
      cases ht : cells[j]? with
      | none => rw [ht] at this; cases this
      | some t =>
        rw [ht] at this
        rw [enters_own ap args hidden ht]
        exact atFits_spec (fun _ => rfl) this
    | none =>
      have le := List.getElem?_eq_none_iff.1 hq
      obtain ⟨k, rfl⟩ : ∃ k, j = cells.length + k := ⟨j - cells.length, by omega⟩
      rw [← Nat.add_assoc, enters_later, show σ.cell? (σ.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _)]
      exact .none

theorem onto_map {M : Model} (F : Filling M.toSorts) (to : Nat) (below : List (Frame M.toSorts)) : ∀ fs : List (Frame M.toSorts), (onto to below fs).map F.frame = onto to (below.map F.frame) (fs.map F.frame)
  | [] => rfl
  | .alg a pc L d :: fs | .resumed c d :: fs => by
    have ih := onto_map F to below fs
    cases fs with
    | nil => rfl
    | cons f fs => simp only [onto, List.map_cons] at ih ⊢; rw [ih]; rfl

/-- The filling for a piece that is called: from its place to the one of the caller, and from there to the real run. All that is there when it begins stays as it is. -/
def inner (F S : Filling sorts) (size : Nat) : Filling sorts where
  addr := (F.comp S).addr
  shared := (F.comp S).shared
  addr_inj := (F.comp S).addr_inj
  stays r := Nat.blt r size || (F.comp S).stays r
  unknown r := (S.unknown r).map F.lang
  marks := (F.comp S).marks

theorem knownAt_shape (shapes : List Shape) (n size r : Nat) : (knownAt shapes n size).shape r = atFrom unknownsFrom shapes r := rfl

theorem knownAt_closed (shapes : List Shape) (n size : Nat) : Knowledge.Closed (M := withAnswers p answers) (knownAt shapes n size) := fun _ _ _ h => by cases h

theorem atFrom_none {α β : Type} {k r : Nat} {xs : List α} {ys : List β} (e : xs.length = ys.length) (h : atFrom k xs r = none) : atFrom k ys r = none := by
  unfold atFrom at h ⊢
  split at h
  · next le => rw [ite_eq_left le]; rw [List.getElem?_eq_none_iff] at h ⊢; omega
  · next nl => rw [ite_eq_right nl]

theorem At.entered (h : At W B Φ first n s env F d) (hw : Whole W.agent s) (agent : W.agent < W.ground.store.size) (size : W.ground.store.size ≤ s.store.size) {e : Piece} {args : List Lang} {depth : Nat}
    {cells : List Nat} {hidden : List (Val sorts)} {rest : List (Frame sorts)} (hb : beginsAt W e args depth cells hidden s = some rest) (says_ : args.all (fun v => says s.K W.ground.store.size v.val) = true)
    {ds : List Data} (hd : Pieces.allData env (args.map (·.val)) = some ds) (he : Whole W.agent (e.sit W)) :
    ∃ F' : Filling sorts, At W B Φ d.store (storeOf W e).size (e.sit W) ds F' ⟨e.frames.map F'.frame, e.context.map F'.addr, d.agent, d.store, (), 0⟩ ∧
      (s.frames.take e.frames.length).map F.frame = onto (M := withAnswers p answers) (returnsTo (M := withAnswers p answers) (s.frames.take e.frames.length) 0) [] (e.frames.map F'.frame) ∧
      (s.context.take e.context.length).map F.addr = e.context.map F'.addr ∧ rest = s.frames.drop e.frames.length ∧ s.context.length = e.context.length + depth := by
  unfold beginsAt at hb
  split at hb
  case isFalse => cases hb
  next ap =>
  dsimp only at hb
  split at hb
  case h_2 => cases hb
  next good =>
  cases hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at good
  obtain ⟨⟨⟨⟨⟨frames, context⟩, deep⟩, len⟩, fits⟩, alone⟩ := good
  let S := enters ap args hidden
  have le : W.ground.store.size ≤ unknownsFrom := Nat.le_trans size hw.size
  have hS : Filled S (storeOf W e) s.store := enters_filled ap le fits
  have cellsLen : cells.length = e.cells.length := by
    simp only [cellsFit, Bool.and_eq_true, Nat.beq_eq] at fits; exact fits.1.2
  let n' := (storeOf W e).size
  -- where a cell of the piece is in the run of the caller
  have inside_ (r : Nat) (hr : r < n') : (S.addr r : Nat) < s.store.size := hS.addr_lt hr
  have later (k : Nat) : S.addr (n' + k) = s.store.size + k := hS.next k
  have lone (r : Nat) : F.shared (S.addr r) = false := by
    rcases Nat.lt_or_ge r n' with lt | ge
    · by_cases hg : r < W.ground.store.size
      · rw [show S.addr r = r from enters_ground ap args hidden hg]; exact h.solid r hg
      · obtain ⟨j, rfl⟩ : ∃ j, r = W.ground.store.size + j := ⟨r - W.ground.store.size, by omega⟩
        have lt : j < cells.length := by rw [cellsLen]; have : W.ground.store.size + j < n' := lt; rw [show n' = _ from storeOf_size e] at this; omega
        rw [show S.addr (W.ground.store.size + j) = cells[j] from enters_own ap args hidden (List.getElem?_eq_getElem lt)]
        have : (!s.K.shares cells[j]) = true := List.all_eq_true.1 alone _ (List.getElem_mem lt)
        exact h.knows.alone ((Bool.not_eq_true' _).mp this)
    · obtain ⟨k, rfl⟩ : ∃ k, r = n' + k := ⟨r - n', by omega⟩
      rw [later]; exact F.shared_of_fixed (h.under.store.filled.alone k)
  have unknown_low (r : Nat) (hr : r < unknownsFrom) : F.unknown r = none := h.knows.known r (by
    cases hs : s.K.shape r with
    | none => rfl
    | some => have := (h.known r (by rw [hs]; rfl)).1; omega)
  let F' := inner F S n'
  have sh (r : Nat) : F'.shared r = false := by
    show (S.shared r || F.shared (S.addr r)) = false
    rw [lone r]; rfl
  have argsLen : args.length = e.vars := len
  have shapes (r : Nat) : (e.sit W).K.shape r = atFrom unknownsFrom (List.replicate e.vars Shape.any) r := rfl
  have unk (r : Nat) : F'.unknown r = (atFrom unknownsFrom args r).map F.lang := rfl
  have hA : Agree (e.sit W).K n' (F.comp S) F' := by
    refine ⟨fun _ _ => rfl, fun r hr => ?_, fun _ _ => rfl, fun r t ht => ?_, fun r hr => ?_⟩
    · have same : (F.comp S).unknown r = F'.unknown r := by
        cases hu : S.unknown r with
        | some w => simp only [Filling.comp, F', inner, hu]; rfl
        | none =>
          simp only [Filling.comp, F', inner, hu]
          refine unknown_low _ ?_
          rcases hr with hr | hr
          · rw [shapes, atFrom_none (ys := List.replicate e.vars Shape.any) (by rw [List.length_replicate]; exact argsLen) hu] at hr; cases hr
          · exact Nat.lt_of_lt_of_le (inside_ r hr) hw.size
      cases hv : F'.unknown r with
      | some w => rw [(F.comp S).val_sym_unknown (same.trans hv), F'.val_sym_unknown hv]
      | none => rw [(F.comp S).val_sym (same.trans hv), F'.val_sym hv]; rfl
    · have : (false || F.unsaid (S.addr r) t) = true := ht
      rw [h.unsaid] at this; cases this
    · have : (false || F.secret (S.addr r)) = true := hr
      rw [h.secret] at this; cases this
  have fixed (r : Nat) : F'.fixed r = (Nat.blt r n' || (F.comp S).stays r) := by
    show (F'.shared r || _) = _
    rw [sh r]; rfl
  have stays_later (k : Nat) : F'.fixed (n' + k) = false := by
    rw [fixed]
    have h₁ : Nat.blt (n' + k) n' = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
    have h₂ : (F.comp S).stays (n' + k) = false := by
      show (S.stays (n' + k) || F.stays (S.addr (n' + k))) = false
      rw [later]
      exact (Bool.or_eq_false_iff.1 (h.under.store.filled.alone k)).2
    rw [h₁, h₂]; rfl
  have filled : Filled F' (storeOf W e) d.store := (hS.comp h.under.store.filled).agree hA rfl (fun r hr => by rw [sh r] at hr; cases hr) stays_later he.store
  have knows : Filling.Knows (M := withAnswers p answers) F' (e.sit W).K := {
    known := fun r hr => by rw [unk, atFrom_none (by rw [List.length_replicate]; exact argsLen.symm) hr]; rfl
    has := fun r sh' hr => by
      rw [shapes] at hr
      obtain ⟨i, rfl, hi⟩ := atFrom_some hr
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
      rw [List.length_replicate] at hlt
      refine ⟨F.lang args[i], ?_, ?_⟩
      · rw [unk, atFrom_add, List.getElem?_eq_getElem (by omega)]; rfl
      · rw [List.getElem_replicate]; exact .any _ (F.lang args[i]).isLanguageValue
    made := fun _ _ _ _ hm => by cases hm
    shared := fun r hr => by rw [sh r] at hr; cases hr
    stays := fun (r : Nat) hr => by
      have hr' : F'.fixed r = true := by rw [fixed]; exact hr
      rcases Nat.lt_or_ge r n' with lt | ge
      · show (_ || Nat.blt r n') = true
        rw [Nat.blt_eq.mpr lt, Bool.or_true]
      · obtain ⟨k, rfl⟩ : ∃ k, r = n' + k := ⟨r - n', by omega⟩
        rw [stays_later k] at hr'; cases hr' }
  have addr (r : Nat) (hr : r < W.ground.store.size) : F'.addr r = F.addr r := congrArg F.addr (enters_ground ap args hidden hr)
  have dsLen : ds.length = e.vars := by
    have := (h.allData (vs := args.map (·.val)) (by rw [List.all_map]; exact says_) hd).1
    rw [this, List.length_map]; exact argsLen
  refine ⟨F', ?_, ?_, ?_, rfl, deep⟩
  · exact {
      knows := knows
      closed := knownAt_closed _ _ _
      both := rfl
      unsaid := fun _ _ => rfl
      secret := fun _ => rfl
      low := filled.low
      stays := fun r hr => by rw [fixed, Nat.blt_eq.mpr hr]; rfl
      under := ⟨rfl, rfl, h.under.agent.trans (addr _ agent).symm, filled.inside, trivial⟩
      ground := by
        refine ⟨fun r hr => (h.ground.addr r hr).trans (addr r hr).symm, fun r hr => ?_, fun r hr => (by cases hr), fun r t ht => by rw [← ht]; exact (h.unsaid r t).symm.trans (by
          have := h.ground.unsaid r t ht; rw [h.unsaid] at this; cases this), fun r hr => by have := h.ground.secret r hr; rw [h.secret] at this; cases this⟩
        have lt : r < W.ground.store.size := hr.resolve_left (by exact Bool.noConfusion)
        rw [h.ground.sym r (.inr lt), F.val_sym (unknown_low r (Nat.lt_of_lt_of_le lt le)), F'.val_sym (r := r) (by rw [unk, atFrom_below (Nat.lt_of_lt_of_le lt le)]; rfl), addr r lt]
      stands := fun i e' he' => by
        refine ⟨fun _ => ?_, fun hk => by cases hk⟩
        have lt := (List.getElem?_eq_some_iff.1 he').1
        have ha : args[i]? = some args[i] := List.getElem?_eq_getElem (by omega)
        have := (h.allData (vs := args.map (·.val)) (by rw [List.all_map]; exact says_) hd).2 i args[i].val e' (by rw [List.getElem?_map, ha]; rfl) he'
        rw [F'.val_sym_unknown (w := F.lang args[i]) (by rw [unk, atFrom_add, ha]; rfl)]
        exact this
      next := by show unknownsFrom + e.vars = _; rw [dsLen]
      known := fun r hr => by
        rw [shapes] at hr
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hr
        obtain ⟨i, rfl, hi⟩ := atFrom_some hx
        have := (List.getElem?_eq_some_iff.1 hi).1
        rw [List.length_replicate] at this
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left this _⟩
      marks := fun r hr => by cases hr
      solid := fun r _ => sh r
      apart := fun r _ => h.apart _ (lone r)
      bare := h.bare }
  · have own : s.frames.take e.frames.length = onto (M := withAnswers p answers) (returnsTo (M := withAnswers p answers) (s.frames.take e.frames.length) 0) [] (e.frames.map S.frame) := frames
    refine (congrArg (List.map F.frame) own).trans ?_
    refine (onto_map (M := withAnswers p answers) F _ [] (e.frames.map S.frame)).trans ?_
    have both : (e.frames.map S.frame).map F.frame = e.frames.map F'.frame := by
      have step : e.frames.map (F.comp S).frame = e.frames.map F'.frame := hA.frames he.frames
      rw [List.map_map]
      exact (List.map_congr_left fun f _ => (Filling.comp_frame F S f).symm).trans step
    exact congrArg (onto (M := withAnswers p answers) _ []) both
  · rw [context, List.map_map]; rfl

/-! ## Behind a call -/

/-- The same filling, with one more unknown. -/
def another (F : Filling sorts) (k : Nat) (u : Lang) : Filling sorts where
  addr := F.addr
  shared := F.shared
  addr_inj := F.addr_inj
  stays := F.stays
  unknown r := if (r : Nat) = k then some u else F.unknown r
  marks := F.marks
  unsaid := F.unsaid
  secret := F.secret

/-- What is known with one more unknown. -/
def _root_.Facts.Knowledge.another (K : Knowledge sorts) (k : Nat) (s : Shape) : Knowledge sorts := { K with shape := fun r => if (r : Nat) = k then some s else K.shape r }

theorem another_less (K : Knowledge sorts) (k : Nat) (s : Shape) : K.Less (K.another k s) := by
  refine ⟨fun r h => ?_, fun _ _ h => h⟩
  show (if (r : Nat) = k then some s else K.shape r).isSome = true
  split
  · rfl
  · exact h

/-- It changes nothing of what was known before. -/
theorem another_knows {K : Knowledge sorts} {F : Filling sorts} (hF : Filling.Knows (M := withAnswers p answers) F K) (hK : Knowledge.Closed (M := withAnswers p answers) K) {k : Nat}
    (new : K.shape k = none) {s : Shape} {u : Lang} (has : s.Has (M := withAnswers p answers) u.val) :
    Filling.Knows (M := withAnswers p answers) (another F k u) (K.another k s) ∧ Knowledge.Closed (M := withAnswers p answers) (K.another k s) := by
  let G := another F k u
  let L := K.another k s
  have shape_old {r : Nat} (hr : (K.shape r).isSome = true) : L.shape r = K.shape r := ite_eq_right fun e => by rw [e, new] at hr; cases hr
  have unknown_old {r : Nat} (hr : (K.shape r).isSome = true) : F.unknown r = G.unknown r := (ite_eq_right fun e => by rw [e, new] at hr; cases hr).symm
  have shapeOf {v : Val sorts} (hv : (Knowledge.shapeOf (M := withAnswers p answers) K v).isSome = true) :
      Knowledge.shapeOf (M := withAnswers p answers) L v = Knowledge.shapeOf (M := withAnswers p answers) K v := by
    cases v <;> first | rfl | exact shape_old hv | (rename_i m; cases m <;> rfl)
  have shapesOf : ∀ {vs : List (Val sorts)}, (Knowledge.shapesOf (M := withAnswers p answers) K vs).isSome = true →
      Knowledge.shapesOf (M := withAnswers p answers) L vs = Knowledge.shapesOf (M := withAnswers p answers) K vs := by
    intro vs
    induction vs with
    | nil => exact fun _ => rfl
    | cons v vs ih =>
      intro hv
      simp only [Knowledge.shapesOf] at hv ⊢
      split at hv
      · next s ts hs hts => rw [shapeOf (by rw [hs]; rfl), ih (by rw [hts]; rfl), hs, hts]
      · cases hv
  have settled {v : Val sorts} (hv : Knowledge.settled (M := withAnswers p answers) K v = true) : Knowledge.settled (M := withAnswers p answers) L v = true := by
    rcases settled_iff.1 hv with ⟨b, rfl⟩ | h
    · rfl
    · exact settled_iff.2 (.inr (by rw [shapeOf h]; exact h))
  have hne := hF.unknown_ne
  refine ⟨{
    known := fun r hr => ?_
    has := fun r s' hr => ?_
    made := fun op vs v w hv' hv => ?_
    marks := hF.marks
    unsaid := hF.unsaid
    shared := hF.shared
    stays := hF.stays
    secret := hF.secret }, fun op vs v hv => ?_⟩
  · have hr : (if (r : Nat) = k then some s else K.shape r) = none := hr
    show (if (r : Nat) = k then some u else F.unknown r) = none
    split at hr
    · cases hr
    · next ne => rw [ite_eq_right ne]; exact hF.known r hr
  · have hr : (if (r : Nat) = k then some s else K.shape r) = some s' := hr
    show ∃ w, (if (r : Nat) = k then some u else F.unknown r) = some w ∧ _
    split at hr
    · next e => cases hr; exact ⟨u, ite_eq_left e, has⟩
    · next ne => obtain ⟨w, hw, h⟩ := hF.has r s' hr; exact ⟨w, by rw [ite_eq_right ne]; exact hw, h⟩
  · have hc := hK op vs v hv'
    rw [← shapesOf_map (F := F) (G := G) (fun r hr => unknown_old hr) hne (fun _ _ => rfl) hc.1] at hv
    rw [← shapeOf_val (F := F) (G := G) (fun r hr => unknown_old hr) hne (fun _ _ => rfl) hc.2]
    exact hF.made op vs v w hv' hv
  · have hc := hK op vs v hv
    exact ⟨by rw [shapesOf hc.1]; exact hc.1, settled hc.2⟩

/-- spec 031 DEC-4: behind a call the run with unknowns goes on with one more unknown, which is what the call gave. The real store has all that it had, and maybe more. -/
theorem At.back (h : At W B Φ first n s env F d) (hw : Whole W.agent s) (size : W.ground.store.size ≤ n) (agent : W.agent < n) (heap : ∀ t c, Φ t = some c → first.cell? t = some c)
    {τ : Store} (grows : Grows d.store τ) {u : Lang} {e : Data} {shape : Shape} (has : shape.Has (M := withAnswers p answers) u.val) (stands : Stands B W.protos Φ u.val e) {own : List (Frame sorts)}
    {a : AlgId} {pc : Nat} {L : Array (Val sorts)} {dst dd : Nat} {fs : List (Frame sorts)} (frames : s.frames = own ++ .alg a pc L dst :: fs) :
    ∃ G : Filling sorts, At W B Φ first n (s.back shape a pc L dst dd fs) (env ++ [e]) G
      ⟨.alg a pc (setLocal (F.locals L) dd (.completion n%"normal" u.val (.enum n%"empty"))) dst :: fs.map F.frame, d.context, d.agent, τ, (), 0⟩ ∧ ∀ r : Nat, r < n → G.addr r = F.addr r := by
  obtain ⟨G₁, moved, hA, hR⟩ := h.under.store.later grows hw.store h.knows.unknown_ne
  let s₁ : Sit := { s with frames := .alg a pc L dst :: fs }
  have low : Low first n G₁ := h.low.later (h.low.size h.under.store) hA.addr hR
  have same (r : Nat) (hr : r < n) : G₁.addr r = F.addr r := (hA.addr r (Nat.lt_of_lt_of_le hr (h.low.size h.under.store))).symm
  have inFrames : (Frame.alg a pc L dst :: fs).all (s.K.withinFrame s.store.size) = true := by
    have := hw.frames
    rw [frames, List.all_append, Bool.and_eq_true] at this
    exact this.2
  have frames₁ : (Frame.alg a pc L dst :: fs).map F.frame = (Frame.alg a pc L dst :: fs).map G₁.frame := hA.frames inFrames
  have h₁ : At W B Φ first n s₁ env G₁ ⟨(Frame.alg a pc L dst :: fs).map F.frame, d.context, d.agent, τ, (), 0⟩ :=
    h.moved size agent heap (c := s₁.conf W.agent) moved low same (h.knows.moved h.closed moved)
      ⟨frames₁, h.under.context.trans (context_agree hA hw.context), h.under.agent.trans (hA.addr _ hw.agent), hR, trivial⟩ rfl
  have hw₁ : Whole W.agent s₁ := ⟨hw.store, inFrames, hw.context, hw.agent, hw.size⟩
  have new : s.K.shape s.next = none := by
    cases hs : s.K.shape s.next with
    | none => rfl
    | some => exact absurd (h.known _ (by rw [hs]; rfl)).2 (Nat.lt_irrefl _)
  have above : s.store.size ≤ s.next := by rw [h.next]; exact Nat.le_trans hw.size (Nat.le_add_right _ _)
  let G := another G₁ s.next u
  have unk {r : Nat} (hr : r ≠ s.next) : G.unknown r = G₁.unknown r := ite_eq_right hr
  have val {r : Nat} (hr : r ≠ s.next) : G₁.val (.sym r) = G.val (.sym r) := by
    cases hv : G₁.unknown r with
    | some w => rw [G₁.val_sym_unknown hv, G.val_sym_unknown (r := r) ((unk hr).trans hv)]
    | none => rw [G₁.val_sym hv, G.val_sym (r := r) ((unk hr).trans hv)]; rfl
  have hA₂ : Agree s.K s.store.size G₁ G := by
    refine ⟨fun _ _ => rfl, fun r hr => val fun e => ?_, fun _ _ => rfl, fun _ _ h => h, fun _ h => h⟩
    rcases hr with hr | hr
    · rw [e, new] at hr; cases hr
    · rw [e] at hr; exact absurd hr (Nat.not_lt.2 above)
  obtain ⟨knows, closed⟩ := another_knows (k := s.next) h₁.knows h₁.closed new has
  have under := under_agree h₁.under hw₁ hA₂ rfl (fun _ => rfl) (fun _ => rfl)
  have last : G.val (.sym s.next) = u.val := G.val_sym_unknown (ite_eq_left rfl)
  have shape_ (r : Nat) : (s.back shape a pc L dst dd fs).K.shape r = if r = s.next then some shape else s.K.shape r := rfl
  refine ⟨G, ?_, fun r hr => same r hr⟩
  exact {
    knows := knows
    closed := closed
    both := rfl
    unsaid := h₁.unsaid
    secret := h₁.secret
    low := ⟨h₁.low.low, h₁.low.high⟩
    stays := h₁.stays
    under := by
      refine ⟨?_, under.context, under.agent, under.store, trivial⟩
      have tail : fs.map F.frame = fs.map G.frame := (List.cons.inj (frames₁.trans (hA₂.frames inFrames))).2
      have L_ : F.locals L = G.locals L := by
        have := (List.cons.inj (frames₁.trans (hA₂.frames inFrames))).1
        simpa only [Filling.frame, Frame.alg.injEq, true_and, and_true] using this
      show _ :: _ = (Frame.alg a pc (setLocal L dd (.completion n%"normal" (.sym s.next) (.enum n%"empty"))) dst :: fs).map G.frame
      rw [List.map_cons, ← tail, L_]
      have := G.setLocal_locals L dd (.completion n%"normal" (.sym s.next) (.enum n%"empty"))
      refine congrArg (· :: fs.map F.frame) ?_
      show Frame.alg a pc _ dst = Frame.alg a pc (G.locals _) dst
      rw [← this, show G.val (.completion n%"normal" (.sym s.next) (.enum n%"empty")) = .completion n%"normal" u.val (.enum n%"empty") by simp only [Filling.val]; rw [← last]; simp only [Filling.val]]
      rfl
    ground := by
      refine ⟨h₁.ground.addr, fun r hr => ?_, fun r hr => (by cases hr), h₁.ground.unsaid, h₁.ground.secret⟩
      have lt : r < W.ground.store.size := hr.resolve_left (by exact Bool.noConfusion)
      refine (h₁.ground.sym r (.inr lt)).trans (val fun e => ?_)
      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le lt size) (Nat.le_trans (h.low.size h.under.store) above)) (by rw [e]; exact Nat.lt_irrefl _)
    stands := fun i e' he => by
      rcases getElem?_either he with old | ⟨j, rfl, new'⟩
      · have lt : i < env.length := (List.getElem?_eq_some_iff.1 old).1
        have ne : unknownsFrom + i ≠ s.next := by rw [h.next]; omega
        obtain ⟨hs, hm⟩ := h₁.stands i e' old
        refine ⟨fun hk => ?_, hm⟩
        rw [shape_, ite_eq_right ne] at hk
        rw [← val ne]; exact hs hk
      · cases j with
        | succ j => cases new'
        | zero =>
          cases new'
          rw [Nat.add_zero, ← h.next]
          refine ⟨fun _ => by rw [last]; exact stands, fun hk => ?_⟩
          exact absurd (h.marks _ hk).2 (Nat.lt_irrefl _)
    next := by show s.next + 1 = _; rw [h.next, List.length_append]; rfl
    known := fun r hr => by
      rw [shape_] at hr
      split at hr
      · next e => rw [e]; exact ⟨by rw [h.next]; exact Nat.le_add_right _ _, Nat.lt_succ_self _⟩
      · have := h.known r hr; exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
    marks := fun r hr => by have := h.marks r hr; exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
    solid := h₁.solid
    apart := h₁.apart
    bare := h₁.bare }

/-! ## The forms of what a piece gets -/

theorem buildEach_stands {O : Protos} {m : Nat} (hO : O.object < m) : ∀ (fs : List Form) {n k : Nat} {ws : List Lang} {ds parts : List Data}, fs.all (·.isClosed m) = true → ws.length = ds.length →
    (∀ (i : Nat) (w : Lang) (d : Data), ws[i]? = some w → ds[i]? = some d → Stands B O Φ w.val d) → allParts fs ds = some parts →
    Fits B O Φ m n k ((buildEach O n k fs).flatMap (·.cells)) ((buildEach O n k fs).flatMap (·.shapes)) parts fun G => ws = ((buildEach O n k fs).map (·.val)).map G.lang
  | [], n, k, ws, ds, parts, _, size, _, hp => by
    cases ds with
    | cons => cases hp
    | nil => cases ws with
      | cons => cases size
      | nil => cases hp; exact .known fun _ _ => rfl
  | f :: fs, n, k, ws, ds, parts, hc, size, each, hp => by
    obtain ⟨hf, hs⟩ := Bool.and_eq_true_iff.1 hc
    cases ds with
    | nil => cases hp
    | cons d ds => cases ws with
      | nil => cases size
      | cons w ws =>
        unfold allParts at hp
        split at hp
        case h_2 => cases hp
        next a b ha hb =>
        cases hp
        have first := build_stands hO f (n := n) (k := k) hf (each 0 w d rfl rfl) ha
        have rest := buildEach_stands hO fs (n := n + (f.build O n k).cells.length) (k := k + (f.build O n k).shapes.length) hs (Nat.succ.inj size) (fun i w d hw hd => each (i + 1) w d hw hd) hb
        exact (first.append rest).imp fun G h => by
          show w :: ws = G.lang (f.build O n k).val :: _
          rw [h.1, h.2]

theorem later_inj {n l a b : Nat} (ha : ¬ a < n) (hb : ¬ b < n) (la : l ≤ a - n) (lb : l ≤ b - n) (e : a - n - l = b - n - l) : a = b := by omega

/-- The filling where what a piece gets has some forms: the cells of these are at `to`, in the data, and some of them can be one. -/
def parted (F : Filling sorts) (n size : Nat) (to : List Ref) (us : List Lang) (old : ∀ r : Nat, r < n → (F.addr r : Nat) < size) (lone : ∀ r, F.shared r = false)
    (apart : ∀ t ∈ to, (t : Nat) < size ∧ ∀ r : Nat, r < n → F.addr r ≠ t) : Filling sorts where
  addr r := moreAddr F.addr n size to r
  shared r := (atFrom n to r).isSome
  addr_inj {a b} e := by
    have place (r : Nat) (hr : ¬ r < n) : (∃ t, atFrom n to r = some t ∧ moreAddr F.addr n size to r = t ∧ t ∈ to) ∨ (to.length ≤ r - n ∧ moreAddr F.addr n size to r = size + (r - n - to.length)) := by
      unfold moreAddr atFrom
      rw [ite_eq_right hr, ite_eq_left (Nat.le_of_not_lt hr)]
      cases ht : to[r - n]? with
      | some t => exact .inl ⟨t, rfl, rfl, List.mem_of_getElem? ht⟩
      | none => exact .inr ⟨List.getElem?_eq_none_iff.1 ht, rfl⟩
    have below (r : Nat) (hr : r < n) : moreAddr F.addr n size to r = F.addr r := ite_eq_left hr
    have e : moreAddr F.addr n size to a = moreAddr F.addr n size to b := e
    by_cases ha : (a : Nat) < n <;> by_cases hb : (b : Nat) < n
    · rw [below a ha, below b hb] at e; exact .inl (F.addr_alone (lone b) e)
    · rw [below a ha] at e
      rcases place b hb with ⟨t, _, e', hm⟩ | ⟨_, e'⟩
      · exact absurd (e.trans e') ((apart t hm).2 a ha)
      · exact absurd (old a ha) (Nat.not_lt.2 (by rw [e.trans e']; exact Nat.le_add_right _ _))
    · rw [below b hb] at e
      rcases place a ha with ⟨t, _, e', hm⟩ | ⟨_, e'⟩
      · exact absurd (e.symm.trans e') ((apart t hm).2 b hb)
      · exact absurd (old b hb) (Nat.not_lt.2 (by rw [e.symm.trans e']; exact Nat.le_add_right _ _))
    · rcases place a ha with ⟨t, hta, e₁, hm⟩ | ⟨la, e₁⟩ <;> rcases place b hb with ⟨u, hub, e₂, hm'⟩ | ⟨lb, e₂⟩
      · exact .inr ⟨by rw [hta]; rfl, by rw [hub]; rfl⟩
      · exact absurd (apart t hm).1 (Nat.not_lt.2 (by rw [e₁.symm.trans (e.trans e₂)]; exact Nat.le_add_right _ _))
      · exact absurd (apart u hm').1 (Nat.not_lt.2 (by rw [e₂.symm.trans (e.symm.trans e₁)]; exact Nat.le_add_right _ _))
      · have same : size + ((a : Nat) - n - to.length) = size + ((b : Nat) - n - to.length) := e₁.symm.trans (e.trans e₂)
        exact .inl (later_inj ha hb la lb (Nat.add_left_cancel same))
  stays r := Nat.blt r (n + to.length)
  unknown r := atFrom unknownsFrom us r
  marks := F.marks

/-- spec 031 DEC-5: where a piece begins with things that have some forms, the run with unknowns for these forms is at the same place. -/
theorem At.split {q : Piece} {ds parts : List Data} (h : At W B Φ d.store (storeOf W q).size (q.sit W) ds F d) (hw : Whole W.agent (q.sit W)) (object : W.protos.object < W.ground.store.size)
    (heap : ∀ t c, Φ t = some c → d.store.cell? t = some c) {fs : List Form} (closed : fs.all (·.isClosed W.ground.store.size) = true) (hp : allParts fs ds = some parts) :
    ∃ G : Filling sorts, At W B Φ d.store (q.sitWith W fs).store.size (q.sitWith W fs) parts G d := by
  let m := W.ground.store.size
  let n := (storeOf W q).size
  let size := Store.size d.store
  have nEq : n = m + q.cells.length := storeOf_size q
  have le : m ≤ n := by rw [nEq]; exact Nat.le_add_right _ _
  have nU : n ≤ unknownsFrom := hw.size
  have lone (r : Ref) : F.shared r = false := h.knows.alone (by
    show (Nat.ble n r && Nat.blt r n) = false
    cases h₁ : Nat.ble n r with
    | false => rfl
    | true => rw [Nat.ble_eq] at h₁; rw [Bool.true_and, ← Bool.not_eq_true, Nat.blt_eq]; omega)
  have shapes (r : Nat) : (q.sit W).K.shape r = atFrom unknownsFrom (List.replicate q.vars Shape.any) r := rfl
  have unknown_low (r : Nat) (hr : r < unknownsFrom) : F.unknown r = none := h.knows.known r (by rw [shapes, atFrom_below hr])
  have dsLen : ds.length = q.vars := by
    have : unknownsFrom + q.vars = unknownsFrom + ds.length := h.next
    omega
  -- the values that the piece gets
  have valued (i : Nat) (hi : i < ds.length) : ∃ w : Lang, F.unknown (unknownsFrom + i) = some w ∧ Stands B W.protos Φ w.val ds[i] := by
    have known : ((q.sit W).K.shape (unknownsFrom + i)).isSome = true := by
      rw [shapes, atFrom_add, List.getElem?_replicate, ite_eq_left (by omega)]; rfl
    obtain ⟨w, hw'⟩ := Option.ne_none_iff_exists'.1 (h.knows.unknown_ne _ known)
    have := (h.stands i ds[i] (List.getElem?_eq_getElem hi)).1 known
    rw [F.val_sym_unknown hw'] at this
    exact ⟨w, hw', this⟩
  let ws : List Lang := (List.range ds.length).map fun i => (F.unknown (unknownsFrom + i)).getD ⟨.undefined, rfl⟩
  have wsLen : ws.length = ds.length := by rw [List.length_map, List.length_range]
  have wsAt (i : Nat) (hi : i < ds.length) : ∃ w, ws[i]? = some w ∧ F.unknown (unknownsFrom + i) = some w ∧ Stands B W.protos Φ w.val ds[i] := by
    obtain ⟨w, hu, hs⟩ := valued i hi
    refine ⟨w, ?_, hu, hs⟩
    rw [List.getElem?_map, List.getElem?_range hi]
    exact congrArg some (show (F.unknown (unknownsFrom + i)).getD _ = w by rw [hu]; rfl)
  obtain ⟨to, us, toLen, usLen, partsLen, there, stands, has, puts⟩ := buildEach_stands (B := B) (Φ := Φ) (O := W.protos) object fs (n := m + q.cells.length) (k := unknownsFrom) closed wsLen (fun i w e hw' he => by
    have hi := (List.getElem?_eq_some_iff.1 he).1
    obtain ⟨w', hw₁, _, hs⟩ := wsAt i hi
    rw [hw₁] at hw'; cases hw'
    rw [show e = ds[i] from ((List.getElem?_eq_some_iff.1 he).2).symm]; exact hs) hp
  have apart : ∀ t ∈ to, (t : Nat) < size ∧ ∀ r : Nat, r < n → F.addr r ≠ t := fun t ht => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (there t ht)
    refine ⟨Nat.lt_of_not_le fun le => ?_, fun r _ e => ?_⟩
    · have := heap t c hc; rw [show Store.cell? d.store t = none from Memory.get?_none _ le] at this; cases this
    · have := h.apart r (lone r); rw [e, hc] at this; cases this
  let bs := buildEach W.protos (m + q.cells.length) unknownsFrom fs
  let T := given (bs.map (·.val))
  let G := parted F n size to us h.low.low lone apart
  have addr (r : Nat) (hr : r < n) : G.addr r = F.addr r := ite_eq_left hr
  have unk (r : Nat) : G.unknown r = atFrom unknownsFrom us r := rfl
  have ground : Agree (Knowledge.nothing (S := sorts)) m B G := by
    refine ⟨fun r hr => (h.ground.addr r hr).trans (addr r (Nat.lt_of_lt_of_le hr le)).symm, fun r hr => ?_, fun r hr => (by cases hr),
      fun r t ht => (by have := h.ground.unsaid r t ht; rw [h.unsaid] at this; cases this), fun r hr => (by have := h.ground.secret r hr; rw [h.secret] at this; cases this)⟩
    have lt : r < m := hr.resolve_left (by exact Bool.noConfusion)
    have low : r < unknownsFrom := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le lt le) nU
    rw [h.ground.sym r (.inr lt), F.val_sym (unknown_low r low), G.val_sym (r := r) (by rw [unk, atFrom_below low]), addr r (Nat.lt_of_lt_of_le lt le)]
  obtain ⟨vals, cells⟩ := puts G ⟨ground, fun i r hr => by
      show moreAddr F.addr n size to (m + q.cells.length + i) = r
      unfold moreAddr
      rw [← nEq, ite_eq_right (by omega), Nat.add_sub_cancel_left, hr], fun i u hu => by rw [unk, atFrom_add, hu], fun _ _ => rfl, fun _ => rfl⟩
  have given_ (r : Nat) : T.unknown r = atFrom unknownsFrom (bs.map (·.val)) r := rfl
  have bsLen : bs.length = ds.length := by
    have := congrArg List.length vals
    rw [wsLen, List.length_map, List.length_map] at this; exact this.symm
  have hA : Agree (q.sit W).K n F (G.comp T) := by
    refine ⟨fun r hr => (addr r hr).symm, fun r hr => ?_, fun _ _ => rfl, fun r t ht => (by rw [h.unsaid] at ht; cases ht), fun r hr => (by rw [h.secret] at hr; cases hr)⟩
    rw [Filling.comp_sym]
    cases hT : T.unknown r with
    | some v =>
      obtain ⟨i, rfl, hi⟩ := atFrom_some hT
      have lt : i < ds.length := by have := (List.getElem?_eq_some_iff.1 hi).1; rw [List.length_map, bsLen] at this; exact this
      obtain ⟨w, hw₁, hu, _⟩ := wsAt i lt
      rw [T.val_sym_unknown hT, F.val_sym_unknown hu]
      rw [vals, List.getElem?_map, hi] at hw₁
      exact (congrArg (·.val) (Option.some.inj hw₁)).symm
    | none =>
      have lt : r < n := by
        rcases hr with hr | hr
        · rw [shapes, atFrom_none (ys := List.replicate q.vars Shape.any) (by rw [List.length_replicate, List.length_map, bsLen, dsLen]) hT] at hr; cases hr
        · exact hr
      have low : r < unknownsFrom := Nat.lt_of_lt_of_le lt nU
      rw [T.val_sym hT, F.val_sym (unknown_low r low)]
      show _ = G.val (.sym r)
      rw [G.val_sym (r := r) (by rw [unk, atFrom_below low]), addr r lt]
  let data := bs.flatMap (·.cells)
  have size_ : (q.sitWith W fs).store.size = n + to.length := by
    show (grown (grown W.ground.store (q.cells.map (cellWith T))) data).size = _
    rw [grown_size, grown_size, List.length_map, nEq, toLen]
  have next (k : Nat) : G.addr ((q.sitWith W fs).store.size + k) = size + k := by
    rw [size_]
    show moreAddr F.addr n size to (n + to.length + k) = _
    unfold moreAddr
    rw [ite_eq_right (by omega), show n + to.length + k - n = to.length + k by omega, List.getElem?_eq_none (by omega)]
    show size + (to.length + k - to.length) = _
    omega
  have sh (r : Nat) : G.shared r = (atFrom n to r).isSome := rfl
  have fixed (r : Nat) : G.fixed r = true ↔ r < n + to.length := by
    show ((atFrom n to r).isSome || Nat.blt r (n + to.length)) = true ↔ _
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
        obtain ⟨i, rfl, hi⟩ := atFrom_some ht
        have := (List.getElem?_eq_some_iff.1 hi).1; omega
      · exact Nat.blt_eq.mp h
    · intro h; rw [Nat.blt_eq.mpr h, Bool.or_true]
  have filled : Filled G (q.sitWith W fs).store d.store := by
    refine ⟨next, fun k => ?_, fun (r : Nat) => ?_⟩
    · rw [← Bool.not_eq_true, fixed, size_]; omega
    have cell : (q.sitWith W fs).store.cell? r = if r < m + q.cells.length then (if r < m then W.ground.store.cell? r else (q.cells.map (cellWith T))[r - m]?) else data[r - (m + q.cells.length)]? := by
      show (grown (grown W.ground.store (q.cells.map (cellWith T))) data).cell? r = _
      rw [grown_cell, grown_cell, grown_size, List.length_map]
    have old : (storeOf W q).cell? r = if r < m then W.ground.store.cell? r else q.cells[r - m]? := grown_cell _ _ r
    have there := h.under.store.filled.cells r
    have there : AtFilled F r ((storeOf W q).cell? r) (Store.cell? d.store (F.addr r)) := there
    rw [old] at there
    rw [cell]
    by_cases hr : r < n
    · rw [ite_eq_left (by omega), addr r hr]
      by_cases hg : r < m
      · rw [ite_eq_left hg] at there ⊢
        revert there
        cases hσ : W.ground.store.cell? r with
        | none => intro there; cases hd : Store.cell? d.store (F.addr r) <;> rw [hd] at there <;> cases there; exact .none
        | some c =>
          intro there
          cases hd : Store.cell? d.store (F.addr r) <;> rw [hd] at there <;> cases there
          next there =>
          have both : Agree (Knowledge.nothing (S := sorts)) m F G := ⟨fun r hr => (addr r (Nat.lt_of_lt_of_le hr le)).symm,
            fun r hr => (h.ground.sym r hr).symm.trans (ground.sym r hr), fun r hr => (by cases hr), fun r t ht => (by rw [h.unsaid] at ht; cases ht), fun r hr => (by rw [h.secret] at hr; cases hr)⟩
          refine .some (there.agree both (fun p hp => ?_) (withinStore_spec W.ground.closed hσ))
          have inside_ := withinStore_spec W.ground.closed hσ
          simp only [withinCell, Bool.and_eq_true] at inside_
          have key := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 inside_.1.1.2 p hp)).1
          cases hk : p.1 with
          | str => rfl
          | sym t =>
            rw [hk] at key
            have lt : (t : Nat) < m := Nat.blt_eq.mp key
            show G.shared t = false
            rw [sh, atFrom_below (Nat.lt_of_lt_of_le lt le)]; rfl
      · rw [ite_eq_right hg] at there ⊢
        rw [List.getElem?_map]
        revert there
        cases hσ : q.cells[r - m]? with
        | none => intro there; cases hd : Store.cell? d.store (F.addr r) <;> rw [hd] at there <;> cases there; exact .none
        | some c =>
          intro there
          cases hd : Store.cell? d.store (F.addr r) <;> rw [hd] at there <;> cases there
          next there =>
          have inside_ : withinCell (q.sit W).K n c = true := withinStore_spec hw.store (r := r) (by show (storeOf W q).cell? r = _; rw [old, ite_eq_right hg]; exact hσ)
          refine .some (cellWith_filled there hA inside_ h.unsaid h.secret (fun _ _ => rfl) (fun _ => rfl) (fun r' => ?_) fun r' _ => rfl)
          rcases Nat.lt_or_ge r' n with lt | ge
          · exact .inl (by rw [sh, atFrom_below lt]; rfl)
          · exact .inr ge
    · rw [ite_eq_right (by omega), show r - (m + q.cells.length) = r - n by rw [nEq]]
      obtain ⟨j, rfl⟩ : ∃ j, r = n + j := ⟨r - n, by omega⟩
      rw [Nat.add_sub_cancel_left]
      cases hj : data[j]? with
      | some c =>
        obtain ⟨t, e, ht, he, hf⟩ := cells j c hj
        have a : G.addr (n + j) = t := by
          show moreAddr F.addr n size to (n + j) = t
          unfold moreAddr
          rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ht]
        rw [a, heap t e he]
        rw [nEq]; exact .some hf
      | none =>
        have := List.getElem?_eq_none_iff.1 hj
        have dataLen : data.length = to.length := toLen.symm
        obtain ⟨k, rfl⟩ : ∃ k, j = to.length + k := ⟨j - to.length, by omega⟩
        rw [show n + (to.length + k) = (q.sitWith W fs).store.size + k by rw [size_]; omega, next, show Store.cell? d.store (size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _)]
        exact .none
  let shapes' := bs.flatMap (·.shapes)
  have K_ : (q.sitWith W fs).K = knownAt shapes' n (n + to.length) := by
    show knownAt shapes' (m + q.cells.length) (q.sitWith W fs).store.size = _
    rw [size_, nEq]
  have known_ (r : Nat) : (q.sitWith W fs).K.shape r = atFrom unknownsFrom shapes' r := rfl
  refine ⟨G, ?_⟩
  exact {
    knows := {
      known := fun r hr => by rw [unk]; exact atFrom_none usLen.symm hr
      has := fun r s' hr => by
        rw [known_] at hr
        obtain ⟨i, rfl, hi⟩ := atFrom_some hr
        have lt := (List.getElem?_eq_some_iff.1 hi).1
        have lt : i < us.length := by rw [usLen]; exact lt
        have hu : us[i]? = some us[i] := List.getElem?_eq_getElem lt
        exact ⟨us[i], by rw [unk, atFrom_add]; exact hu, shape_any (has i s' us[i] hi hu)⟩
      made := fun _ _ _ _ hm => by cases hm
      shared := fun r hr => by
        rw [sh] at hr
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hr
        obtain ⟨i, rfl, hi⟩ := atFrom_some ht
        have := (List.getElem?_eq_some_iff.1 hi).1
        rw [K_]
        show (Nat.ble n (n + i) && Nat.blt (n + i) (n + to.length)) = true
        rw [Nat.ble_eq.mpr (Nat.le_add_right _ _), Nat.blt_eq.mpr (Nat.add_lt_add_left this _)]; rfl
      stays := fun r hr => by
        have hr : Nat.blt r (n + to.length) = true := hr
        rw [K_]
        show (_ || Nat.blt r (n + to.length)) = true
        rw [hr, Bool.or_true] }
    closed := knownAt_closed _ _ _
    both := rfl
    unsaid := fun _ _ => rfl
    secret := fun _ => rfl
    low := filled.low
    stays := fun r hr => (fixed r).2 (by rw [← size_]; exact hr)
    under := by
      refine ⟨?_, ?_, ?_, filled.inside, trivial⟩
      · refine (h.under.frames.trans (hA.frames hw.frames)).trans ?_
        show q.frames.map (G.comp T).frame = (q.frames.map T.frame).map G.frame
        rw [List.map_map]; exact List.map_congr_left fun f _ => Filling.comp_frame G T f
      · exact h.under.context.trans (context_agree hA hw.context)
      · exact h.under.agent.trans (hA.addr _ hw.agent)
    ground := ground
    stands := fun i e he => by
      have lt := (List.getElem?_eq_some_iff.1 he).1
      have lt : i < us.length := by rw [usLen, ← partsLen]; exact lt
      have hu : us[i]? = some us[i] := List.getElem?_eq_getElem lt
      refine ⟨fun _ => ?_, fun hk => by cases hk⟩
      rw [G.val_sym_unknown (w := us[i]) (by rw [unk, atFrom_add]; exact hu)]
      exact stands i us[i] e hu he
    next := by show unknownsFrom + shapes'.length = _; rw [partsLen]
    known := fun r hr => by
      rw [known_] at hr
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hr
      obtain ⟨i, rfl, hi⟩ := atFrom_some hx
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 hi).1 _⟩
    marks := fun r hr => by cases hr
    bare := h.bare
    solid := fun r hr => by rw [sh, atFrom_below (Nat.lt_of_lt_of_le hr le)]; rfl
    apart := fun r hr => by
      rcases Nat.lt_or_ge r n with lt | ge
      · rw [addr r lt]; exact h.apart r (lone r)
      · have beyond : n + to.length ≤ r := by
          refine Nat.le_of_not_lt fun lt => ?_
          have := (fixed r).2 lt
          rw [sh] at hr
          unfold atFrom at hr
          rw [ite_eq_left ge, List.getElem?_eq_getElem (by omega)] at hr
          cases hr
        cases hΦ : Φ (G.addr r) with
        | none => rfl
        | some c =>
          have := heap _ c hΦ
          rw [show Store.cell? d.store (G.addr r) = none from Memory.get?_none _ (filled.low.high r (by rw [size_]; exact beyond))] at this; cases this }

/-! ## The theorem -/

theorem noneOf_onto {M : Model} {G : Filling M.toSorts} {as : List AlgId} {to : Nat} {below : List (Frame M.toSorts)} (hB : noneOf as below = true) :
    ∀ {fs : List (Frame M.toSorts)}, noneOf as fs = true → noneOf as (onto to below (fs.map G.frame)) = true
  | [], _ => hB
  | .alg a pc L d :: fs, h => by
    unfold noneOf at h ⊢
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
    exact Bool.and_eq_true_iff.2 ⟨h₁, noneOf_onto hB (fs := fs) h₂⟩
  | .resumed c d :: fs, h => by
    unfold noneOf at h ⊢
    exact noneOf_onto hB (fs := fs) (Bool.and_eq_true_iff.1 h).2

theorem caught_iff {M : Model} {P : Machine.Program} {below : List (Frame M.toSorts)} : quietAbout P below .caught = true ↔ ∀ f ∈ below, ∀ r, aliasOf P n%"catchEnv" f ≠ .record r := by
  show below.all _ = true ↔ _
  rw [List.all_eq_true]
  refine forall_congr' fun f => forall_congr' fun _ => ?_
  cases aliasOf P n%"catchEnv" f <;> simp

theorem mem_butInto {M : Model} {fs gs : List (Frame M.toSorts)} (h : ButInto fs gs) {g : Frame M.toSorts} (hg : g ∈ gs) : ∃ f ∈ fs, ∃ d, g = into d f := by
  induction h with
  | nil => cases hg
  | cons d _ ih =>
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨_, List.mem_cons_self, d, rfl⟩
    · obtain ⟨f, hm, d, e⟩ := ih hg; exact ⟨f, List.mem_cons_of_mem _ hm, d, e⟩

theorem caught_onto {M : Model} {P : Machine.Program} {G : Filling M.toSorts} {to : Nat} {below : List (Frame M.toSorts)} (h : ∀ f ∈ below, ∀ r, aliasOf P n%"catchEnv" f ≠ .record r)
    {fs : List (Frame M.toSorts)} (h' : ∀ f ∈ fs, (∀ r, aliasOf P n%"catchEnv" f ≠ .record r) ∧ ∀ x, aliasOf P n%"catchEnv" f ≠ .real x) :
    ∀ f ∈ onto to below (fs.map G.frame), ∀ r, aliasOf P n%"catchEnv" f ≠ .record r := by
  intro g hg r
  obtain ⟨gs, into_, e⟩ := onto_eq to below (fs.map G.frame)
  rw [e] at hg
  rcases List.mem_append.1 hg with hg | hg
  case inr => exact h g hg r
  obtain ⟨g', hm, d, rfl⟩ := mem_butInto into_ hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hm
  obtain ⟨h₁, h₂⟩ := h' g₀ hg₀
  rw [aliasOf_into, aliasOf_frame]
  revert h₁ h₂
  cases aliasOf P n%"catchEnv" g₀ with
  | record r' => exact fun h => absurd rfl (h r')
  | real x => exact fun _ h => absurd rfl (h x)
  | sym r' =>
    intro _ _
    simp only [Filling.val]
    cases G.unknown r' with
    | none => exact nofun
    | some w =>
      obtain ⟨w, hw⟩ := w
      cases w <;> first | exact nofun | cases hw
  | _ => exact fun _ _ => nofun

/-- What is below a call in a piece makes no difference to it, in the real run either. -/
theorem quiet_onto {P : Machine.Program} {G : Filling sorts} {to : Nat} {below : List (Frame sorts)} (hB : quiet (M := withAnswers p answers) P below = true) {f : Frame sorts} {fs : List (Frame sorts)}
    (h : isQuiet (p := p) (answers := answers) P (f :: fs) = true) : quiet (M := withAnswers p answers) P (onto (M := withAnswers p answers) to below ((f :: fs).map G.frame)) = true := by
  obtain ⟨h, real⟩ := Bool.and_eq_true_iff.1 h
  have at_ (q : Asked) (hq : q ∈ [Asked.operator, .strictEval, .directEval, .json, .joined, .sorted, .copied, .caught]) : quietAbout (M := withAnswers p answers) P (f :: fs) q = true ∧
      quietAbout (M := withAnswers p answers) P below q = true := ⟨List.all_eq_true.1 h q hq, List.all_eq_true.1 hB q hq⟩
  refine List.all_eq_true.2 fun q hq => ?_
  obtain ⟨h₁, h₂⟩ := at_ q hq
  cases q with
  | operator =>
    have h₁ : noneOf (M := withAnswers p answers) [n%"ApplyStringOrNumericBinaryOperator"] ((f :: fs).take 1) = true := h₁
    show noneOf (M := withAnswers p answers) [n%"ApplyStringOrNumericBinaryOperator"] ((onto (M := withAnswers p answers) to below ((f :: fs).map G.frame)).take 1) = true
    cases f <;> exact h₁
  | caught =>
    refine caught_iff.2 (caught_onto (M := withAnswers p answers) (G := G) (caught_iff.1 h₂) fun g hg => ⟨caught_iff.1 h₁ g hg, fun x e => ?_⟩)
    have := List.all_eq_true.1 real g hg
    rw [e] at this; cases this
  | node => rfl
  | garbage => cases hq <;> rename_i h <;> repeat (first | cases h | (rename_i h; cases h))
  | _ => exact noneOf_onto (M := withAnswers p answers) h₂ h₁

/-- spec 031 DEC-4: what is said of a piece that gives `r` for the data `ds`, with room for so many contexts. Take any real run that is at the place where the piece begins, with any activations
below that make no difference, and any contexts for which there is room. It comes to the end of the piece, and returns a value that stands for `r`. All that was in the store is as it was. -/
def Gives (W : World p answers) (B : Filling sorts) (Φ : Heap) (q : Piece) (room : Nat) (ds : List Data) (r : Data) : Prop :=
  ∀ {F : Filling sorts} {d : Config (withAnswers p answers) nobody}, At W B Φ d.store (storeOf W q).size (q.sit W) ds F d → (∀ t c, Φ t = some c → Store.cell? d.store t = some c) →
    ∀ (H : HostOps (withAnswers p answers)) (to : Nat) (a : AlgId) (pc : Nat) (L : Locals (withAnswers p answers)) (dst : Nat) (below : List (Frame sorts)) (more : List Ref),
      quiet (M := withAnswers p answers) W.P (.alg a pc L dst :: below) = true → room + more.length < (withAnswers p answers).limits.callDepth →
      ∃ (u : Lang) (τ : Store) (k : Nat), Grows d.store τ ∧ Stands B W.protos Φ u.val r ∧ q.gives.Has (M := withAnswers p answers) u.val ∧
        ∀ (h : H.State) (m j : Nat) (cs : List H.Choice), Machine.run (k + j) W.P H (d.within H h m to (.alg a pc L dst :: below) more) cs =
          Machine.run j W.P H ⟨.alg a pc (setLocal L to (.completion n%"normal" u.val (.enum n%"empty"))) dst :: below, d.context ++ more, d.agent, τ, h, m + k⟩ cs

theorem onto_nil_append {M : Model} (to : Nat) (below : List (Frame M.toSorts)) : ∀ fs : List (Frame M.toSorts), onto to [] fs ++ below = onto to below fs
  | [] => rfl
  | .alg a pc L d :: fs | .resumed c d :: fs => by
    have := onto_nil_append to below fs
    simp only [onto, List.cons_append, this]

/-- The activations of a call on those of its caller, with what is below the caller. -/
theorem onto_call {M : Model} (to dd : Nat) (below own rest : List (Frame M.toSorts)) (a : AlgId) (pc : Nat) (L : Array (Val M.toSorts)) (d : Nat) :
    onto to below (onto dd [] own ++ .alg a pc L d :: rest) = onto dd (.alg a pc L (toward to rest d) :: onto to below rest) own := by
  rw [onto_append]; exact onto_nil_append dd _ _

/-- What is known of the value that a piece gives back is so. -/
theorem isShaped_sound {K : Knowledge sorts} (hF : Filling.Knows (M := withAnswers p answers) F K) {sh : Shape} {v : Val sorts} (h : isShaped (p := p) (answers := answers) K sh v = true) :
    sh.Has (M := withAnswers p answers) (F.val v) := by
  unfold isShaped at h
  split at h
  · next s' hs => exact (shapeOf_has hF hs).le h
  · split at h
    · exact .any _ (F.lang ⟨v, h⟩).isLanguageValue
    · cases h

section
variable {ps : List Piece} {call : Nat → Nat → List Data → Option Data}

/-- The same for the rest of a piece, from some place of its plan on, when it is so of the pieces that it calls. -/
theorem plan_right [AnswersFilled answers] [AnswersGrow answers] (hss : ∀ s ∈ W.ss, s.Right W.P) (plain : IsPlain W.P) {q : Piece} (isLang : q.gives.isMarked = false)
    (agent : W.agent < W.ground.store.size) (size : W.ground.store.size ≤ n) (context : ∀ r ∈ q.context, (r : Nat) < n) (heap : ∀ t c, Φ t = some c → first.cell? t = some c)
    (ih : ∀ {i room ds r}, call i room ds = some r → ∀ {e}, ps[i]? = some e → Whole W.agent (e.sit W) ∧ Gives W B Φ e room ds r) {room : Nat} (high : q.height ≤ room) {r : Data}
    (H : HostOps (withAnswers p answers)) (to : Nat) (a : AlgId) (pc : Nat) (L : Locals (withAnswers p answers)) (dst : Nat) (below : List (Frame sorts)) (more : List Ref)
    (hq : quiet (M := withAnswers p answers) W.P (.alg a pc L dst :: below) = true) (deep : room + more.length < (withAnswers p answers).limits.callDepth) :
    ∀ (plan : Plan) {isFirst : Bool} {s : Sit} {env : List Data} {F : Filling sorts} {d : Config (withAnswers p answers) nobody}, check W ps q plan isFirst s = true → At W B Φ first n s env F d →
      Whole W.agent s → plan.run p answers call room env = some r →
      ∃ (u : Lang) (τ : Store) (k : Nat), Grows first τ ∧ Stands B W.protos Φ u.val r ∧ q.gives.Has (M := withAnswers p answers) u.val ∧
        ∀ (h : H.State) (m j : Nat) (cs : List H.Choice), Machine.run (k + j) W.P H (d.within H h m to (.alg a pc L dst :: below) more) cs =
          Machine.run j W.P H ⟨.alg a pc (setLocal L to (.completion n%"normal" u.val (.enum n%"empty"))) dst :: below, q.context.map F.addr ++ more, d.agent, τ, h, m + k⟩ cs
  | .nothing, _, _, _, _, _, _, _, _, hr => by cases hr
  | .term t rest, b, s, env, F, d, hc, h, hw, hr => by
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨ht, hk⟩, hs⟩, hc⟩ := hc
    simp only [Plan.run] at hr
    obtain ⟨w, hv⟩ := h.has_value ht hs
    rw [hv] at hr
    have next := h.also hw (Nat.le_trans size (h.low.size h.under.store)) ht (Nat.beq_eq.mp hk) hs hv
    exact plan_right hss plain isLang agent size context heap ih high H to a pc L dst below more hq deep rest (F := Filling.also (M := withAnswers p answers) F t) hc next (hw.less (also_less _ t) rfl rfl rfl) hr
  | .ask op args yes no, b, s, env, F, d, hc, h, hw, hr => by
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hk, hs⟩, hy⟩, hn⟩ := hc
    split at hk
    case h_2 => cases hk
    next ss hss' =>
    simp only [Plan.run] at hr
    split at hr
    · next hv => exact plan_right hss plain isLang agent size context heap ih high H to a pc L dst below more hq deep yes hy (h.assume hss' hs hv) (hw.less (assume_less _ op args true) rfl rfl rfl) hr
    · next hv => exact plan_right hss plain isLang agent size context heap ih high H to a pc L dst below more hq deep no hn (h.assume hss' hs hv) (hw.less (assume_less _ op args false) rfl rfl rfl) hr
    · cases hr
  | .give v, b, s, env, F, d, hc, h, hw, hr => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next u cx σ hx =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨rfl, rfl⟩, shaped⟩, known⟩ := hc
    have arrives := inside_right (Q := W.P) (H := H) (.refl W.P) plain hss h.closed to hq (show q.height + more.length < _ by omega) hx hw.store h.knows h.both h.low h.under
    obtain ⟨G, τ, k, moved, low, same, hK, hR, goes⟩ := arrives
    have here : At W B Φ first n { s with frames := [], context := q.context, store := σ } env G ⟨[], q.context.map G.addr, d.agent, τ, (), 0⟩ :=
      h.moved size (Nat.lt_of_lt_of_le agent size) heap (c := ⟨[], q.context, W.agent, σ, (), 0⟩) moved low same hK
        ⟨rfl, rfl, h.under.agent.trans (same _ (Nat.lt_of_lt_of_le agent size)).symm, hR, trivial⟩ rfl
    have has := isShaped_sound hK shaped
    refine ⟨⟨G.val v, has.isLanguageValue isLang⟩, τ, k, hR.grows low here.stays, here.data known hr, has, fun h m j cs => ?_⟩
    refine (goes h m j cs).trans ?_
    exact congrArg (fun c => Machine.run j W.P H c cs) (same_config (M := withAnswers p answers) rfl (congrArg (· ++ more) (List.map_congr_left fun r hr => same r (context r hr))) rfl _ _ _)
  | .call i args depth cells hidden rest, b, s, env, F, d, hc, h, hw, hr => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next c e hx he =>
    dsimp only at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨whole₁, le⟩, says_⟩, hc⟩ := hc
    split at hc
    case h_2 => cases hc
    next a₁ pc₁ L₁ dst₁ fs₁ hb =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨quiet₁, whole₂⟩, hc⟩ := hc
    simp only [Plan.run] at hr
    split at hr
    case h_2 => cases hr
    next ds hds =>
    split at hr
    case h_2 => cases hr
    next r₁ hr₁ =>
    have le := Nat.ble_eq.mp le
    have agent' : W.agent < n := Nat.lt_of_lt_of_le agent size
    let s₁ : Sit := { s with frames := c.frames, context := c.context, store := c.store }
    -- the run comes to the call
    have arrives := inside_right (Q := W.P) (H := H) (.refl W.P) plain hss h.closed to hq (show q.height + more.length < _ by omega) hx hw.store h.knows h.both h.low h.under
    obtain ⟨G, d', k, moved, low, same, hK, _, hu, ag, goes⟩ := arrives
    have h₁ : At W B Φ first n s₁ env G d' := h.moved size agent' heap moved low same hK hu ag
    have hw₁ : Whole W.agent s₁ := (whole_spec (s := s₁) hw.store (.refl _) whole₁).1
    have grows₁ : Grows first d'.store := h₁.under.store.grows low h₁.stays
    have heap₁ : ∀ t c, Φ t = some c → Store.cell? d'.store t = some c := fun t c ht => by
      have := heap t c ht
      rw [grows₁.same t (Nat.lt_of_not_le fun le => by rw [show first.cell? t = none from Memory.get?_none _ le] at this; cases this)]; exact this
    -- there the other piece begins
    obtain ⟨whole, gives⟩ := ih hr₁ he
    obtain ⟨F', atE, frames, ctx, rest_, deep₁⟩ := h₁.entered hw₁ agent (Nat.le_trans size (h₁.low.size h₁.under.store)) hb says_ hds whole
    let dd := returnsTo (M := withAnswers p answers) (c.frames.take e.frames.length) 0
    let below' : List (Frame sorts) := onto (M := withAnswers p answers) to (.alg a pc L dst :: below) (fs₁.map G.frame)
    let dst' := toward (M := withAnswers p answers) to (fs₁.map G.frame) dst₁
    let more' : List Ref := (c.context.drop e.context.length).map G.addr ++ more
    have quiet' : quiet (M := withAnswers p answers) W.P (.alg a₁ pc₁ (G.locals L₁) dst' :: below') = true := quiet_onto (G := G) (to := to) hq quiet₁
    have len : (c.context.drop e.context.length).length = depth := by
      rw [List.length_drop]; have : c.context.length = e.context.length + depth := deep₁; omega
    have room' : room - depth + more'.length < (withAnswers p answers).limits.callDepth := by
      have : c.context.length = e.context.length + depth := deep₁
      have l : more'.length = depth + more.length := by
        show ((c.context.drop e.context.length).map G.addr ++ more).length = _
        rw [List.length_append, List.length_map, len]
      omega
    obtain ⟨u₁, τ₁, k₁, growsE, standsE, hasE, goesE⟩ := gives (d := ⟨e.frames.map F'.frame, e.context.map F'.addr, d'.agent, d'.store, (), 0⟩) atE heap₁ H dd a₁ pc₁ (G.locals L₁) dst' below' more' quiet' room'
    let own : List (Frame sorts) := c.frames.take e.frames.length
    have split_ : c.frames = own ++ .alg a₁ pc₁ L₁ dst₁ :: fs₁ := by
      have rest_ : (.alg a₁ pc₁ L₁ dst₁ :: fs₁ : List (Frame sorts)) = c.frames.drop e.frames.length := rest_
      show c.frames = c.frames.take e.frames.length ++ _
      rw [rest_, List.take_append_drop]
    have same₁ (h : H.State) (m : Nat) : d'.within H h m to (.alg a pc L dst :: below) more =
        (⟨e.frames.map F'.frame, e.context.map F'.addr, d'.agent, d'.store, (), 0⟩ : Config (withAnswers p answers) nobody).within H h m dd (.alg a₁ pc₁ (G.locals L₁) dst' :: below') more' := by
      refine same_config (M := withAnswers p answers) ?_ ?_ rfl _ _ _
      · show onto (M := withAnswers p answers) to (.alg a pc L dst :: below) d'.frames = onto (M := withAnswers p answers) dd (.alg a₁ pc₁ (G.locals L₁) dst' :: below') (e.frames.map F'.frame)
        let low_ : List (Frame sorts) := onto (M := withAnswers p answers) dd [] (e.frames.map F'.frame)
        have real : d'.frames = low_ ++ .alg a₁ pc₁ (G.locals L₁) dst₁ :: fs₁.map G.frame := by
          have hu : d'.frames = c.frames.map G.frame := hu.frames
          have frames : own.map G.frame = low_ := frames
          rw [hu, split_, List.map_append, frames]; rfl
        exact (congrArg (onto (M := withAnswers p answers) to (.alg a pc L dst :: below)) real).trans (onto_call (M := withAnswers p answers) to dd _ _ _ _ _ _ _)
      · show d'.context ++ more = e.context.map F'.addr ++ ((c.context.drop e.context.length).map G.addr ++ more)
        have real : d'.context = c.context.map G.addr := hu.context
        rw [real, ← List.append_assoc]
        refine congrArg (· ++ more) ?_
        have ctx : (c.context.take e.context.length).map G.addr = e.context.map F'.addr := ctx
        rw [← ctx, ← List.map_append, List.take_append_drop]
    -- and behind it
    obtain ⟨G₂, h₂, same₂⟩ := h₁.back hw₁ size agent' heap growsE hasE standsE (dd := dd) split_
    have hw₂ := (whole_spec (s := s₁.back e.gives a₁ pc₁ L₁ dst₁ dd fs₁) hw₁.store (another_less s.K s.next e.gives) whole₂).1
    obtain ⟨u, τ, k₂, grows, stands, has, goes₂⟩ := plan_right hss plain isLang agent size context heap ih high H to a pc L dst below more hq deep rest (F := G₂) hc h₂ hw₂ hr
    refine ⟨u, τ, k + (k₁ + k₂), grows, stands, has, fun h m j cs => ?_⟩
    rw [show k + (k₁ + k₂) + j = k + (k₁ + (k₂ + j)) by omega]
    refine (goes h m _ cs).trans ?_
    rw [same₁]
    refine (goesE h (m + k) _ cs).trans ?_
    refine Eq.trans ?_ ((goes₂ h (m + k + k₁) j cs).trans ?_)
    · refine congrArg (fun c => Machine.run (k₂ + j) W.P H c cs) (same_config (M := withAnswers p answers) rfl ?_ rfl _ _ _)
      show e.context.map F'.addr ++ ((c.context.drop e.context.length).map G.addr ++ more) = d'.context ++ more
      have real : d'.context = c.context.map G.addr := hu.context
      have ctx : (c.context.take e.context.length).map G.addr = e.context.map F'.addr := ctx
      rw [real, ← List.append_assoc, ← ctx, ← List.map_append, List.take_append_drop]
    · rw [show m + k + k₁ + k₂ = m + (k + (k₁ + k₂)) by omega]
      refine congrArg (fun c => Machine.run j W.P H c cs) (same_config (M := withAnswers p answers) rfl (congrArg (· ++ more) (List.map_congr_left fun r hr => ?_)) ag _ _ _)
      exact (same₂ r (context r hr)).trans (same r (context r hr))

theorem firstOf_mem : ∀ {cases_ : List (List Form × Plan)} {ds env : List Data} {plan : Plan}, firstOf cases_ ds = some (env, plan) → ∃ fs, (fs, plan) ∈ cases_ ∧ allParts fs ds = some env
  | [], _, _, _, h => by cases h
  | (fs, plan') :: cases_, ds, env, plan, h => by
    unfold firstOf at h
    split at h
    · next parts hp => cases h; exact ⟨fs, List.mem_cons_self, hp⟩
    · obtain ⟨fs', hm, hp⟩ := firstOf_mem h; exact ⟨fs', List.mem_cons_of_mem _ hm, hp⟩

/-- spec 031 DEC-3, DEC-4: when the run with unknowns does what the plans say, then a piece gives in every real run what the small program gives for these data. What is known of other pieces
has to be so. -/
theorem pieces_right [AnswersFilled answers] [AnswersGrow answers] (hss : ∀ s ∈ W.ss, s.Right W.P) (plain : IsPlain W.P) (hps : ∀ q ∈ ps, checkPiece W ps q = true)
    {known : Nat → Nat → List Data → Option Data} (given : ∀ {i room : Nat} {ds : List Data} {r : Data}, known i room ds = some r → ∀ {q : Piece}, ps[i]? = some q → Gives W B Φ q room ds r) :
    ∀ {fuel i room : Nat} {ds : List Data} {r : Data}, run p answers known ps fuel i room ds = some r → ∀ {q : Piece}, ps[i]? = some q → Whole W.agent (q.sit W) ∧ Gives W B Φ q room ds r
  | 0, _, _, _, _, hr, _, _ => by cases hr
  | fuel + 1, i, room, ds, r, hr, q, hq => by
    have good := hps q (List.mem_of_getElem? hq)
    simp only [checkPiece, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at good
    obtain ⟨⟨⟨⟨isLang, object⟩, agent⟩, whole⟩, each⟩ := good
    have whole := (whole_spec W.ground.closed (Knowledge.nothing_less _) whole).1
    refine ⟨whole, ?_⟩
    unfold run at hr
    split at hr
    · next h => cases hr; exact given h hq
    rw [hq] at hr
    dsimp only at hr
    split at hr
    case h_2 => cases hr
    next env plan high found =>
    obtain ⟨fs, hm, hp⟩ := firstOf_mem found
    have here := List.all_eq_true.1 each _ hm
    simp only [Bool.and_eq_true] at here
    obtain ⟨⟨⟨_, closed⟩, whole'⟩, good⟩ := here
    obtain ⟨whole', size⟩ := whole_spec W.ground.closed (Knowledge.nothing_less _) whole'
    intro F d h heap H to a pc L dst below more quiet_ deep
    obtain ⟨G, h'⟩ := h.split whole object heap closed hp
    obtain ⟨u, τ, k, grows, stands, has, goes⟩ := plan_right hss plain isLang agent size (fun r hr => Nat.blt_eq.mp (List.all_eq_true.1 whole'.context r hr)) heap
      (fun hc => pieces_right hss plain hps given hc) (Nat.ble_eq.mp high) H to a pc L dst below more quiet_ deep plan good h' whole' hr
    refine ⟨u, τ, k, grows, stands, has, fun h m j cs => (goes h m j cs).trans ?_⟩
    have context : d.context = q.context.map G.addr := h'.under.context
    rw [context]

end

end

end Facts.Pieces
