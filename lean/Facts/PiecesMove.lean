import Facts.PiecesAt

/-!
# From one place of a piece to the next

The real run goes along with the one with unknowns: to the place after some steps, or to the end of the piece (`At.goes`).
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

section
variable {p : Profile} {answers : Answers} {W : World p answers} {B : Filling sorts} {q : Piece} {Own : Nat → Prop} {Φ : Heap} {first : Store} {n : Nat} {s : Sit} {env : List Data} {F : Filling sorts}
  {d : Config (withAnswers p answers) nobody}

/-- No cell of the data is at the address of one that can change. -/
theorem At.data_rest (h : At W B q Own first n Φ s env F d) {G : Filling sorts} (moved : F.Moved G) (low : Low d.store s.store.size G) (same : ∀ r : Nat, r < s.store.size → G.addr r = F.addr r) {t : Nat}
    {c : Cell} (ht : Φ t = some c) : ∀ r : Nat, G.fixed r = false → (G.addr r : Nat) ≠ t := fun r hr e => by
  have there := h.heap t c ht
  rcases Nat.lt_or_ge r s.store.size with lt | ge
  · rw [moved.fixed] at hr
    have := h.apart r (F.shared_of_fixed hr)
    rw [same r lt] at e
    rw [show Φ (F.addr r) = some c from e ▸ ht] at this; cases this
  · have big := low.high r ge
    rw [show Store.cell? d.store t = none from Memory.get?_none _ (by rw [← e]; exact big)] at there; cases there

/-- Where the run has come to, all is as it was, but for where the cells are that were made later. -/
theorem At.moved (h : At W B q Own first n Φ s env F d) (agent : W.agent < W.ground.store.size) {G : Filling sorts} {c d' : Config (withAnswers p answers) nobody} (moved : F.Moved G)
    (low : Low d.store s.store.size G) (same : ∀ r : Nat, r < s.store.size → G.addr r = F.addr r) (hK : Filling.Knows (M := withAnswers p answers) G s.K)
    (hu : Under (M := withAnswers p answers) G (FilledIn d.store G) (fun _ _ _ _ => True) c d') (ag : d'.agent = d.agent) (o : Option (Val sorts)) :
    At W B q Own first n Φ { s with frames := c.frames, context := c.context, store := c.store, over := o } env G d' := by
  have small (r : Nat) (hr : r < n) : G.addr r = F.addr r := same r (Nat.lt_of_lt_of_le hr h.size)
  have ground_ (r : Nat) (hr : r < W.ground.store.size) : G.addr r = F.addr r := small r (Nat.lt_of_lt_of_le hr h.above)
  have high (r : Nat) (hr : n ≤ r) (free : G.fixed r = false) : first.size ≤ (G.addr r : Nat) := by
    rcases Nat.lt_or_ge r s.store.size with lt | ge
    · rw [same r lt]; exact h.high r hr (by rw [← moved.fixed]; exact free)
    · exact Nat.le_trans h.bigger (low.high r ge)
  exact {
    knows := hK
    closed := h.closed
    both := moved.both.trans h.both
    unsaid := fun r t => by rw [moved.unsaid]; exact h.unsaid r t
    secret := fun r => by rw [moved.secret]; exact h.secret r
    under := ⟨hu.frames, hu.context, ag.trans (h.under.agent.trans (ground_ _ agent).symm), hu.store.filled, trivial⟩
    bigger := Nat.le_trans h.bigger hu.store.size
    rest := fun t ht no notOwn => by
      refine (hu.store.rest t (Nat.lt_of_lt_of_le ht h.bigger) fun r hr e => ?_).trans (h.rest t ht (fun r hr => ?_) notOwn)
      · rcases Nat.lt_or_ge r n with lt | ge
        · by_cases hm : r ∈ q.mine
          · exact no r hm e
          · rw [moved.fixed, h.stays r lt hm] at hr; cases hr
        · exact absurd ht (Nat.not_lt.2 (by rw [← e]; exact high r ge hr))
      · rw [← small r (h.within r hr)]; exact no r hr
    within := h.within
    low := fun r hr => by rw [small r hr]; exact h.low r hr
    high := high
    owned := fun r hr fixed => by
      rw [moved.fixed] at fixed
      rcases Nat.lt_or_ge r s.store.size with lt | ge
      · rw [same r lt]; exact h.owned r hr fixed
      · obtain ⟨k, rfl⟩ : ∃ k, r = s.store.size + k := ⟨r - s.store.size, by omega⟩
        rw [show F.fixed (s.store.size + k) = false from h.under.store.alone k] at fixed; cases fixed
    stays := fun r hr hm => by rw [moved.fixed]; exact h.stays r hr hm
    size := Nat.le_trans h.size (low.size hu.store)
    above := h.above
    ground := by
      refine ⟨fun r hr => (h.ground.addr r hr).trans (ground_ r hr).symm, fun r hr => ?_, fun r hr => (by cases hr), fun r t hr => by rw [moved.unsaid]; exact h.ground.unsaid r t hr,
        fun r hr => by rw [moved.secret]; exact h.ground.secret r hr⟩
      have lt : r < W.ground.store.size := hr.resolve_left (by exact Bool.noConfusion)
      rw [h.ground.sym r (.inr lt)]
      cases hv : F.unknown r with
      | some w => rw [F.val_sym_unknown hv, G.val_sym_unknown (w := w) (by rw [moved.unknown]; exact hv)]
      | none => rw [F.val_sym hv, G.val_sym (r := r) (by rw [moved.unknown]; exact hv), ground_ r lt]
    stands := fun i e he => by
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
          show (s.K.marks (unknownsFrom + i)).isKnown = true → _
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
    solid := fun r hr => by rw [moved.shared]; exact h.solid r hr
    heap := fun t c ht => by
      have there := h.heap t c ht
      have lt : t < Store.size d.store := Nat.lt_of_not_le fun le => by rw [show Store.cell? d.store t = none from Memory.get?_none _ le] at there; cases there
      rw [hu.store.rest t lt (h.data_rest moved low same ht)]; exact there
    apart := fun r hr => by
      rcases Nat.lt_or_ge r s.store.size with lt | ge
      · rw [same r lt]; exact h.apart r (by rw [← moved.shared]; exact hr)
      · cases hΦ : Φ (G.addr r) with
        | none => rfl
        | some c =>
          have := h.heap _ c hΦ
          rw [show Store.cell? d.store (G.addr r) = none from Memory.get?_none _ (low.high r ge)] at this; cases this
    bare := h.bare
    passes := h.passes
    most := h.most
    count := h.count
    known_thing := h.known_thing
    values := h.values
    things := by
      obtain ⟨A, placed, own⟩ := h.things
      have less : Store.size d.store ≤ Store.size d'.store := hu.store.size
      have apart (i : Nat) (hi : i < s.things.length) (a : Nat) (ha : a ∈ A i) (r : Nat) : (G.addr r : Nat) ≠ a := fun e => by
        rcases Nat.lt_or_ge r s.store.size with lt | ge
        · rw [same r lt] at e; exact placed.small i hi a ha r lt e
        · exact absurd (placed.there i hi a ha) (Nat.not_lt.2 (by rw [← e]; exact low.high r ge))
      refine ⟨A, { placed with holds := fun i t ht => ?_, there := fun i hi a ha => Nat.lt_of_lt_of_le (placed.there i hi a ha) less, small := fun i hi a ha r _ => apart i hi a ha r }, own⟩
      obtain ⟨k, ds, hk, hd, holds⟩ := placed.holds i t ht
      have hi := (List.getElem?_eq_some_iff.1 ht).1
      refine ⟨k, ds, hk, hd, ?_⟩
      have value : G.val (.sym (opaqueFrom + t.value)) = F.val (.sym (opaqueFrom + t.value)) := by
        obtain ⟨w, hw⟩ := h.passed ht
        rw [F.val_sym_unknown hw, G.val_sym_unknown (w := w) (by rw [moved.unknown]; exact hw)]
      rw [value]
      exact k.same (fun _ _ h => h) (fun a ha => hu.store.rest a (placed.there i hi a ha) fun r _ => apart i hi a ha r) holds }

/-- The real configuration at a place. When the piece has come to its end already, the one below has its value. -/
def startOf (s : Sit) (F : Filling sorts) (d : Config (withAnswers p answers) nobody) (H : HostOps (withAnswers p answers)) (h : H.State) (m to : Nat) (a : AlgId) (pc : Nat) (L : Locals (withAnswers p answers))
    (dst : Nat) (below : List (Frame sorts)) (more : List Ref) : Config (withAnswers p answers) H :=
  match s.over with
  | none => d.within H h m to (.alg a pc L dst :: below) more
  | some v => ⟨.alg a pc (setLocal L to (F.val v)) dst :: below, d.context ++ more, d.agent, d.store, h, m⟩

section
variable [AnswersFilled answers] [AnswersGrow answers] (hss : ∀ s ∈ W.ss, s.Right W.P) (plain : IsPlain W.P) (agent : W.agent < W.ground.store.size) {height : Nat}
  {H : HostOps (withAnswers p answers)} (to : Nat) {a : AlgId} {pc : Nat} {L : Locals (withAnswers p answers)} {dst : Nat} {below : List (Frame sorts)} {more : List Ref}
  (hq : quiet (M := withAnswers p answers) W.P (.alg a pc L dst :: below) = true) (room : height + more.length < (withAnswers p answers).limits.callDepth)
include hss plain agent hq room

/-- spec 031 DEC-4: where the run with unknowns comes to after some steps, the real one comes to as well. -/
theorem At.sees (h : At W B q Own first n Φ s env F d) (hw : Whole W.agent s) {steps : Option Nat} {c : Config (withAnswers p answers) nobody} (hx : s.go W height steps = some (.sees c)) :
    s.over = none ∧ ∃ (G : Filling sorts) (d' : Config (withAnswers p answers) nobody) (k : Nat), At W B q Own first n Φ { s with frames := c.frames, context := c.context, store := c.store } env G d' ∧
      Since first s.store.size s.passes F G Φ Φ ∧ d'.agent = d.agent ∧
      ∀ (h : H.State) (m j : Nat) (cs : List H.Choice), Machine.run (k + j) W.P H (startOf s F d H h m to a pc L dst below more) cs =
        Machine.run j W.P H (d'.within H h (m + k) to (.alg a pc L dst :: below) more) cs := by
  unfold Sit.go at hx
  split at hx
  · cases hx
  · next none_ =>
    refine ⟨none_, ?_⟩
    have arrives := inside_right (Q := W.P) (H := H) (.refl W.P) plain hss h.closed to hq room hx hw.store h.knows h.both h.under.store.low
      ⟨h.under.frames, h.under.context, h.under.agent, h.under.store.inside, trivial⟩
    obtain ⟨G, d', k, moved, low, same, hK, -, hu, ag, goes⟩ := arrives
    have at_ := h.moved agent moved low same hK hu ag none
    rw [← none_] at at_
    refine ⟨G, d', k, at_, .moved moved same, ag, fun h m j cs => ?_⟩
    unfold startOf; rw [none_]; exact goes h m j cs

/-- And where it comes to its end, the real one returns. -/
theorem At.ends (h : At W B q Own first n Φ s env F d) (hw : Whole W.agent s) {v : Val sorts} {cx : List Ref} {σ : Store} (hx : s.go W height none = some (.over v cx σ)) :
    ∃ (G : Filling sorts) (τ : Store) (k : Nat), At W B q Own first n Φ { s with frames := [], context := cx, store := σ, over := some v } env G ⟨[], cx.map G.addr, d.agent, τ, (), 0⟩ ∧
      Since first s.store.size s.passes F G Φ Φ ∧
      ∀ (h : H.State) (m j : Nat) (cs : List H.Choice), Machine.run (k + j) W.P H (startOf s F d H h m to a pc L dst below more) cs =
        Machine.run j W.P H ⟨.alg a pc (setLocal L to (G.val v)) dst :: below, cx.map G.addr ++ more, d.agent, τ, h, m + k⟩ cs := by
  unfold Sit.go at hx
  split at hx
  · next v' some_ =>
    cases hx
    refine ⟨F, d.store, 0, ?_, .refl, fun h' m j cs => ?_⟩
    · have frames : ∀ c : Config (withAnswers p answers) nobody, c = ⟨[], s.context.map F.addr, d.agent, d.store, (), 0⟩ → At W B q Own first n Φ { s with frames := [], over := some v } env F c := by
        rintro _ rfl
        exact { h with under := ⟨rfl, rfl, h.under.agent, h.under.store, trivial⟩, stands := h.stands, known := h.known, marks := h.marks, rest := h.rest, heap := h.heap, closed := h.closed,
                       size := h.size, knows := h.knows, next := h.next, known_thing := h.known_thing, values := h.values, things := h.things }
      exact frames _ rfl
    · unfold startOf
      rw [some_, Nat.zero_add, Nat.add_zero]
      exact congrArg (fun c => Machine.run j W.P H c cs) (same_config (M := withAnswers p answers) rfl (congrArg (· ++ more) h.under.context) rfl _ _ _)
  · next none_ =>
    have arrives := inside_right (Q := W.P) (H := H) (.refl W.P) plain hss h.closed to hq room hx hw.store h.knows h.both h.under.store.low
      ⟨h.under.frames, h.under.context, h.under.agent, h.under.store.inside, trivial⟩
    obtain ⟨G, τ, k, moved, low, same, hK, hR, goes⟩ := arrives
    have less : W.agent < s.store.size := Nat.lt_of_lt_of_le agent (Nat.le_trans h.above h.size)
    have at_ := h.moved agent (c := ⟨[], cx, W.agent, σ, (), 0⟩) (d' := ⟨[], cx.map G.addr, d.agent, τ, (), 0⟩) moved low same hK
      ⟨rfl, rfl, h.under.agent.trans (same _ less).symm, hR, trivial⟩ rfl (some v)
    refine ⟨G, τ, k, at_, .moved moved same, fun h m j cs => ?_⟩
    unfold startOf; rw [none_]; exact goes h m j cs

end

end

end Facts.Pieces
