import Facts.PiecesCall

/-!
# Pieces of which a theorem says what they do

A run with unknowns can't look into something whose size nobody knows: it can't push to an Array with any elements, and can't say what a name has in an object with any names. But somebody can prove once
what an algorithm of the standard does there, for everything that can be in it. Such a theorem has the form `EndsIn`: a call of the algorithm with these arguments, wherever it comes from, ends with this
value and a store of which that is so.

Here such a call becomes a piece without a plan (`Gives.of_steps`, spec 031 DEC-4). What it gives is a function on data, and what is in an Array before and after it are two of these data. So a small
program calls it like every other piece.
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json
open EcmaEngine.ShortcutCorrect (EndsIn)

/-! ## Kinds of things -/

/-- An Array that somebody can push to. What is in it are its elements. Its two cells are its own. -/
def arrays : Kind where
  holds B O Φ cell v cells ds := ∃ (r l : Ref) (c e : Cell) (ws : List Lang), v = .obj r ∧ cells = [(r : Nat), (l : Nat)] ∧ cell r = some c ∧ Only c n%"Object" (arrayFields (B.addr O.array) l) (elements ws) ∧
    cell l = some e ∧ Only e n%"List" [] [] ∧ ws.length = ds.length ∧ ds.length ≤ mostLength ∧ ∀ (i : Nat) (d : Data) (w : Lang), ds[i]? = some d → ws[i]? = some w → Stands B O Φ w.val d
  same := by
    rintro B O Φ Φ' cell cell' v cells ds more same ⟨r, l, c, e, ws, rfl, rfl, hr, hc, hl, he, size, few, each⟩
    exact ⟨r, l, c, e, ws, rfl, rfl, (same r (by simp)).trans hr, hc, (same l (by simp)).trans hl, he, size, few, fun i d w hd hw => (each i d w hd hw).more more⟩

/-- An object that somebody can write to, under any name. What is in it is one thing: an object of data with these names. -/
def objects : Kind where
  holds B O Φ cell v cells ds := ∃ (ps : List (Text × Data)) (r l : Ref) (c e : Cell) (ws : List Lang), ds = [.object ps] ∧ v = .obj r ∧ cells = [(r : Nat), (l : Nat)] ∧ cell r = some c ∧
    Only c n%"Object" (objectFields (B.addr O.object) l) (named ((ps.map (·.1)).zip ws)) ∧ cell l = some e ∧ Only e n%"List" [] [] ∧ ws.length = ps.length ∧
      ∀ (i : Nat) (s : Text) (d : Data) (w : Lang), ps[i]? = some (s, d) → ws[i]? = some w → Stands B O Φ w.val d
  same := by
    rintro B O Φ Φ' cell cell' v cells ds more same ⟨ps, r, l, c, e, ws, rfl, rfl, rfl, hr, hc, hl, he, size, each⟩
    exact ⟨ps, r, l, c, e, ws, rfl, rfl, rfl, (same r (by simp)).trans hr, hc, (same l (by simp)).trans hl, he, size, fun i s d w hd hw => (each i s d w hd hw).more more⟩

section
variable {p : Profile} {answers : Answers} {W : World p answers} {B : Filling sorts} {q : Piece} {Own : Nat → Prop} {first : Store} {n : Nat} {Φ : Heap} {s : Sit} {env : List Data}
  {F : Filling sorts} {d : Config (withAnswers p answers) nobody} {τ : Store}

/-! ## What is there at the beginning, and what is left -/

/-- Where a piece begins, each of its things is somewhere: made of cells of which no other is a cell of the data. What is in it is one of the data that the piece gets. -/
theorem At.thing (h : At W B q Own first n Φ (q.sit W) env F d) {i : Nat} {t : Thing} (ht : q.things[i]? = some t) : ∃ (k : Kind) (es : List Data) (m : Nat) (A : List Nat),
    W.kinds[t.kind]? = some k ∧ t.content = .sym (unknownsFrom + m) ∧ env[m]? = some (.content es) ∧ k.holds B W.protos Φ (Store.cell? d.store) (F.val (.sym (opaqueFrom + t.value))) A es ∧
      (∀ a ∈ A, a < Store.size d.store ∧ Φ a = none) ∧ (q.mayChange i = true → ∀ a ∈ A, Own a ∨ first.size ≤ a) := by
  obtain ⟨A, placed, own⟩ := h.things
  have lt := (List.getElem?_eq_some_iff.1 ht).1
  obtain ⟨k, es, hk, ⟨m, hc, hm⟩, holds⟩ := placed.holds i t ht
  exact ⟨k, es, m, A i, hk, hc, hm, holds, fun a ha => ⟨placed.there i lt a ha, placed.data i lt a ha⟩, fun may => own i lt may⟩

/-- A piece that changes nothing that was there: what it leaves is a value that stands for `r`. -/
theorem Left.nothing (h : At W B q Own first n Φ s env F d) (begins : d.store = first) (changes : q.changes = []) (leaves : q.leaves = []) (makes : q.makes = none) (grows : Grows first τ) {w : Lang} {r : Data}
    (stands : Stands B W.protos Φ w.val r) : Left W B q Own F first Φ Φ τ [w] [r] where
  bigger := grows.size
  rest t ht _ _ := grows.same t ht
  more _ _ h := h
  heap t c ht := by
    have here : first.cell? t = some c := by rw [← begins]; exact h.heap t c ht
    have lt : t < first.size := Nat.lt_of_not_le fun le => by rw [show first.cell? t = none from Memory.get?_none _ le] at here; cases here
    rw [grows.same t lt]; exact here
  new _ _ h := .inl h
  size := rfl
  stands i w' r' hw hr := by
    cases i with
    | zero => cases hw; cases hr; exact stands
    | succ i => cases hw
  changed c hc := by rw [changes] at hc; cases hc
  things := by
    have none_ {i : Nat} (hi : q.Touches i) : False := by
      rcases hi with ⟨l, hl, _⟩ | ⟨hm, _⟩
      · rw [leaves] at hl; cases hl
      · rw [makes] at hm; cases hm
    exact ⟨fun _ => [], fun l hl => (by rw [leaves] at hl; cases hl), fun i hi => (by rw [makes] at hi; cases hi), fun i hi => (none_ hi).elim, fun i j hi => (none_ hi).elim⟩

/-- A piece that changes one thing, the one with the number `i`, and only the cells `A₀` of that: it leaves a value that stands for `r`, and what is in the thing then. Its cells at the end are some that
it had, and maybe new ones. -/
theorem Left.changes (h : At W B q Own first n Φ s env F d) (begins : d.store = first) (changes : q.changes = []) {i : Nat} (leaves : q.leaves = [(i, 1)]) (makes : q.makes = none) {t : Thing}
    (ht : q.things[i]? = some t) {k : Kind} (hk : W.kinds[t.kind]? = some k) {A₀ A : List Nat} (old : ∀ a ∈ A₀, Own a ∧ Φ a = none) (own : ∀ a ∈ A, (a ∈ A₀ ∨ first.size ≤ a) ∧ a < τ.size)
    (bigger : first.size ≤ τ.size) (rest : ∀ a : Nat, a < first.size → a ∉ A₀ → τ.cell? a = first.cell? a) {w u : Lang} {r : Data} {es : List Data} (stands : Stands B W.protos Φ w.val r)
    (some_ : isFree u.val = false) (holds : k.holds B W.protos Φ τ.cell? (F.val (.sym (opaqueFrom + t.value))) A es) : Left W B q Own F first Φ Φ τ [w, u] [r, .content es] where
  bigger := bigger
  rest a ha _ no := rest a ha fun h => no (old a h).1
  more _ _ h := h
  heap a c ha := by
    have here : first.cell? a = some c := by rw [← begins]; exact h.heap a c ha
    have lt : a < first.size := Nat.lt_of_not_le fun le => by rw [show first.cell? a = none from Memory.get?_none _ le] at here; cases here
    rw [rest a lt fun h => by rw [(old a h).2] at ha; cases ha]; exact here
  new _ _ h := .inl h
  size := rfl
  stands j w' r' hw hr := by
    match j with
    | 0 => cases hw; cases hr; exact stands
    | 1 => cases hw; cases hr; exact .content _ _ some_
    | j + 2 => cases hw
  changed c hc := by rw [changes] at hc; cases hc
  things := by
    have only {j : Nat} (hj : q.Touches j) : j = i := by
      rcases hj with ⟨l, hl, rfl⟩ | ⟨hm, _⟩
      · rw [leaves] at hl; rw [List.mem_singleton.1 hl]
      · rw [makes] at hm; cases hm
    refine ⟨fun _ => A, fun l hl => ?_, fun j hj => (by rw [makes] at hj; cases hj), fun _ _ a ha => ⟨(own a ha).1.imp_left fun h => (old a h).1, (own a ha).2, ?_⟩,
      fun j j' hj hj' ne => absurd ((only hj).trans (only hj').symm) ne⟩
    · rw [leaves] at hl
      cases List.mem_singleton.1 hl
      exact ⟨t, k, es, ht, hk, rfl, holds⟩
    · rcases (own a ha).1 with h' | new
      · exact (old a h').2
      · cases hΦ : Φ a with
        | none => rfl
        | some c =>
          have here : first.cell? a = some c := by rw [← begins]; exact h.heap a c hΦ
          rw [show first.cell? a = none from Memory.get?_none _ new] at here; cases here

/-- A piece that returns a new thing of the kind `i`, and changes nothing else. All of its cells are new. -/
theorem Left.made (h : At W B q Own first n Φ s env F d) (begins : d.store = first) (changes : q.changes = []) (leaves : q.leaves = []) {i : Nat} (makes : q.makes = some i) {k : Kind} (hk : W.kinds[i]? = some k)
    {A : List Nat} (new : ∀ a ∈ A, first.size ≤ a ∧ a < τ.size) (grows : Grows first τ) {w : Lang} {es : List Data} (some_ : isFree w.val = false) (holds : k.holds B W.protos Φ τ.cell? w.val A es) :
    Left W B q Own F first Φ Φ τ [w] [.content es] := by
  have small {t : Nat} {c : Cell} (ht : Φ t = some c) : t < first.size ∧ first.cell? t = some c := by
    have here : first.cell? t = some c := by rw [← begins]; exact h.heap t c ht
    exact ⟨Nat.lt_of_not_le fun le => (by rw [show first.cell? t = none from Memory.get?_none _ le] at here; cases here), here⟩
  have only {j : Nat} (hj : q.Touches j) : j = q.things.length := by
    rcases hj with ⟨l, hl, _⟩ | ⟨_, e⟩
    · rw [leaves] at hl; cases hl
    · exact e
  exact {
    bigger := grows.size
    rest := fun t ht _ _ => grows.same t ht
    more := fun _ _ h => h
    heap := fun t c ht => (grows.same t (small ht).1).trans (small ht).2
    new := fun _ _ h => .inl h
    size := rfl
    stands := fun j w' r' hw hr => by
      cases j with
      | zero => cases hw; cases hr; exact .content _ _ some_
      | succ j => cases hw
    changed := fun c hc => by rw [changes] at hc; cases hc
    things := ⟨fun _ => A, fun l hl => (by rw [leaves] at hl; cases hl), fun j hj => (by rw [makes] at hj; cases hj; exact ⟨k, w, es, hk, rfl, rfl, holds⟩),
      fun _ _ a ha => ⟨.inr (new a ha).1, (new a ha).2, by
        cases hΦ : Φ a with
        | none => rfl
        | some c => exact absurd (small hΦ).1 (Nat.not_lt.2 (new a ha).1)⟩, fun j j' hj hj' ne => absurd ((only hj).trans (only hj').symm) ne⟩ }

/-! ## A call of an algorithm -/

/-- The piece is a call of the algorithm `a` with these arguments, and no context belongs to it. -/
structure Piece.Calls (q : Piece) (W : World p answers) (a : AlgId) (vs : List (Val sorts)) : Prop where
  context : q.context = []
  frames : ∃ proc : Proc, W.P.def? a = some (.proc proc) ∧ q.frames = [.alg proc.id 0 (initialLocals (M := withAnswers p answers) vs proc.size) 0]

/-- spec 031 DEC-4: a theorem about the steps of an algorithm says what such a piece gives. `vs` are its arguments with unknowns, and `F.val` has the real ones. -/
theorem Gives.of_steps {a : AlgId} {vs : List (Val sorts)} (calls : q.Calls W a vs) {room : Nat} {ds rs : List Data}
    (steps : ∀ {Own : Nat → Prop} {Φ : Heap} {F : Filling sorts} {d : Config (withAnswers p answers) nobody}, At W B q Own d.store (storeOf W q).size Φ (q.sit W) ds F d →
      ∀ (H : HostOps (withAnswers p answers)) (cx : List Ref), EndsIn (M := withAnswers p answers) W.P H cx d.agent d.store a (vs.map F.val) fun v τ =>
        ∃ (ws : List Lang) (Φ' : Heap), v = returned ws ∧ Left W B q Own F d.store Φ Φ' τ ws rs) : Gives W B q room ds rs := by
  intro Own Φ F d h H to a' pc L dst below more _ _
  obtain ⟨proc, def_, frames⟩ := calls.frames
  obtain ⟨proc', def', -, -, ends⟩ := steps h H more
  cases Def.proc.inj (Option.some.inj (def_.symm.trans def'))
  obtain ⟨k, v, τ, goes, ws, Φ', rfl, left⟩ := ends to a' pc L dst below trivial
  refine ⟨ws, τ, Φ', k, left, fun h' m j cs => ?_⟩
  have context : d.context = [] := by
    have hu : d.context = q.context.map F.addr := h.under.context
    rw [hu, calls.context]; rfl
  have real : d.frames = [.alg proc.id 0 (initialLocals (M := withAnswers p answers) (vs.map F.val) proc.size) 0] := by
    have hu : d.frames = q.frames.map F.frame := h.under.frames
    rw [hu, frames]
    refine congrArg (fun L => [Frame.alg proc.id 0 L 0]) ?_
    exact (initialLocals_eq (M := withAnswers p answers) (F := F) vs proc.size).symm
  have start : d.within H h' m to (.alg a' pc L dst :: below) more =
      ⟨.alg proc.id 0 (initialLocals (M := withAnswers p answers) (vs.map F.val) proc.size) to :: .alg a' pc L dst :: below, more, d.agent, d.store, h', m⟩ :=
    same_config (M := withAnswers p answers) (congrArg (onto (M := withAnswers p answers) to (.alg a' pc L dst :: below)) real) (congrArg (· ++ more) context) rfl _ _ _
  rw [start]
  refine (goes h' m j cs).trans ?_
  exact congrArg (fun cx => Machine.run j W.P H ⟨.alg a' pc (setLocal L to (returned ws)) dst :: below, cx, d.agent, τ, h', m + k⟩ cs) (by rw [context, List.drop_nil]; rfl)

end

end Facts.Pieces
