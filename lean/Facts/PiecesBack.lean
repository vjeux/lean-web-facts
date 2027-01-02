import Facts.PiecesEnter

/-!
# Behind a call

When a piece that was called has come to its end, the real run is at the place behind the call: with what the piece has left in the place of new unknowns, with new contents of the cells that the piece
has changed, and with more data (`At.gained`).
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

section
variable {p : Profile} {answers : Answers}

/-- Where the cells of a piece are, what it only passes on, and what the things are that it leaves behind its value. -/
def leaving (F : Filling sorts) (ws : List Lang) : Filling sorts where
  addr := F.addr
  shared := F.shared
  addr_inj := F.addr_inj
  unknown r := if unknownsFrom ≤ r then (ws.drop 1)[r - unknownsFrom]? else F.unknown r
  marks := F.marks

/-- Whether what a piece leaves says what is in this thing: one that it changes, or the one that it makes, which gets the next number. -/
def Piece.Touches (q : Piece) (i : Nat) : Prop := (∃ l ∈ q.leaves, l.1 = i) ∨ (q.makes.isSome = true ∧ i = q.things.length)

/-- What a piece leaves in a real run. It began in the store `first`, with the data `Φ`, its cells are where `F` says, and the things that it may change were made of the cells of `Own`. Now the store is
`τ`, the data are `Φ'`, and the values `ws` stand for `rs`. -/
structure Left (W : World p answers) (B : Filling sorts) (q : Piece) (Own : Nat → Prop) (F : Filling sorts) (first : Store) (Φ Φ' : Heap) (τ : Store) (ws : List Lang) (rs : List Data) : Prop where
  bigger : first.size ≤ τ.size
  /-- Every cell that was there is as it was, but for those that the piece may change. -/
  rest : ∀ t : Nat, t < first.size → (∀ r ∈ q.mine, (F.addr r : Nat) ≠ t) → ¬ Own t → τ.cell? t = first.cell? t
  more : ∀ t c, Φ t = some c → Φ' t = some c
  heap : ∀ t c, Φ' t = some c → τ.cell? t = some c
  /-- What is data now and wasn't before is new. -/
  new : ∀ t c, Φ' t = some c → Φ t = some c ∨ first.size ≤ t
  size : ws.length = rs.length
  stands : ∀ (i : Nat) (w : Lang) (r : Data), ws[i]? = some w → rs[i]? = some r → Stands B W.protos Φ' w.val r
  changed : ∀ c ∈ q.changes, ∃ e, τ.cell? (F.addr c.1) = some e ∧ CellFilled (leaving F ws) c.1 c.2 e
  /-- The things that it has changed, and the one that it has made, are of cells that it had for that, or of new ones. -/
  things : ∃ A : Nat → List Nat, (∀ l ∈ q.leaves, ∃ (t : Thing) (k : Kind) (ds : List Data), q.things[l.1]? = some t ∧ W.kinds[t.kind]? = some k ∧ rs[l.2]? = some (.content ds) ∧
      k.holds B W.protos Φ' τ.cell? (F.val (.sym (opaqueFrom + t.value))) (A l.1) ds) ∧
    (∀ i, q.makes = some i → ∃ (k : Kind) (w : Lang) (ds : List Data), W.kinds[i]? = some k ∧ ws[0]? = some w ∧ rs[0]? = some (.content ds) ∧ k.holds B W.protos Φ' τ.cell? w.val (A q.things.length) ds) ∧
    (∀ i, q.Touches i → ∀ a ∈ A i, (Own a ∨ first.size ≤ a) ∧ a < τ.size ∧ Φ' a = none) ∧
    ∀ i j, q.Touches i → q.Touches j → i ≠ j → ∀ a ∈ A i, a ∉ A j

theorem later_inj {n l a b : Nat} (ha : ¬ a < n) (hb : ¬ b < n) (la : l ≤ a - n) (lb : l ≤ b - n) (e : a - n - l = b - n - l) : a = b := by omega

/-- The same filling, with more cells that are data, which are at `to` in the real store, with more unknowns from `k` on, and more values that are only passed on from `k'` on, and with some cells that were
given away. -/
def withData (F : Filling sorts) (size real : Nat) (to : List Ref) (k k' : Nat) (us news : List Lang) (gone : List Nat) (old : ∀ r : Nat, r < size → (F.addr r : Nat) < real)
    (apart : ∀ t ∈ to, (t : Nat) < real ∧ ∀ r : Nat, r < size → F.shared r = false → r ∉ gone → F.addr r ≠ t) : Filling sorts where
  addr r := moreAddr F.addr size real to r
  shared r := if (r : Nat) < size then F.shared r || gone.contains r else (atFrom size to r).isSome
  addr_inj {a b} e := by
    have place (r : Nat) (hr : ¬ r < size) : (∃ t, atFrom size to r = some t ∧ moreAddr F.addr size real to r = t ∧ t ∈ to) ∨
        (to.length ≤ r - size ∧ moreAddr F.addr size real to r = real + (r - size - to.length)) := by
      unfold moreAddr atFrom
      rw [ite_eq_right hr, ite_eq_left (Nat.le_of_not_lt hr)]
      cases ht : to[r - size]? with
      | some t => exact .inl ⟨t, rfl, rfl, List.mem_of_getElem? ht⟩
      | none => exact .inr ⟨List.getElem?_eq_none_iff.1 ht, rfl⟩
    have below (r : Nat) (hr : r < size) : moreAddr F.addr size real to r = F.addr r := ite_eq_left hr
    have shared_ (r : Nat) (hr : r < size) {t : Ref} (ht : t ∈ to) (e : F.addr r = t) : (F.shared r || gone.contains r) = true := by
      cases hs : F.shared r || gone.contains r with
      | true => rfl
      | false =>
        obtain ⟨h₁, h₂⟩ := Bool.or_eq_false_iff.1 hs
        exact absurd e ((apart t ht).2 r hr h₁ fun hm => by rw [List.contains_iff_mem.2 hm] at h₂; cases h₂)
    have e : moreAddr F.addr size real to a = moreAddr F.addr size real to b := e
    by_cases ha : (a : Nat) < size <;> by_cases hb : (b : Nat) < size
    · rw [below a ha, below b hb] at e
      rcases F.addr_inj e with e | ⟨h₁, h₂⟩
      · exact .inl e
      · rw [ite_eq_left ha, ite_eq_left hb, h₁, h₂]; exact .inr ⟨rfl, rfl⟩
    · rw [below a ha] at e
      rcases place b hb with ⟨t, htb, e', hm⟩ | ⟨_, e'⟩
      · refine .inr ⟨?_, ?_⟩
        · rw [ite_eq_left ha]; exact shared_ a ha hm (e.trans e')
        · rw [ite_eq_right hb, htb]; rfl
      · exact absurd (old a ha) (Nat.not_lt.2 (by rw [e.trans e']; exact Nat.le_add_right _ _))
    · rw [below b hb] at e
      rcases place a ha with ⟨t, hta, e', hm⟩ | ⟨_, e'⟩
      · refine .inr ⟨?_, ?_⟩
        · rw [ite_eq_right ha, hta]; rfl
        · rw [ite_eq_left hb]; exact shared_ b hb hm (e.symm.trans e')
      · exact absurd (old b hb) (Nat.not_lt.2 (by rw [e.symm.trans e']; exact Nat.le_add_right _ _))
    · rw [ite_eq_right ha, ite_eq_right hb]
      rcases place a ha with ⟨t, hta, e₁, hm⟩ | ⟨la, e₁⟩ <;> rcases place b hb with ⟨u, hub, e₂, hm'⟩ | ⟨lb, e₂⟩
      · exact .inr ⟨by rw [hta]; rfl, by rw [hub]; rfl⟩
      · exact absurd (apart t hm).1 (Nat.not_lt.2 (by rw [e₁.symm.trans (e.trans e₂)]; exact Nat.le_add_right _ _))
      · exact absurd (apart u hm').1 (Nat.not_lt.2 (by rw [e₂.symm.trans (e.symm.trans e₁)]; exact Nat.le_add_right _ _))
      · have same : real + ((a : Nat) - size - to.length) = real + ((b : Nat) - size - to.length) := e₁.symm.trans (e.trans e₂)
        exact .inl (later_inj ha hb la lb (Nat.add_left_cancel same))
  stays r := if (r : Nat) < size then F.fixed r else Nat.blt r (size + to.length)
  unknown r := match atFrom k us r with | some u => some u | none => match atFrom k' news r with | some u => some u | none => F.unknown r
  marks := F.marks

/-- Where nothing is hidden, the cell of a piece with values in the place of its unknowns is at the same address of the real store, when what the unknowns are is as before. -/
theorem cellWith_filled {F G T : Filling sorts} {r r' : Ref} {c e : Cell} (h : CellFilled F r c e) {K : Knowledge sorts} {m : Nat} (hA : Agree K m F (G.comp T)) (hc : withinCell K m c = true)
    (hF : ∀ r t, F.unsaid r t = false) (sF : ∀ r, F.secret r = false) (hG : ∀ r t, G.unsaid r t = false) (sG : ∀ r, G.secret r = false) (keys : ∀ p ∈ c.props.toList, G.sharesKey (T.key p.1) = false) :
    CellFilled G r' (cellWith T c) e := by
  simp only [withinCell, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := hc
  have keys : ∀ p ∈ (cellWith T c).props.toList, G.sharesKey p.1 = false := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (show p ∈ c.props.toList.map fun p => (T.key p.1, T.property p.2) from hp)
    exact keys q hq
  refine ⟨h.kind, ?_, ?_, .of_others keys ?_, ?_, ?_, keys⟩
  · rw [others_none (G.hidden_none (sG r')), others_none (G.hidden_none (sG r'))]
    have := h.fields
    rw [others_none (F.hidden_none (sF r)), others_none (F.hidden_none (sF r))] at this
    rw [this, hA.fields h₁]; exact Filling.comp_fields G T c.fields
  · rw [h.elems, hA.map h₂]; exact Filling.comp_map G T c.elems.toList
  · rw [others_none (isNamed_none (hG r')), others_none (isNamed_none (hG r')), h.props.all (hF r)]
    show _ = (c.props.toList.map fun p => (T.key p.1, T.property p.2)).map _
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨hk, hv⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h₃ p hp)
    show (F.key p.1, F.property p.2) = (G.key (T.key p.1), G.property (T.property p.2))
    rw [hA.key hk, hA.property hv, Filling.comp_key, Filling.comp_property]
  · have := h.bindings
    rw [others_none (hF r), others_none (hF r)] at this
    rw [others_none (hG r'), others_none (hG r'), this]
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

/-- What is known of the things that a piece leaves behind its value. -/
abbrev knownOuts (q : Piece) : Knowledge sorts := { knownAt (List.replicate (q.outs - 1) .any) q.passes [] 0 0 with shared := none }

/-- What the check has found out about the cells that a piece changes. -/
structure Changes (W : World p answers) (q : Piece) : Prop where
  once : q.mine.Nodup
  there : ∀ c ∈ q.changes, c.1 < (storeOf W q).size ∧ ((storeOf W q).cell? c.1).isSome = true ∧ withinCell (knownOuts q) (storeOf W q).size c.2 = true

theorem Changes.within {W : World p answers} {q : Piece} (h : Changes W q) : ∀ r ∈ q.mine, r < (storeOf W q).size := fun r hr => by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr; exact (h.there c hc).1

variable {W : World p answers} {B : Filling sorts} {q : Piece} {Own : Nat → Prop} {Φ : Heap} {first : Store} {n : Nat} {s : Sit} {env : List Data} {F : Filling sorts} {d : Config (withAnswers p answers) nobody}

theorem areNoKeys_spec {m : Nat} {σ : Store} {others : List (Nat × Cell)} {gone : List Nat} (h : areNoKeys m σ others gone = true) {r : Nat} (hr : m ≤ r ∨ ∃ c ∈ others, c.1 = r) {c : Cell}
    (hc : σ.cell? r = some c) {t : Ref} {q : Property sorts} (hp : (Key.sym t, q) ∈ c.props.toList) : (t : Nat) ∉ gone := by
  intro hg
  have one (h : isNoKey σ gone r = true) : False := by
    unfold isNoKey at h
    rw [hc] at h
    have := List.all_eq_true.1 h _ hp
    dsimp only at this
    rw [List.contains_iff_mem.2 hg] at this; cases this
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rw [List.isEmpty_iff.1 h] at hg; cases hg
  · obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
    rcases hr with le | ⟨c, hc', rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, r = m + k := ⟨r - m, by omega⟩
      have lt : m + k < σ.size := Nat.lt_of_not_le fun le => by rw [show σ.cell? (m + k) = none from Memory.get?_none _ le] at hc; cases hc
      exact one (List.all_eq_true.1 h₂ k (List.mem_range.2 (by omega)))
    · exact one (List.all_eq_true.1 h₁ c hc')

/-- What is known with more unknowns. -/
theorem gained_knows {G : Filling sorts} {K K' : Knowledge sorts} (hF : Filling.Knows (M := withAnswers p answers) F K) (hK : Knowledge.Closed (M := withAnswers p answers) K)
    (old : ∀ r : Nat, (K.shape r).isSome = true → K'.shape r = K.shape r ∧ F.unknown r = G.unknown r)
    (has : ∀ (r : Nat) (s : Shape), K'.shape r = some s → K.shape r = none → ∃ w : Lang, G.unknown r = some w ∧ s.Has (M := withAnswers p answers) w.val) (without : ∀ r : Nat, K'.shape r = none → G.unknown r = none)
    (make : K'.make = K.make) (marks_ : K'.marks = K.marks) (marks : G.marks = F.marks) (unsaid : ∀ r t, G.unsaid r t = false) (secret : ∀ r, G.secret r = false)
    (shared : ∀ r, G.shared r = true → K'.shares r = true) (stays : ∀ r, G.stays r = true → K'.fixes r = true) (both : G.both = false) :
    Filling.Knows (M := withAnswers p answers) G K' ∧ Knowledge.Closed (M := withAnswers p answers) K' := by
  have shape_old {r : Nat} (hr : (K.shape r).isSome = true) : K'.shape r = K.shape r := (old r hr).1
  have unknown_old {r : Nat} (hr : (K.shape r).isSome = true) : F.unknown r = G.unknown r := (old r hr).2
  have shapeOf {v : Val sorts} (hv : (Knowledge.shapeOf (M := withAnswers p answers) K v).isSome = true) :
      Knowledge.shapeOf (M := withAnswers p answers) K' v = Knowledge.shapeOf (M := withAnswers p answers) K v := by
    cases v with
    | sym r => exact shape_old hv
    | real x => show (K'.ofReal x).known = (K.ofReal x).known; unfold Knowledge.ofReal; rw [marks_]
    | math m => cases m <;> rfl
    | _ => rfl
  have shapesOf : ∀ {vs : List (Val sorts)}, (Knowledge.shapesOf (M := withAnswers p answers) K vs).isSome = true →
      Knowledge.shapesOf (M := withAnswers p answers) K' vs = Knowledge.shapesOf (M := withAnswers p answers) K vs := by
    intro vs
    induction vs with
    | nil => exact fun _ => rfl
    | cons v vs ih =>
      intro hv
      simp only [Knowledge.shapesOf] at hv ⊢
      split at hv
      · next s ts hs hts => rw [shapeOf (by rw [hs]; rfl), ih (by rw [hts]; rfl), hs, hts]
      · cases hv
  have settled {v : Val sorts} (hv : Knowledge.settled (M := withAnswers p answers) K v = true) : Knowledge.settled (M := withAnswers p answers) K' v = true := by
    rcases settled_iff.1 hv with ⟨b, rfl⟩ | h
    · rfl
    · exact settled_iff.2 (.inr (by rw [shapeOf h]; exact h))
  have hne := hF.unknown_ne
  have sameMarks : ∀ r, (K.marks r).isKnown = true → F.marks r = G.marks r := fun r _ => by rw [marks]
  refine ⟨{
    known := fun (r : Nat) hr => ?_
    has := fun (r : Nat) s' hr => ?_
    made := fun op vs v w hv' hv => ?_
    marks := fun r => by rw [marks_, marks]; exact hF.marks r
    unsaid := fun r t ht => Bool.noConfusion ((unsaid r t).symm.trans ht)
    shared
    stays
    secret := fun r hr => Bool.noConfusion ((secret r).symm.trans hr)
    both := fun h => Bool.noConfusion (both.symm.trans h) }, fun op vs v hv => ?_⟩
  · exact without r hr
  · cases hs : K.shape r with
    | none => exact has r s' hr hs
    | some s₀ =>
      obtain ⟨e, e'⟩ := old r (by rw [hs]; rfl)
      obtain ⟨w, hw, h⟩ := hF.has r s' (e.symm.trans hr)
      exact ⟨w, e'.symm.trans hw, h⟩
  · rw [make] at hv'
    have hc := hK op vs v hv'
    rw [← shapesOf_map (F := F) (G := G) (fun r hr => unknown_old hr) hne sameMarks hc.1] at hv
    rw [← shapeOf_val (F := F) (G := G) (fun r hr => unknown_old hr) hne sameMarks hc.2]
    exact hF.made op vs v w hv' hv
  · rw [make] at hv
    have hc := hK op vs v hv
    exact ⟨by rw [shapesOf hc.1]; exact hc.1, settled hc.2⟩

/-- The value that the activation below a call gets, when the piece has left these values. -/
def returned (ws : List Lang) : Val sorts := .completion n%"normal" (match ws with | w :: _ => w.val | [] => .undefined) (.enum n%"empty")

/-- A form of what is in something takes nothing apart. -/
theorem content_form {f : Form} {ds parts : List Data} (h : f.parts (.content ds) = some parts) : f = .any ∧ parts = [.content ds] := by
  cases f <;> first | (cases h; exact ⟨rfl, rfl⟩) | cases h

theorem buildEach_length (O : Protos) : ∀ (fs : List Form) (n k : Nat), (buildEach O n k fs).length = fs.length
  | [], _, _ => by simp only [buildEach]; rfl
  | f :: fs, n, k => by simp only [buildEach, List.length_cons, buildEach_length O fs]

mutual
/-- A form has as many unknowns as there are things at its unknown places. -/
theorem shapes_parts (O : Protos) : ∀ {f : Form} {d : Data} {parts : List Data}, f.parts d = some parts → ∀ n k : Nat, (f.build O n k).shapes.length = parts.length
  | .exactly v, d, parts, h => fun n k => by
    cases d with
    | object | list | content => cases h
    | val u => simp only [Form.parts] at h; split at h <;> cases h; rfl
  | .text most, d, parts, h => fun n k => by
    cases d with
    | object | list | content => cases h
    | val u => cases u with
      | str s => simp only [Form.parts] at h; split at h <;> cases h; rfl
      | _ => cases h
  | .number, d, parts, h => fun n k => by
    cases d with
    | object | list | content => cases h
    | val u => cases u <;> cases h; rfl
  | .any, d, parts, h => fun n k => by
    have h : some [d] = some parts := by cases d <;> exact h
    cases h; rfl
  | .object fs, d, parts, h => fun n k => by
    cases d with
    | val | list | content => cases h
    | object ps => exact shapes_partsOf O (fs := fs) h _ _
  | .list fs, d, parts, h => fun n k => by
    cases d with
    | val | object | content => cases h
    | list es =>
      simp only [Form.parts] at h
      split at h
      · exact shapes_allParts O (fs := fs) h _ _
      · cases h
theorem shapes_partsOf (O : Protos) : ∀ {fs : List (Text × Form)} {ps : List (Text × Data)} {parts : List Data}, partsOf fs ps = some parts → ∀ n k : Nat,
    ((buildAll O n k fs).flatMap (·.2.shapes)).length = parts.length
  | [], ps, parts, h => fun n k => by cases ps <;> cases h; simp only [buildAll]; rfl
  | (s, f) :: fs, ps, parts, h => fun n k => by
    cases ps with
    | nil => cases h
    | cons q ps =>
      obtain ⟨t, d⟩ := q
      simp only [partsOf] at h
      split at h
      · split at h
        · next a b ha hb => cases h; simp only [buildAll, List.flatMap_cons, List.length_append]; rw [shapes_parts O ha, shapes_partsOf O hb]
        · cases h
      · cases h
theorem shapes_allParts (O : Protos) : ∀ {fs : List Form} {ds parts : List Data}, allParts fs ds = some parts → ∀ n k : Nat, ((buildEach O n k fs).flatMap (·.shapes)).length = parts.length
  | [], ds, parts, h => fun n k => by cases ds <;> cases h; simp only [buildEach]; rfl
  | f :: fs, ds, parts, h => fun n k => by
    cases ds with
    | nil => cases h
    | cons d ds =>
      simp only [allParts] at h
      split at h
      · next a b ha hb => cases h; simp only [buildEach, List.flatMap_cons, List.length_append]; rw [shapes_parts O ha, shapes_allParts O hb]
      · cases h
end

/-- What is in a thing that a piece leaves is one of the next unknowns. -/
theorem content_built (O : Protos) : ∀ (fs : List Form) {rs parts : List Data}, allParts fs rs = some parts → ∀ (n k : Nat) {i : Nat} {ds : List Data}, rs[i]? = some (.content ds) →
    ∃ (b : Built) (m : Nat), (buildEach O n k fs)[i]? = some b ∧ b.val.val = .sym (k + m) ∧ parts[m]? = some (.content ds)
  | [], rs, parts, h, n, k, i, ds, hi => by cases rs <;> simp only [allParts] at h <;> cases h; cases hi
  | f :: fs, rs, parts, h, n, k, i, ds, hi => by
    cases rs with
    | nil => simp only [allParts] at h; cases h
    | cons r rs =>
      simp only [allParts] at h
      split at h
      case h_2 => cases h
      next a b ha hb =>
      cases h
      cases i with
      | zero =>
        cases hi
        obtain ⟨rfl, rfl⟩ := content_form ha
        exact ⟨Form.any.build O n k, 0, by simp only [buildEach]; rfl, rfl, rfl⟩
      | succ i =>
        obtain ⟨x, m, hx, hv, hm⟩ := content_built O fs hb (n + (f.build O n k).cells.length) (k + (f.build O n k).shapes.length) (i := i) hi
        have len := shapes_parts O ha n k
        refine ⟨x, a.length + m, by simp only [buildEach]; exact hx, by rw [hv, len, Nat.add_assoc], ?_⟩
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hm

/-- spec 031 DEC-4: where a piece that was called has come to its end, the real run is at the place behind the call. What the piece has left are the next unknowns, or taken apart. -/
theorem At.gained (h : At W B q Own first n Φ s env F d) (hw : Whole W.agent s) (agent : W.agent < W.ground.store.size) (proto : W.protos.isIn W.ground.store.size = true) {e : Piece} {c : Call}
    {S : Filling sorts} {below : List (Frame sorts)} (hb : Begins W q e c s S below) (there : madeThere W s.K s.store n c.args = true) (ch : Changes W e)
    (keys : areNoKeys W.ground.store.size s.store e.state (madeCells c.args) = true) (hid : c.hidden.all (s.K.within s.store.size) = true) {A : Nat → List Nat}
    (placed : Placed W B F Φ d.store env s.store.size s.things A) (mayOwn : ∀ i : Nat, i < s.things.length → q.mayChange i = true → ∀ a ∈ A i, Own a ∨ first.size ≤ a) {τ : Store} {Φ' : Heap} {ws : List Lang}
    {rs parts : List Data} (left : Left W B e (ownOf e c A) (inner F S (storeOf W e).size e.mine) d.store (heapWith F (madeCells c.args) d.store Φ) Φ' τ ws rs) {fs : List Form}
    (closed : allClosed W.ground.store.size fs = true) (hp : allParts fs rs = some parts) (count : fs.length = e.outs) (dd : Nat) (passesLe : c.passes.length ≤ opaqueFrom) (most : (s.back W e S c dd below fs).passes ≤ opaqueFrom) :
    ∃ G : Filling sorts, At W B q Own first n Φ' (s.back W e S c dd below fs) (env ++ parts) G
        ⟨(s.back W e S c dd below fs).frames.map G.frame, (s.back W e S c dd below fs).context.map G.addr, d.agent, τ, (), 0⟩ ∧
      Agree s.K s.store.size F G ∧ Since first s.store.size s.passes F G Φ Φ' ∧ G.val (s.value W e fs) = returned ws := by
  have le : W.ground.store.size ≤ opaqueFrom := Nat.le_trans (Nat.le_trans h.above h.size) hw.size
  have above_ := all_above there
  obtain ⟨hS, lone⟩ := hb.lone h (fun r hr => ⟨(above_ r hr).1, (above_ r hr).2.1⟩) le
  let gone := madeCells c.args
  let size := s.store.size
  let n' := (storeOf W e).size
  let bs := buildEach W.protos size s.next fs
  have inside_ (r : Nat) (hr : r < n') : (S.addr r : Nat) < size := hS.addr_lt hr
  have sizes : fs.length = rs.length := by
    have : ∀ {fs : List Form} {ds parts : List Data}, allParts fs ds = some parts → fs.length = ds.length := by
      intro fs
      induction fs with
      | nil => intro ds _ h; cases ds <;> simp only [allParts] at h <;> first | rfl | cases h
      | cons f fs ih =>
        intro ds _ h
        cases ds with
        | nil => simp only [allParts] at h; cases h
        | cons d ds =>
          simp only [allParts] at h
          split at h
          · next hb => exact congrArg Nat.succ (ih hb)
          · cases h
    exact this hp
  obtain ⟨to, us, toLen, usLen, partsLen, toThere, stands, has, puts⟩ := buildEach_stands (B := B) (Φ := Φ') (O := W.protos) proto fs (n := size) (k := s.next) closed left.size
    (fun i e w he hw' => left.stands i w e hw' he) hp
  have old (r : Nat) (hr : r < size) : (F.addr r : Nat) < Store.size d.store := h.under.store.addr_lt hr
  have real : Store.size d.store ≤ τ.size := left.bigger
  have noData (r : Nat) (hr : r < size) (h₁ : F.shared r = false) (h₂ : r ∉ gone) : Φ' (F.addr r) = none := by
    cases ht : Φ' (F.addr r) with
    | none => rfl
    | some c =>
      rcases left.new _ c ht with ht | big
      · unfold heapWith at ht
        split at ht
        · next hg =>
          obtain ⟨x, hx, e⟩ := List.any_eq_true.1 hg
          exact absurd (by rw [← show (x : Nat) = r from F.addr_alone h₁ (Nat.beq_eq.mp e)]; exact hx) h₂
        · rw [h.apart r h₁] at ht; cases ht
      · exact absurd (old r hr) (Nat.not_lt.2 big)
  have apart : ∀ t ∈ to, (t : Nat) < τ.size ∧ ∀ r : Nat, r < size → F.shared r = false → r ∉ gone → F.addr r ≠ t := fun t ht => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (toThere t ht)
    refine ⟨Nat.lt_of_not_le fun le => ?_, fun r hr h₁ h₂ e => ?_⟩
    · have := left.heap t c hc; rw [show τ.cell? t = none from Memory.get?_none _ le] at this; cases this
    · have := noData r hr h₁ h₂; rw [e, hc] at this; cases this
  -- the value of a new thing
  let news : List Lang := match e.makes with | some _ => ws.take 1 | none => []
  let more : Nat := match e.makes with | some _ => 1 | none => 0
  let p₀ := opaqueFrom + s.passes
  have newsLen : news.length = more := by
    obtain ⟨_, _, made, _⟩ := left.things
    show (match e.makes with | some _ => ws.take 1 | none => []).length = match e.makes with | some _ => 1 | none => 0
    cases hm : e.makes with
    | none => rfl
    | some i =>
      obtain ⟨_, w, _, _, hw', _⟩ := made i hm
      have := (List.getElem?_eq_some_iff.1 hw').1
      show (ws.take 1).length = 1
      rw [List.length_take]; omega
  have most : s.passes + more ≤ opaqueFrom := most
  have moreLe : more ≤ 1 := by show (match e.makes with | some _ => 1 | none => 0) ≤ 1; cases e.makes <;> simp
  let G := withData F size τ.size to s.next p₀ us news gone (fun r hr => Nat.lt_of_lt_of_le (old r hr) real) apart
  let s' := s.back W e S c dd below fs
  have addr (r : Nat) (hr : r < size) : G.addr r = F.addr r := ite_eq_left hr
  have addr_new {j : Nat} {t : Ref} (ht : to[j]? = some t) : G.addr (size + j) = t := by
    show moreAddr F.addr size τ.size to (size + j) = t
    unfold moreAddr
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ht]
  have addr_later (k : Nat) : G.addr (size + to.length + k) = τ.size + k := by
    show moreAddr F.addr size τ.size to (size + to.length + k) = _
    unfold moreAddr
    rw [ite_eq_right (by omega), show size + to.length + k - size = to.length + k by omega, List.getElem?_eq_none (by omega)]
    show τ.size + (to.length + k - to.length) = _
    omega
  have sizeU : size ≤ s.next := Nat.le_trans (Nat.le_trans hw.size (Nat.le_add_right _ _)) h.next_le
  have unk (r : Nat) : G.unknown r = match atFrom s.next us r with | some u => some u | none => match atFrom p₀ news r with | some u => some u | none => F.unknown r := rfl
  -- a number that was known before is none of the new ones
  have known_old (r : Nat) (hr : (s.K.shape r).isSome = true ∨ r < opaqueFrom) : r < s.next ∧ ∀ {α : Type} (xs : List α), xs.length = more → atFrom p₀ xs r = none := by
    have outside {α : Type} (xs : List α) (hx : xs.length = more) (out : r < p₀ ∨ p₀ + more ≤ r) : atFrom p₀ xs r = none := by
      unfold atFrom
      split
      · exact List.getElem?_eq_none (by omega)
      · rfl
    rcases hr with hr | hr
    · refine ⟨h.known_less hr, fun xs hx => outside xs hx ?_⟩
      rcases h.known r hr with ⟨le', _⟩ | ⟨_, lt⟩
      · refine .inr (Nat.le_trans ?_ le')
        rw [← opaque_twice, Nat.add_assoc]; exact Nat.add_le_add_left most _
      · exact .inl lt
    · exact ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _)) h.next_le, fun xs hx => outside xs hx (.inl (Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _)))⟩
  have unk_old (r : Nat) (hr : (s.K.shape r).isSome = true ∨ r < opaqueFrom) : G.unknown r = F.unknown r := by
    obtain ⟨lt, no⟩ := known_old r hr
    rw [unk, atFrom_below lt, no news newsLen]
  have sh (r : Nat) : G.shared r = if r < size then F.shared r || gone.contains r else (atFrom size to r).isSome := rfl
  have fixed (r : Nat) : G.fixed r = if r < size then F.fixed r || gone.contains r else Nat.blt r (size + to.length) := by
    show ((if r < size then F.shared r || gone.contains r else (atFrom size to r).isSome) || (if r < size then F.fixed r else Nat.blt r (size + to.length))) = _
    by_cases hr : r < size
    · simp only [ite_eq_left hr, Filling.fixed]
      cases F.shared r <;> cases gone.contains r <;> cases F.stays r <;> rfl
    · simp only [ite_eq_right hr]
      cases ha : atFrom size to r with
      | none => rfl
      | some t =>
        obtain ⟨i, rfl, hi⟩ := atFrom_some ha
        have := (List.getElem?_eq_some_iff.1 hi).1
        rw [Nat.blt_eq.mpr (by omega)]; rfl
  have agree : Agree s.K size F G := by
    refine ⟨fun r hr => (addr r hr).symm, fun r hr => ?_, fun _ _ => rfl, fun r t ht => (by rw [h.unsaid] at ht; cases ht), fun r hr => (by rw [h.secret] at hr; cases hr)⟩
    have lt : (s.K.shape r).isSome = true ∨ r < opaqueFrom := hr.imp_right fun hr => Nat.lt_of_lt_of_le hr hw.size
    cases hv : F.unknown r with
    | some w => rw [F.val_sym_unknown hv, G.val_sym_unknown (r := r) ((unk_old r lt).trans hv)]
    | none =>
      have hr : r < size := hr.resolve_left fun hk => h.knows.unknown_ne r hk hv
      rw [F.val_sym hv, G.val_sym (r := r) ((unk_old r lt).trans hv), addr r hr]
  have groundG : Agree (Knowledge.nothing (S := sorts)) W.ground.store.size B G := by
    have lt (r : Nat) (hr : r < W.ground.store.size) : r < size := Nat.lt_of_lt_of_le hr (Nat.le_trans h.above h.size)
    refine ⟨fun r hr => (h.ground.addr r hr).trans (addr r (lt r hr)).symm, fun r hr => ?_, fun r hr => (by cases hr), fun r t ht => (by have := h.ground.unsaid r t ht; rw [h.unsaid] at this; cases this),
      fun r hr => (by have := h.ground.secret r hr; rw [h.secret] at this; cases this)⟩
    have hr : r < W.ground.store.size := hr.resolve_left (by exact Bool.noConfusion)
    exact (h.ground.sym r (.inr hr)).trans (agree.sym r (.inr (lt r hr)))
  obtain ⟨vals, newCells⟩ := puts G ⟨groundG, fun i r hr => addr_new hr, fun i u hu => by rw [unk, atFrom_add, hu], fun _ _ => rfl, fun _ => rfl⟩
  -- the store of the run with unknowns
  let T : Filling sorts := { addr := S.addr, shared := S.shared, addr_inj := S.addr_inj, unknown := fun r => if unknownsFrom ≤ r then ((bs.drop 1).map (·.val))[r - unknownsFrom]? else S.unknown r, marks := S.marks }
  let data := bs.flatMap (·.cells)
  have storeIs : s'.store = grown (put s.store (cellsWith T e.changes)) data := rfl
  have size_ : s'.store.size = size + to.length := by rw [storeIs, grown_size, put_size, toLen]
  have cell (r : Nat) : s'.store.cell? r = if r < size then (put s.store (cellsWith T e.changes)).cell? r else data[r - size]? := by rw [storeIs, grown_cell, put_size]
  have bsLen : bs.length = ws.length := by
    have := congrArg List.length vals
    rw [List.length_map, List.length_map] at this; exact this.symm
  have ePasses : c.passes.length ≤ opaqueFrom := passesLe
  -- a thing that the piece changes is one of the caller
  have leafThing {l : Nat × Nat} (hl : l ∈ e.leaves) {k : Nat} (hk : c.things[l.1]? = some k) : k < s.things.length ∧ q.mayChange k = true := by
    obtain ⟨t, _, _, ht, _⟩ := left.things.choose_spec.1 l hl
    obtain ⟨j, t', _, _, _, hj, ht', _, _, _, _, _, _, may⟩ := hb.thing ht
    cases hk.symm.trans hj
    exact ⟨(List.getElem?_eq_some_iff.1 ht').1, may ⟨l, hl, rfl⟩⟩
  have outsLen : ((bs.drop 1).map (·.val)).length = (List.replicate (e.outs - 1) Shape.any).length := by
    rw [List.length_map, List.length_drop, List.length_replicate, bsLen, left.size, ← sizes, count]
  have wsLen : (ws.drop 1).length = (List.replicate (e.outs - 1) Shape.any).length := by
    rw [List.length_drop, List.length_replicate, left.size, ← sizes, count]
  have sUnknown (r : Nat) : S.unknown r = valueAt (c.args.map Made.value) c.passes r := by rw [hb.is]; rfl
  let F' := inner F S n' e.mine
  have hT : Agree (knownOuts e) n' (leaving F' ws) (G.comp T) := by
    refine ⟨fun r hr => (addr _ (inside_ r hr)).symm, fun r hr => ?_, fun r _ => ?_, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    · rw [Filling.comp_sym]
      -- what it only passes on is a value of the caller
      have small {v : Lang} (hv : S.unknown r = some v) (nl : ¬ unknownsFrom ≤ r) : F.val v.val = G.val v.val := by
        rw [sUnknown] at hv
        unfold valueAt at hv
        rw [ite_eq_right nl] at hv
        split at hv
        · exact agree.val (hb.closed v (List.mem_of_getElem? hv))
        · cases hv
      cases hT : T.unknown r with
      | some v =>
        rw [T.val_sym_unknown hT]
        have hT : (if unknownsFrom ≤ r then ((bs.drop 1).map (·.val))[r - unknownsFrom]? else S.unknown r) = some v := hT
        split at hT
        · next le' =>
          have hw : (ws.drop 1)[r - unknownsFrom]? = some (G.lang v) := by
            rw [vals, ← List.map_drop, ← List.map_drop, List.getElem?_map, hT]; rfl
          rw [(leaving F' ws).val_sym_unknown (w := G.lang v) ((ite_eq_left le').trans hw)]; rfl
        · next nl =>
          have hu : F'.unknown r = some (F.lang v) := by show (S.unknown r).map F.lang = _; rw [hT]; rfl
          rw [(leaving F' ws).val_sym_unknown (w := F.lang v) ((ite_eq_right nl).trans hu)]
          exact small hT nl
      | none =>
        have hT' : (if unknownsFrom ≤ r then ((bs.drop 1).map (·.val))[r - unknownsFrom]? else S.unknown r) = none := hT
        have none_ : (leaving F' ws).unknown r = none := by
          show (if unknownsFrom ≤ r then (ws.drop 1)[r - unknownsFrom]? else F'.unknown r) = none
          split at hT'
          · next le' => rw [ite_eq_left le']; rw [List.getElem?_eq_none_iff] at hT' ⊢; rw [wsLen, ← outsLen]; exact hT'
          · next nl => rw [ite_eq_right nl]; show (S.unknown r).map F.lang = _; rw [hT']; rfl
        have lt : r < n' := by
          rcases hr with hr | hr
          · obtain ⟨sh, hsh⟩ := Option.isSome_iff_exists.1 hr
            have hsh : shapeAt (List.replicate (e.outs - 1) Shape.any) e.passes r = some sh := hsh
            rcases shapeAt_known hsh with ⟨i, rfl, hi⟩ | ⟨i, rfl, hi, _⟩
            · rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_eq_none_iff, outsLen] at hT'
              exact absurd (List.getElem?_eq_some_iff.1 hi).1 (Nat.not_lt.2 hT')
            · have pl : e.passes ≤ opaqueFrom := by rw [← hb.passes]; exact ePasses
              rw [ite_eq_right (Nat.not_le.2 (opaque_add hi pl)), sUnknown, valueAt_passes _ _ (Nat.lt_of_lt_of_le hi pl), List.getElem?_eq_none_iff, hb.passes] at hT'
              exact absurd hi (Nat.not_lt.2 hT')
          · exact hr
        rw [T.val_sym hT, (leaving F' ws).val_sym none_]
        show _ = G.val (.sym (S.addr r))
        have small := inside_ r lt
        rw [← agree.sym _ (.inr small), F.val_sym (h.unknown_less (Nat.lt_of_lt_of_le small hw.size))]; rfl
    · cases hm : S.marks r with
      | none =>
        have h₁ : (leaving F' ws).marks r = F.marks r := by simp only [F', leaving, inner, Filling.comp, hm]
        have h₂ : (G.comp T).marks r = G.marks r := by simp only [Filling.comp, T, hm]
        rw [h₁, h₂]; rfl
      | some w =>
        have h₁ : (leaving F' ws).marks r = some (F.thing w) := by simp only [F', leaving, inner, Filling.comp, hm]
        have h₂ : (G.comp T).marks r = some (G.thing w) := by simp only [Filling.comp, T, hm]
        have here : ∃ v, c.hidden[r]? = some v ∧ thing? v = some w := by
          have hm : c.hidden[r]?.bind thing? = some w := by rw [← hm, hb.is]; rfl
          exact Option.bind_eq_some_iff.1 hm
        obtain ⟨v, hv, ht⟩ := here
        have is : w.val = v := by
          unfold thing? at ht
          split at ht
          · cases ht; rfl
          · cases ht
        have same : F.val w.val = G.val w.val := by rw [is]; exact agree.val (List.all_eq_true.1 hid v (List.mem_of_getElem? hv))
        rw [h₁, h₂]
        unfold Filling.thing
        congr 2
  -- the cells that the piece has changed
  have sharesOld (r : Nat) (hr : r < size) (h₁ : F.shared r = false) (h₂ : r ∉ gone) : G.shared r = false := by
    rw [sh, ite_eq_left hr, h₁, show gone.contains r = false by rw [← Bool.not_eq_true]; exact fun hc => h₂ (List.contains_iff_mem.1 hc)]; rfl
  have placed_ : ((cellsWith T e.changes).map (·.1)).Nodup := by
    have eq : (cellsWith T e.changes).map (·.1) = e.mine.map fun r => (S.addr r : Nat) := by
      unfold cellsWith Piece.mine; rw [List.map_map, List.map_map]; rfl
    rw [eq]
    exact List.pairwise_map.2 (ch.once.imp fun {a b} ne e => ne (S.addr_alone (by rw [hb.is]; rfl) e))
  have changedCell {x : Nat × Cell} (hc : x ∈ e.changes) : s'.store.cell? (S.addr x.1) = some (cellWith T x.2) := by
    obtain ⟨lt, there_, _⟩ := ch.there x hc
    rw [cell, ite_eq_left (inside_ _ lt)]
    refine put_here placed_ (List.mem_map.2 ⟨x, hc, rfl⟩) ?_
    have hc := hS.cells x.1
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 there_
    rw [hy] at hc
    cases hd : s.store.cell? (S.addr x.1) with
    | none => rw [hd] at hc; cases hc
    | some => rfl
  have otherCell {r : Nat} (hr : r < size) (no : ∀ x ∈ e.changes, (S.addr x.1 : Nat) ≠ r) : s'.store.cell? r = s.store.cell? r := by
    rw [cell, ite_eq_left hr]
    refine put_other fun c hc => ?_
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact no c' hc'
  have otherReal {r : Nat} (hr : r < size) (no : ∀ x ∈ e.changes, (S.addr x.1 : Nat) ≠ r) : τ.cell? (F.addr r) = Store.cell? d.store (F.addr r) := by
    refine left.rest _ (old r hr) (fun r₀ hr₀ e => ?_) fun ⟨l, hl, k, hk, ha⟩ => ?_
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr₀
      exact no c hc (F.addr_alone (lone c.1).1 e.symm).symm
    · obtain ⟨lt, _⟩ := leafThing hl hk
      exact placed.small k lt _ ha r hr rfl
  have filled : Filled G s'.store τ := by
    refine ⟨fun k => by rw [size_]; exact addr_later k, fun k => ?_, fun (r : Nat) => ?_⟩
    · rw [size_, fixed, ite_eq_right (by omega), ← Bool.not_eq_true, Nat.blt_eq]; omega
    by_cases hr : r < size
    · by_cases hc : ∃ x ∈ e.changes, (S.addr x.1 : Nat) = r
      · obtain ⟨c, hc, rfl⟩ := hc
        obtain ⟨y, he, hf⟩ := left.changed c hc
        rw [changedCell hc, addr _ hr, show τ.cell? (F.addr (S.addr c.1)) = some y from he]
        refine .some (cellWith_filled hf hT (ch.there c hc).2.2 (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) fun p hp => ?_)
        obtain ⟨k, v⟩ := p
        cases k with
        | str => rfl
        | sym t =>
          have inCell := (ch.there c hc).2.2
          simp only [withinCell, Bool.and_eq_true] at inCell
          have lt : (t : Nat) < n' := Nat.blt_eq.mp (Bool.and_eq_true_iff.1 (List.all_eq_true.1 inCell.1.1.2 _ hp)).1
          exact sharesOld (S.addr t) (inside_ t lt) (lone t).1 (lone t).2
      · have no : ∀ x ∈ e.changes, (S.addr x.1 : Nat) ≠ r := fun c h e => hc ⟨c, h, e⟩
        rw [otherCell hr no, addr r hr, otherReal hr no]
        have hc := h.under.store.cells r
        have hc : AtFilled F r (s.store.cell? r) (Store.cell? d.store (F.addr r)) := hc
        revert hc
        cases hσ : s.store.cell? r with
        | none => intro hc; cases hd : Store.cell? d.store (F.addr r) <;> rw [hd] at hc <;> cases hc; exact .none
        | some c =>
          intro hc
          cases hd : Store.cell? d.store (F.addr r) <;> rw [hd] at hc <;> cases hc
          next hc =>
          have inCell : withinCell s.K size c = true := withinStore_spec hw.store hσ
          refine .some (hc.agree agree (fun p hp => ?_) inCell)
          obtain ⟨k, v⟩ := p
          cases k with
          | str => rfl
          | sym t =>
            simp only [withinCell, Bool.and_eq_true] at inCell
            have lt : (t : Nat) < size := Nat.blt_eq.mp (Bool.and_eq_true_iff.1 (List.all_eq_true.1 inCell.1.1.2 _ hp)).1
            refine sharesOld t lt (hc.keys _ hp) ?_
            by_cases out : W.ground.store.size ≤ r ∨ ∃ x ∈ e.state, x.1 = r
            · exact areNoKeys_spec keys out hσ hp
            · have small : r < W.ground.store.size := Nat.lt_of_not_le fun le => out (.inl le)
              have same := (enters_filled hb.apart le (by rw [← hb.is]; exact hb.fits)).2 r small fun c hc e => out (.inr ⟨c, hc, e⟩)
              rw [hσ] at same
              have inGround := withinStore_spec W.ground.closed same.symm
              simp only [withinCell, Bool.and_eq_true] at inGround
              have lt : (t : Nat) < W.ground.store.size := Nat.blt_eq.mp (Bool.and_eq_true_iff.1 (List.all_eq_true.1 inGround.1.1.2 _ hp)).1
              exact fun hm => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt (Nat.le_trans h.above (above_ t hm).1))
    · obtain ⟨j, rfl⟩ : ∃ j, r = size + j := ⟨r - size, by omega⟩
      rw [cell, ite_eq_right hr, Nat.add_sub_cancel_left]
      cases hj : data[j]? with
      | some c =>
        obtain ⟨t, e, ht, he, hf⟩ := newCells j c hj
        rw [addr_new ht, left.heap t e he]
        exact .some hf
      | none =>
        have big := List.getElem?_eq_none_iff.1 hj
        have dataLen : data.length = to.length := toLen.symm
        obtain ⟨k, rfl⟩ : ∃ k, j = to.length + k := ⟨j - to.length, by omega⟩
        rw [← Nat.add_assoc, addr_later, show τ.cell? (τ.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _)]
        exact .none
  let shapes := bs.flatMap (·.shapes)
  let newShapes : List Shape := List.replicate more .any
  have newShapesLen : newShapes.length = more := List.length_replicate ..
  have shape' (r : Nat) : s'.K.shape r = match atFrom s.next shapes r with | some s => some s | none => match atFrom p₀ newShapes r with | some s => some s | none => s.K.shape r := rfl
  have isNew (r : Nat) (h₁ : size ≤ r) (h₂ : r < size + to.length) : (Nat.ble size r && Nat.blt r s'.store.size) = true := by
    rw [Nat.ble_eq.mpr h₁, Nat.blt_eq.mpr (by rw [size_]; exact h₂)]; rfl
  have shares' (r : Nat) (hr : G.shared r = true) : s'.K.shares r = true := by
    show (s.K.shares r || gone.contains r || (Nat.ble size r && Nat.blt r s'.store.size)) = true
    rw [sh] at hr
    split at hr
    · rcases Bool.or_eq_true_iff.1 hr with hr | hr
      · exact Bool.or_eq_true_iff.2 (.inl (Bool.or_eq_true_iff.2 (.inl (h.knows.shared r hr))))
      · rw [hr, Bool.or_true]; rfl
    · next big =>
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hr
      obtain ⟨i, rfl, hi⟩ := atFrom_some ht
      have := (List.getElem?_eq_some_iff.1 hi).1
      rw [isNew _ (Nat.le_add_right _ _) (by omega), Bool.or_true]
  have fixes (r : Nat) (hr : F.fixed r = true) : s.K.fixes r = true := by
    cases hk : s.K.fixes r with
    | true => rfl
    | false =>
      have free : F.fixed r = false := h.knows.may (by rw [show Knowledge.fixes (S := (withAnswers p answers).toSorts) s.K r = false from hk]; rfl)
      rw [free] at hr; cases hr
  have stays' (r : Nat) (hr : G.stays r = true) : s'.K.fixes r = true := by
    show (_ || (s.K.fixes r || (Nat.ble size r && Nat.blt r s'.store.size))) = true
    have hr : (if r < size then F.fixed r else Nat.blt r (size + to.length)) = true := hr
    split at hr
    · exact Bool.or_eq_true_iff.2 (.inr (Bool.or_eq_true_iff.2 (.inl (fixes r hr))))
    · next big => rw [isNew r (Nat.le_of_not_lt big) (Nat.blt_eq.mp hr), Bool.or_true, Bool.or_true]
  have shape_old (r : Nat) (hr : (s.K.shape r).isSome = true) : s'.K.shape r = s.K.shape r := by
    obtain ⟨lt, no⟩ := known_old r (.inl hr)
    rw [shape', atFrom_below lt, no newShapes newShapesLen]
  -- the value of a new thing
  have newValue {i : Nat} (hm : e.makes = some i) : ∃ w, ws[0]? = some w ∧ G.unknown p₀ = some w := by
    obtain ⟨_, w, _, _, hw', _⟩ := left.things.choose_spec.2.1 i hm
    have lt : p₀ < s.next := by
      have one : more = 1 := by show (match e.makes with | some _ => 1 | none => 0) = 1; rw [hm]
      have lt : p₀ < unknownsFrom := by rw [← opaque_twice]; exact Nat.add_lt_add_left (by omega) _
      rw [h.next]; exact Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _)
    refine ⟨w, hw', ?_⟩
    have first_ : news[0]? = some w := by
      show (match e.makes with | some _ => ws.take 1 | none => [])[0]? = some w
      rw [hm]
      show (ws.take 1)[0]? = some w
      rw [List.getElem?_take]; exact hw'
    have at_ : atFrom p₀ news p₀ = some w := (atFrom_add p₀ news 0).trans first_
    rw [unk, atFrom_below lt, at_]
  obtain ⟨knows, closed'⟩ := gained_knows (G := G) (K' := s'.K) h.knows h.closed (fun r hr => ⟨shape_old r hr, (unk_old r (.inl hr)).symm⟩)
    (fun r sh hr hk => by
      rw [shape'] at hr
      rw [unk]
      split at hr
      · next sh' hs =>
        cases hr
        obtain ⟨i, rfl, hi⟩ := atFrom_some hs
        have lt : i < us.length := by rw [usLen]; exact (List.getElem?_eq_some_iff.1 hi).1
        have hu : us[i]? = some us[i] := List.getElem?_eq_getElem lt
        exact ⟨us[i], by rw [atFrom_add, hu], shape_any (has i sh us[i] hi hu)⟩
      · next hn =>
        rw [atFrom_none usLen.symm hn]
        split at hr
        · next sh' hs =>
          cases hr
          obtain ⟨i, rfl, hi⟩ := atFrom_some hs
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
          have lt : i < news.length := by rw [newsLen, ← newShapesLen]; exact hlt
          have hu : news[i]? = some news[i] := List.getElem?_eq_getElem lt
          exact ⟨news[i], by rw [atFrom_add, hu], by rw [List.getElem_replicate]; exact .any _ (LanguageValue.isLanguageValue _)⟩
        · rw [hk] at hr; cases hr)
    (fun r hr => by
      rw [shape'] at hr
      rw [unk]
      split at hr
      · cases hr
      · next hn =>
        rw [atFrom_none usLen.symm hn]
        split at hr
        · cases hr
        · next hn' => rw [atFrom_none (newShapesLen.trans newsLen.symm) hn']; exact h.knows.known r hr)
    rfl rfl rfl (fun _ _ => rfl) (fun _ => rfl) shares' stays' rfl
  have lenParts : shapes.length = parts.length := partsLen.symm
  have lt (r : Nat) (hr : r < n) : r < size := Nat.lt_of_lt_of_le hr h.size
  have since : Since first size s.passes F G Φ Φ' := by
    refine ⟨addr, fun _ _ => rfl, fun r hr => ?_, fun r hr hs => by rw [sh, ite_eq_left hr, hs]; rfl, fun t c ht => left.more t c (h.heapWith_more gone t c ht), fun t c ht => ?_⟩
    · by_cases le' : opaqueFrom ≤ r
      · exact unk_old r (.inl (h.values r le' hr))
      · exact unk_old r (.inr (Nat.not_le.1 le'))
    · rcases left.new t c ht with ht | big
      · exact h.heapWith_new (fun r hr => (above_ r hr).1) t c ht
      · exact .inr (Nat.le_trans h.bigger big)
  have valueOld {i : Nat} {t : Thing} (ht : s.things[i]? = some t) : G.val (.sym (opaqueFrom + t.value)) = F.val (.sym (opaqueFrom + t.value)) :=
    (agree.sym _ (.inl (h.values _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (h.known_thing ht) _)))).symm
  have inEnv {v : Val sorts} {m : Nat} {ds : List Data} (hv : v = .sym (s.next + m)) (hm : parts[m]? = some (.content ds)) :
      ∃ m, v = .sym (unknownsFrom + m) ∧ (env ++ parts)[m]? = some (.content ds) := by
    refine ⟨env.length + m, by rw [hv, h.next, Nat.add_assoc], ?_⟩
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hm
  obtain ⟨A₁, left₁, left₂, left₃, left₄⟩ := left.things
  let found (j : Nat) := changedAs e c j
  have found_some {j : Nat} {l : Nat × Nat} (hf : found j = some l) : l ∈ e.leaves ∧ c.things[l.1]? = some j := by
    refine ⟨List.mem_of_find?_eq_some hf, ?_⟩
    have := List.find?_some hf
    revert this
    cases c.things[l.1]? with
    | none => intro h; cases h
    | some k => intro h; rw [Nat.beq_eq.mp h]
  have found_none {j : Nat} (hf : found j = none) {l : Nat × Nat} (hl : l ∈ e.leaves) : c.things[l.1]? ≠ some j := fun hk => by
    have := List.find?_eq_none.1 hf l hl
    rw [hk] at this; exact this (Nat.beq_refl j)
  -- where each thing is now
  let A₂ (j : Nat) : List Nat := if j < s.things.length then (match found j with | some l => A₁ l.1 | none => A j) else A₁ e.things.length
  have get {j : Nat} {t : Thing} (ht : s'.things[j]? = some t) :
      (∃ t₀, s.things[j]? = some t₀ ∧ t = changedThing e c bs j t₀) ∨
        (∃ k, e.makes = some k ∧ j = s.things.length ∧ t = { value := s.passes, kind := k, content := match bs with | b :: _ => b.val.val | [] => .undefined }) := by
    have ht : (s.things.mapIdx (changedThing e c bs) ++ (match e.makes with | some kind => [({ value := s.passes, kind, content := match bs with | b :: _ => b.val.val | [] => .undefined } : Thing)] | none => []))[j]? = some t := ht
    rcases getElem?_either ht with old_ | ⟨i, rfl, new_⟩
    · rw [List.getElem?_mapIdx] at old_
      obtain ⟨t₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 old_
      exact .inl ⟨t₀, h₀, rfl⟩
    · refine .inr ?_
      cases hm : e.makes with
      | none => rw [hm] at new_; cases new_
      | some k =>
        rw [hm] at new_
        cases i with
        | zero => cases new_; exact ⟨k, rfl, by rw [List.length_mapIdx, Nat.add_zero], rfl⟩
        | succ i => cases new_
  have value_same (j : Nat) (t : Thing) : (changedThing e c bs j t).value = t.value ∧ (changedThing e c bs j t).kind = t.kind := by
    unfold changedThing
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have count' {j : Nat} (hj : j < s'.things.length) : j < s.things.length ∨ (e.makes.isSome = true ∧ j = s.things.length) := by
    obtain ⟨t, ht⟩ : ∃ t, s'.things[j]? = some t := ⟨_, List.getElem?_eq_getElem hj⟩
    rcases get ht with ⟨t₀, h₀, _⟩ | ⟨k, hm, e', _⟩
    · exact .inl (List.getElem?_eq_some_iff.1 h₀).1
    · exact .inr ⟨by rw [hm]; rfl, e'⟩
  have place {j : Nat} (hj : j < s'.things.length) :
      (∃ i, e.Touches i ∧ A₂ j = A₁ i ∧ ((c.things[i]? = some j ∧ i < e.things.length) ∨ (i = e.things.length ∧ j = s.things.length))) ∨
        (j < s.things.length ∧ (∀ l ∈ e.leaves, c.things[l.1]? ≠ some j) ∧ A₂ j = A j) := by
    rcases count' hj with lt' | ⟨made, rfl⟩
    · cases hf : found j with
      | some l =>
        obtain ⟨hl, hk⟩ := found_some hf
        refine .inl ⟨l.1, .inl ⟨l, hl, rfl⟩, by show (if j < s.things.length then _ else _) = _; rw [ite_eq_left lt', hf], .inl ⟨hk, ?_⟩⟩
        rw [← hb.nodup.2]; exact (List.getElem?_eq_some_iff.1 hk).1
      | none => exact .inr ⟨lt', fun l hl => found_none hf hl, by show (if j < s.things.length then _ else _) = _; rw [ite_eq_left lt', hf]⟩
    · exact .inl ⟨e.things.length, .inr ⟨made, rfl⟩, by show (if s.things.length < s.things.length then _ else _) = _; rw [ite_eq_right (Nat.lt_irrefl _)], .inr ⟨rfl, rfl⟩⟩
  -- what a thing has that the piece touched was of things that the caller gave it for that, or is new
  have from_ {a : Nat} (own : ownOf e c A a) : ∃ k, k < s.things.length ∧ q.mayChange k = true ∧ a ∈ A k ∧ ∃ l ∈ e.leaves, c.things[l.1]? = some k := by
    obtain ⟨l, hl, k, hk, ha⟩ := own
    obtain ⟨lt', may⟩ := leafThing hl hk
    exact ⟨k, lt', may, ha, l, hl, hk⟩
  have noData' {j : Nat} (hj : j < s.things.length) {a : Nat} (ha : a ∈ A j) : Φ' a = none := by
    cases hΦ : Φ' a with
    | none => rfl
    | some x =>
      rcases left.new a x hΦ with old' | big
      · unfold heapWith at old'
        split at old'
        · next hg =>
          obtain ⟨y, hy, e'⟩ := List.any_eq_true.1 hg
          exact absurd (Nat.beq_eq.mp e') (placed.small j hj a ha y (above_ y hy).2.1)
        · rw [placed.data j hj a ha] at old'; cases old'
      · exact absurd (placed.there j hj a ha) (Nat.not_lt.2 big)
  have data' {j : Nat} (hj : j < s'.things.length) {a : Nat} (ha : a ∈ A₂ j) : Φ' a = none := by
    rcases place hj with ⟨i, hi, e', _⟩ | ⟨lt', _, e'⟩
    · rw [e'] at ha; exact (left₃ i hi a ha).2.2
    · rw [e'] at ha; exact noData' lt' ha
  have things' : Placed W B G Φ' τ (env ++ parts) s'.store.size s'.things A₂ := by
    refine ⟨fun j t ht => ?_, fun j hj a ha => ?_, fun j hj a ha => data' hj ha, fun j hj a ha r hr e' => ?_, fun i j hi hj ne a ha hb' => ?_⟩
    · rcases get ht with ⟨t₀, h₀, rfl⟩ | ⟨k, hm, rfl, rfl⟩
      · have lt' := (List.getElem?_eq_some_iff.1 h₀).1
        cases hf : found j with
        | some l =>
          obtain ⟨hl, hk⟩ := found_some hf
          obtain ⟨t₁, kd, es, ht₁, hkd, hr, holds⟩ := left₁ l hl
          obtain ⟨j', t', v, w, m, hj', ht', hv, hv', hkind, -⟩ := hb.thing ht₁
          cases hk.symm.trans hj'
          cases h₀.symm.trans ht'
          obtain ⟨b, m', hb', hv'', hm'⟩ := content_built W.protos fs hp size s.next hr
          have is : changedThing e c bs j t₀ = { t₀ with content := b.val.val } := by
            unfold changedThing
            rw [show changedAs e c j = some l from hf]
            dsimp only
            rw [show bs[l.2]? = some b from hb']
          have small : t₁.value < opaqueFrom := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hv).1 ePasses
          have value : F'.val (.sym (opaqueFrom + t₁.value)) = F.val (.sym (opaqueFrom + t₀.value)) := by
            rw [F'.val_sym_unknown (r := opaqueFrom + t₁.value) (w := F.lang v) (by show (S.unknown _).map F.lang = _; rw [sUnknown, valueAt_passes _ _ small, hv]; rfl)]
            show F.val v.val = _
            rw [hv']
          rw [is]
          refine ⟨kd, es, by rw [← hkind]; exact hkd, inEnv hv'' hm', ?_⟩
          show kd.holds B W.protos Φ' τ.cell? (G.val (.sym (opaqueFrom + t₀.value))) (A₂ j) es
          rw [valueOld h₀, ← value, show A₂ j = A₁ l.1 by show (if j < s.things.length then _ else _) = _; rw [ite_eq_left lt', hf]]
          exact holds
        | none =>
          obtain ⟨kd, es, hkd, hd, holds⟩ := placed.holds j t₀ h₀
          have is : changedThing e c bs j t₀ = t₀ := by
            unfold changedThing
            rw [show changedAs e c j = none from hf]
          rw [is]
          refine ⟨kd, es, hkd, hd.imp fun m hm => ⟨hm.1, getElem?_left hm.2⟩, ?_⟩
          rw [valueOld h₀, show A₂ j = A j by show (if j < s.things.length then _ else _) = _; rw [ite_eq_left lt', hf]]
          refine kd.same (fun t c ht => left.more t c (h.heapWith_more gone t c ht)) (fun a ha => ?_) holds
          refine left.rest a (placed.there j lt' a ha) (fun r hr => ?_) fun own => ?_
          · exact placed.small j lt' a ha _ (inside_ r (ch.within r hr))
          · obtain ⟨k, lt'', _, ha', l, hl, hk⟩ := from_ own
            exact placed.once k j lt'' lt' (fun e' => found_none hf hl (by rw [← e']; exact hk)) a ha' ha
      · obtain ⟨kd, w, es, hkd, hw', hr, holds⟩ := left₂ k hm
        obtain ⟨b, m', hb', hv'', hm'⟩ := content_built W.protos fs hp size s.next hr
        obtain ⟨w', hw'', hu⟩ := newValue hm
        cases hw'.symm.trans hw''
        refine ⟨kd, es, hkd, ?_, ?_⟩
        · have first_ : (match bs with | b :: _ => b.val.val | [] => .undefined) = b.val.val := by
            have hb' : bs[0]? = some b := hb'
            cases hbs : bs with
            | nil => rw [hbs] at hb'; cases hb'
            | cons x xs => rw [hbs] at hb'; cases hb'; rfl
          exact inEnv (first_.trans hv'') hm'
        · show kd.holds B W.protos Φ' τ.cell? (G.val (.sym p₀)) (A₂ s.things.length) es
          rw [G.val_sym_unknown hu, show A₂ s.things.length = A₁ e.things.length by show (if s.things.length < s.things.length then _ else _) = _; rw [ite_eq_right (Nat.lt_irrefl _)]]
          exact holds
    · rcases place hj with ⟨i, hi, e', _⟩ | ⟨lt', _, e'⟩
      · rw [e'] at ha; exact (left₃ i hi a ha).2.1
      · rw [e'] at ha; exact Nat.lt_of_lt_of_le (placed.there j lt' a ha) real
    · by_cases hs : r < size
      · rw [addr r hs] at e'
        rcases place hj with ⟨i, hi, eA, _⟩ | ⟨lt', _, eA⟩
        · rw [eA] at ha
          rcases (left₃ i hi a ha).1 with own | big
          · obtain ⟨k, lt'', _, ha', _⟩ := from_ own
            exact placed.small k lt'' a ha' r hs e'
          · exact absurd (old r hs) (Nat.not_lt.2 (by rw [e']; exact big))
        · rw [eA] at ha; exact placed.small j lt' a ha r hs e'
      · rw [size_] at hr
        obtain ⟨m, rfl⟩ : ∃ m, r = size + m := ⟨r - size, by omega⟩
        have hm : to[m]? = some (to[m]'(by omega)) := List.getElem?_eq_getElem _
        have some_ := toThere _ (List.mem_of_getElem? hm)
        rw [addr_new hm] at e'
        rw [show (to[m]'(by omega) : Ref) = a from e', data' hj ha] at some_; cases some_
    · have apart_ {i j : Nat} (hi : i < s.things.length) (none_ : ∀ l ∈ e.leaves, c.things[l.1]? ≠ some i) {m : Nat} (hm : e.Touches m) {a : Nat} (ha : a ∈ A i) (hb' : a ∈ A₁ m) : False := by
        rcases (left₃ m hm a hb').1 with own | big
        · obtain ⟨k, lt'', _, ha', l, hl, hk⟩ := from_ own
          exact placed.once i k hi lt'' (fun e' => none_ l hl (by rw [e']; exact hk)) a ha ha'
        · exact absurd (placed.there i hi a ha) (Nat.not_lt.2 big)
      rcases place hi with ⟨m, hm, eA, wm⟩ | ⟨lt', none_, eA⟩ <;> rcases place hj with ⟨m', hm', eA', wm'⟩ | ⟨lt'', none_', eA'⟩
      · rw [eA] at ha; rw [eA'] at hb'
        refine left₄ m m' hm hm' (fun e' => ne ?_) a ha hb'
        subst e'
        rcases wm with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases wm' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
        · exact Option.some.inj (h₁.symm.trans h₃)
        · exact absurd h₃ (Nat.ne_of_lt h₂)
        · exact absurd h₁ (Nat.ne_of_lt h₄)
        · rw [h₂, h₄]
      · rw [eA] at ha; rw [eA'] at hb'; exact apart_ (j := j) lt'' none_' hm hb' ha
      · rw [eA] at ha; rw [eA'] at hb'; exact apart_ (j := j) lt' none_ hm' ha hb'
      · rw [eA] at ha; rw [eA'] at hb'; exact placed.once i j lt' lt'' ne a ha hb'
  refine ⟨G, ?_, agree, since, ?_⟩
  · exact {
      knows
      closed := closed'
      both := rfl
      unsaid := fun _ _ => rfl
      secret := fun _ => rfl
      under := ⟨rfl, rfl, h.under.agent.trans (addr _ (Nat.lt_of_lt_of_le agent (Nat.le_trans h.above h.size))).symm, filled, trivial⟩
      bigger := Nat.le_trans h.bigger real
      rest := fun t ht no notOwn => by
        refine (left.rest t (Nat.lt_of_lt_of_le ht h.bigger) (fun r₀ hr₀ e => ?_) fun ⟨l, hl, k, hk, ha⟩ => ?_).trans (h.rest t ht (fun r hr => ?_) notOwn)
        · have free := hb.free r₀ hr₀
          have unfixed : F.fixed (S.addr r₀) = false := by
            cases hf : F.fixed (S.addr r₀) with
            | false => rfl
            | true => rw [fixes _ hf] at free; cases free
          have small : (S.addr r₀ : Nat) < size := inside_ r₀ (ch.within r₀ hr₀)
          rcases Nat.lt_or_ge (S.addr r₀) n with lt' | ge
          · by_cases hm : (S.addr r₀ : Nat) ∈ q.mine
            · exact no _ hm (by rw [addr _ small]; exact e)
            · rw [h.stays _ lt' hm] at unfixed; cases unfixed
          · exact absurd ht (Nat.not_lt.2 (by rw [← e]; exact h.high _ ge unfixed))
        · obtain ⟨lt', may⟩ := leafThing hl hk
          rcases mayOwn k lt' may t ha with own | big
          · exact notOwn own
          · exact absurd ht (Nat.not_lt.2 big)
        · rw [← addr r (lt r (h.within r hr))]; exact no r hr
      within := h.within
      low := fun r hr => by rw [addr r (lt r hr)]; exact h.low r hr
      stays := fun r hr hm => by rw [fixed, ite_eq_left (lt r hr), h.stays r hr hm]; rfl
      high := fun r hr free => by
        rw [fixed] at free
        split at free
        · next hs => rw [addr r hs]; exact h.high r hr (Bool.or_eq_false_iff.1 free).1
        · next big =>
          have big' : size + to.length ≤ r := Nat.le_of_not_lt fun hl => by rw [Nat.blt_eq.mpr hl] at free; cases free
          obtain ⟨k, rfl⟩ : ∃ k, r = size + to.length + k := ⟨r - (size + to.length), by omega⟩
          rw [addr_later]; exact Nat.le_trans (Nat.le_trans h.bigger real) (Nat.le_add_right _ _)
      owned := fun r hr fixed_ => by
        have up {t : Nat} (ht : (Φ t).isSome = true) : (Φ' t).isSome = true := by
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ht
          rw [left.more t c (h.heapWith_more gone t c hc)]; rfl
        rw [fixed] at fixed_
        split at fixed_
        · next hs =>
          rw [addr r hs]
          rcases Bool.or_eq_true_iff.1 fixed_ with hf | hg
          · exact up (h.owned r hr hf)
          · have hg : r ∈ gone := List.contains_iff_mem.1 hg
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (above_ r hg).2.2
            have hr := h.under.store.cells r
            have hr : AtFilled F r (s.store.cell? r) (Store.cell? d.store (F.addr r)) := hr
            rw [hc] at hr
            cases hd : Store.cell? d.store (F.addr r) with
            | none => rw [hd] at hr; cases hr
            | some e => rw [left.more _ e ((heapWith_gone hg).trans hd)]; rfl
        · next big =>
          have small := Nat.blt_eq.mp fixed_
          obtain ⟨j, rfl⟩ : ∃ j, r = size + j := ⟨r - size, by omega⟩
          have hj : to[j]? = some (to[j]'(by omega)) := List.getElem?_eq_getElem _
          rw [addr_new hj]; exact toThere _ (List.mem_of_getElem? hj)
      size := by rw [size_]; exact Nat.le_trans h.size (Nat.le_add_right _ _)
      above := h.above
      ground := groundG
      stands := fun i e he => by
        have up {v : Val sorts} (hs : Stands B W.protos Φ v e) : Stands B W.protos Φ' v e := (hs.more (h.heapWith_more gone)).more left.more
        rcases getElem?_either he with old_ | ⟨j, rfl, new_⟩
        · have small : i < env.length := (List.getElem?_eq_some_iff.1 old_).1
          have small' : unknownsFrom + i < s.next := by rw [h.next]; exact Nat.add_lt_add_left small _
          obtain ⟨hs, hm⟩ := h.stands i e old_
          refine ⟨fun hk => ?_, fun hk => ?_⟩
          · have hk : (s.K.shape (unknownsFrom + i)).isSome = true := by
              rw [shape', atFrom_below small'] at hk
              have no : atFrom p₀ newShapes (unknownsFrom + i) = none := by
                unfold atFrom
                split
                · refine List.getElem?_eq_none ?_
                  have : p₀ + more ≤ unknownsFrom := by rw [← opaque_twice, Nat.add_assoc]; exact Nat.add_le_add_left most _
                  omega
                · rfl
              rw [no] at hk; exact hk
            have := hs hk
            rw [agree.sym _ (.inl hk)] at this; exact up this
          · have := hm hk
            have same : F.val (mark (unknownsFrom + i)) = G.val (mark (unknownsFrom + i)) := by
              simp only [Facts.mark, Filling.val, Filling.behind]; rfl
            rw [same] at this; exact up this
        · refine ⟨fun _ => ?_, fun hk => ?_⟩
          · have small : j < us.length := by rw [usLen, ← partsLen]; exact (List.getElem?_eq_some_iff.1 new_).1
            have hu : us[j]? = some us[j] := List.getElem?_eq_getElem small
            have num : unknownsFrom + (env.length + j) = s.next + j := by rw [h.next, Nat.add_assoc]
            rw [num, G.val_sym_unknown (r := s.next + j) (w := us[j]) (by rw [unk, atFrom_add, hu])]
            exact stands j us[j] e hu new_
          · exact absurd (h.marks _ hk).2 (Nat.not_lt.2 (by rw [h.next, ← Nat.add_assoc]; exact Nat.le_add_right _ _))
      next := by show s.next + shapes.length = _; rw [h.next, List.length_append, lenParts, Nat.add_assoc]
      known := fun r hr => by
        rw [shape'] at hr
        split at hr
        · next s₀ hs =>
          obtain ⟨i, rfl, hi⟩ := atFrom_some hs
          have := (List.getElem?_eq_some_iff.1 hi).1
          exact .inl ⟨Nat.le_trans (by rw [h.next]; exact Nat.le_add_right _ _) (Nat.le_add_right _ _), Nat.add_lt_add_left this _⟩
        · split at hr
          · next s₀ hs =>
            obtain ⟨i, rfl, hi⟩ := atFrom_some hs
            have := (List.getElem?_eq_some_iff.1 hi).1
            rw [newShapesLen] at this
            refine .inr ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), ?_⟩
            show p₀ + i < opaqueFrom + (s.passes + more)
            rw [← Nat.add_assoc]; exact Nat.add_lt_add_left this _
          · rcases h.known r hr with this | this
            · exact .inl ⟨this.1, Nat.lt_of_lt_of_le this.2 (Nat.le_add_right _ _)⟩
            · exact .inr ⟨this.1, Nat.lt_of_lt_of_le this.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
      marks := fun r hr => by have := h.marks r hr; exact ⟨this.1, Nat.lt_of_lt_of_le this.2 (Nat.le_add_right _ _)⟩
      solid := fun r hr => by
        have hn : r < n := Nat.lt_of_lt_of_le hr h.above
        exact sharesOld r (lt r hn) (h.solid r hr) fun hm => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hn (above_ r hm).1)
      heap := left.heap
      apart := fun r hr => by
        rw [sh] at hr
        split at hr
        · next hs =>
          obtain ⟨h₁, h₂⟩ := Bool.or_eq_false_iff.1 hr
          rw [addr r hs]; exact noData r hs h₁ fun hm => by rw [List.contains_iff_mem.2 hm] at h₂; cases h₂
        · next big =>
          have big' : size + to.length ≤ r := Nat.le_of_not_lt fun hl => by
            unfold atFrom at hr
            rw [ite_eq_left (Nat.le_of_not_lt big), List.getElem?_eq_getElem (by omega)] at hr
            cases hr
          obtain ⟨k, rfl⟩ : ∃ k, r = size + to.length + k := ⟨r - (size + to.length), by omega⟩
          rw [addr_later]
          cases hΦ : Φ' (τ.size + k) with
          | none => rfl
          | some c =>
            have := left.heap _ c hΦ
            rw [show τ.cell? (τ.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _)] at this; cases this
      bare := h.bare
      passes := Nat.le_trans h.passes (Nat.le_add_right _ _)
      most
      count := by
        show q.things.length ≤ (s.things.mapIdx (changedThing e c bs) ++ _).length
        rw [List.length_append, List.length_mapIdx]; exact Nat.le_trans h.count (Nat.le_add_right _ _)
      values := fun r h₁ h₂ => by
        by_cases old' : r < p₀
        · rw [shape_old r (h.values r h₁ old')]; exact h.values r h₁ old'
        · obtain ⟨i, rfl⟩ : ∃ i, r = p₀ + i := ⟨r - p₀, by omega⟩
          have hi : i < more := by
            have h₂ : p₀ + i < opaqueFrom + (s.passes + more) := h₂
            rw [← Nat.add_assoc] at h₂; exact Nat.lt_of_add_lt_add_left h₂
          have lt' : p₀ + i < s.next := by
            have : p₀ + more ≤ unknownsFrom := by rw [← opaque_twice, Nat.add_assoc]; exact Nat.add_le_add_left most _
            rw [h.next]; omega
          rw [shape', atFrom_below lt', atFrom_add, List.getElem?_replicate, ite_eq_left hi]; rfl
      known_thing := fun {i t} ht => by
        show t.value < s.passes + more
        rcases get ht with ⟨t₀, h₀, rfl⟩ | ⟨k, hm, _, rfl⟩
        · rw [(value_same i t₀).1]; exact Nat.lt_of_lt_of_le (h.known_thing h₀) (Nat.le_add_right _ _)
        · show s.passes < s.passes + match e.makes with | some _ => 1 | none => 0
          rw [hm]; exact Nat.lt_succ_self _
      things := by
        refine ⟨A₂, things', fun j hj may a ha => ?_⟩
        rcases place hj with ⟨i, hi, eA, _⟩ | ⟨lt', _, eA⟩
        · rw [eA] at ha
          rcases (left₃ i hi a ha).1 with own | big
          · obtain ⟨k, lt'', may', ha', _⟩ := from_ own
            exact mayOwn k lt'' may' a ha'
          · exact .inr (Nat.le_trans h.bigger big)
        · rw [eA] at ha; exact mayOwn j lt' may a ha }
  · show Val.completion n%"normal" (G.val (match e.makes with | some _ => .sym (opaqueFrom + s.passes) | none => match buildEach W.protos size s.next fs with | b :: _ => b.val.val | [] => .undefined)) (.enum n%"empty") = _
    unfold returned
    cases hm : e.makes with
    | some i =>
      obtain ⟨w, hw', hu⟩ := newValue hm
      show Val.completion n%"normal" (G.val (.sym p₀)) _ = _
      rw [G.val_sym_unknown hu]
      cases ws with
      | nil => cases hw'
      | cons w' ws => cases hw'; rfl
    | none =>
      rw [vals]
      show Val.completion n%"normal" (G.val (match buildEach W.protos size s.next fs with | b :: _ => b.val.val | [] => .undefined)) (.enum n%"empty") = _
      cases buildEach W.protos size s.next fs <;> rfl

end

end Facts.Pieces
