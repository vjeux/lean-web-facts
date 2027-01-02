import Facts.PiecesForms

/-!
# The real run does what the small program says

What `check` says yes to is so for all data (`pieces_right`, spec 031 DEC-3, DEC-4). A real run that is at the place where a piece begins stays at the places of the plan, from one node to the next
one. Where a piece is called, the real run is at the place where that one begins, for which all of this is known already, since the small program takes less steps there.
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

section
variable {p : Profile} {answers : Answers}

/-! ## What is below a call -/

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

theorem onto_nil_append {M : Model} (to : Nat) (below : List (Frame M.toSorts)) : ∀ fs : List (Frame M.toSorts), onto to [] fs ++ below = onto to below fs
  | [] => rfl
  | .alg a pc L d :: fs | .resumed c d :: fs => by
    have := onto_nil_append to below fs
    simp only [onto, List.cons_append, this]

/-- The activations of a call on those of its caller, with what is below the caller. -/
theorem onto_call {M : Model} (to dd : Nat) (below own rest : List (Frame M.toSorts)) (a : AlgId) (pc : Nat) (L : Array (Val M.toSorts)) (d : Nat) :
    onto to below (onto dd [] own ++ .alg a pc L d :: rest) = onto dd (.alg a pc L (toward to rest d) :: onto to below rest) own := by
  rw [onto_append]; exact onto_nil_append dd _ _

theorem onto_twice {M : Model} (to dd : Nat) (below : List (Frame M.toSorts)) : ∀ fs : List (Frame M.toSorts), onto to below (onto dd [] fs) = onto to below fs
  | [] => rfl
  | .alg a pc L d :: fs | .resumed c d :: fs => by
    have := onto_twice to dd below fs
    cases fs with
    | nil => rfl
    | cons f fs => cases f <;> simp only [onto, toward] at this ⊢ <;> rw [this]

/-! ## The end of a piece -/

/-- A cell that has values in the place of its unknowns is at the same address of the real store, when what the unknowns are is as before. -/
theorem of_cellWith {F G T : Filling sorts} {r r' : Ref} {c d e : Cell} (h : CellFilled G r' d e) (same : sameCell (cellWith T c) d = true) {K : Knowledge sorts} {m : Nat} (hA : Agree K m F (G.comp T))
    (hc : withinCell K m c = true) (hF : ∀ r t, F.unsaid r t = false) (sF : ∀ r, F.secret r = false) (hG : ∀ r t, G.unsaid r t = false) (sG : ∀ r, G.secret r = false)
    (keys : ∀ p ∈ c.props.toList, F.sharesKey p.1 = false) : CellFilled F r c e := by
  obtain ⟨k, f, el, pr, bi, su⟩ := sameCell_spec same
  simp only [withinCell, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := hc
  refine ⟨h.kind.trans k.symm, ?_, ?_, .of_others keys ?_, ?_, ?_, keys⟩
  · rw [others_none (F.hidden_none (sF r)), others_none (F.hidden_none (sF r))]
    have := h.fields
    rw [others_none (G.hidden_none (sG r')), others_none (G.hidden_none (sG r')), ← f] at this
    rw [this, hA.fields h₁]; exact (Filling.comp_fields G T c.fields).symm
  · rw [h.elems, ← el, hA.map h₂]; exact (Filling.comp_map G T c.elems.toList).symm
  · rw [others_none (isNamed_none (hF r)), others_none (isNamed_none (hF r)), h.props.all (hG r'), ← pr]
    show (c.props.toList.map fun p => (T.key p.1, T.property p.2)).map _ = _
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨hk, hv⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h₃ p hp)
    show (G.key (T.key p.1), G.property (T.property p.2)) = (F.key p.1, F.property p.2)
    rw [hA.key hk, hA.property hv, Filling.comp_key, Filling.comp_property]
  · have := h.bindings
    rw [others_none (hG r'), others_none (hG r'), ← bi] at this
    rw [others_none (hF r), others_none (hF r), this]
    show (c.bindings.toList.map fun p => (p.1, T.binding p.2)).map _ = _
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    show (p.1, G.binding (T.binding p.2)) = (p.1, F.binding p.2)
    rw [hA.binding (List.all_eq_true.1 h₄ p hp), Filling.comp_binding]
  · rw [h.suspended, ← su]
    show (c.suspended.map T.frame).map _ = _
    rw [List.map_map]
    refine List.map_congr_left fun f hf => ?_
    show G.frame (T.frame f) = F.frame f
    rw [hA.frame (List.all_eq_true.1 h₅ f hf), Filling.comp_frame]

variable {W : World p answers} {B : Filling sorts}

/-- What the check has found out about where a piece begins. -/
structure Good (W : World p answers) (q : Piece) : Prop where
  whole : Whole W.agent (q.sit W)
  changes : Changes W q
  pops : q.pops ≤ q.context.length
  /-- The value of a thing is one of those that are passed on. -/
  things : ∀ {i : Nat} {t : Thing}, q.things[i]? = some t → t.value < q.passes

/-- Where the run with unknowns is at the end of a piece, the real one leaves what the plan says. -/
theorem At.leaves {q : Piece} {Own : Nat → Prop} {first : Store} {Φ₀ Φ : Heap} {F₀ F : Filling sorts} {s : Sit} {env : List Data} {d : Config (withAnswers p answers) nobody}
    (h : At W B q Own first (storeOf W q).size Φ s env F d) (since : Since first (storeOf W q).size q.passes F₀ F Φ₀ Φ) (proto : W.protos.isIn W.ground.store.size = true) (good : Good W q)
    (makes : q.makes = none) {outs : List Made} (count : outs.length = q.outs) (there : madeThere W s.K s.store (storeOf W q).size outs = true)
    (changes : ∀ c ∈ q.changes, hasCell s.store c.1 (cellWith (given ((outs.drop 1).map Made.value)) c.2) = true)
    (leaves : ∀ l ∈ q.leaves, ∃ t t' v, q.things[l.1]? = some t ∧ s.things[l.1]? = some t' ∧ outs[l.2]? = some (.val v) ∧ t.value = t'.value ∧ t.kind = t'.kind ∧ v.val = t'.content)
    {rs : List Data} (hr : madeData env outs = some rs) :
    Left W B q Own F₀ first Φ₀ (heapWith F (madeCells outs) d.store Φ) d.store (outs.map fun x => F.lang x.value) rs := by
  have ch := good.changes
  have small : (storeOf W q).size ≤ opaqueFrom := good.whole.size
  have most : q.passes ≤ opaqueFrom := good.whole.passes
  have above_ := all_above there
  obtain ⟨size, each⟩ := h.all_made proto there hr (gone := madeCells outs) fun _ h => h
  let n := (storeOf W q).size
  let T := given ((outs.drop 1).map Made.value)
  let ws : List Lang := outs.map fun x => F.lang x.value
  have outsLen : ((outs.drop 1).map Made.value).length = (List.replicate (q.outs - 1) Shape.any).length := by rw [List.length_map, List.length_drop, List.length_replicate, count]
  have hA : Agree (knownOuts q) n (leaving F₀ ws) (F.comp T) := by
    refine ⟨fun r hr => (since.addr r hr).symm, fun r hr => ?_, fun r hr => ?_, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    · rw [Filling.comp_sym]
      cases hT : T.unknown r with
      | some v =>
        obtain ⟨i, rfl, hi⟩ := atFrom_some hT
        have hw : (ws.drop 1)[i]? = some (F.lang v) := by
          rw [← List.map_drop, List.getElem?_map]
          rw [List.getElem?_map] at hi
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hi
          rw [hx]; rfl
        rw [T.val_sym_unknown hT, (leaving F₀ ws).val_sym_unknown (w := F.lang v) (by
          show (if unknownsFrom ≤ unknownsFrom + i then (ws.drop 1)[unknownsFrom + i - unknownsFrom]? else F₀.unknown _) = _
          rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hw)]; rfl
      | none =>
        rw [T.val_sym hT]
        show _ = F.val (.sym r)
        have hT' : atFrom unknownsFrom ((outs.drop 1).map Made.value) r = none := hT
        have inside_ : r < opaqueFrom + q.passes := by
          rcases hr with hr | hr
          · rcases shapeAt_where hr with ⟨h₁, h₂⟩ | ⟨_, h₂⟩
            · unfold atFrom at hT'
              rw [ite_eq_left h₁, List.getElem?_eq_none_iff, outsLen] at hT'
              omega
            · exact h₂
          · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hr small) (Nat.le_add_right _ _)
        have nl : ¬ unknownsFrom ≤ r := Nat.not_le.2 (Nat.lt_of_lt_of_le inside_ (by rw [← opaque_twice]; exact Nat.add_le_add_left most _))
        have same : F.unknown r = F₀.unknown r := since.passes r inside_
        have left_ : (leaving F₀ ws).unknown r = F₀.unknown r := ite_eq_right nl
        cases hu : F₀.unknown r with
        | some w => rw [(leaving F₀ ws).val_sym_unknown (left_.trans hu), F.val_sym_unknown (same.trans hu)]
        | none =>
          have lt : r < n := by
            rcases hr with hr | hr
            · exfalso
              rcases shapeAt_where hr with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
              · exact nl h₁
              · exact h.knows.unknown_ne r (h.values r h₁ (Nat.lt_of_lt_of_le h₂ (Nat.add_le_add_left h.passes _))) (same.trans hu)
            · exact hr
          rw [(leaving F₀ ws).val_sym (left_.trans hu), F.val_sym (same.trans hu), since.addr r lt]; rfl
    · have lt : r < n := Nat.blt_eq.mp hr
      exact (since.marks r lt).symm
  exact {
    bigger := h.bigger
    rest := fun t ht no notOwn => h.rest t ht (fun r hr => by rw [since.addr r (h.within r hr)]; exact no r hr) notOwn
    more := fun t c ht => h.heapWith_more _ t c (since.more t c ht)
    heap := h.heapWith_there _
    new := fun t c ht => (h.heapWith_new (fun r hr => (above_ r hr).1) t c ht).elim (since.new t c) .inr
    size := by rw [List.length_map]; exact size.symm
    stands := fun i w r hw hr' => by
      rw [List.getElem?_map] at hw
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      exact each i r x hr' hx
    changed := fun c hc => by
      have lt := (ch.there c hc).1
      have here := changes c hc
      unfold hasCell at here
      split at here
      case h_2 => cases here
      next d' hd =>
      have there_ := h.under.store.cells c.1
      have there_ : AtFilled F c.1 (s.store.cell? c.1) (Store.cell? d.store (F.addr c.1)) := there_
      rw [hd] at there_
      cases he : Store.cell? d.store (F.addr c.1) with
      | none => rw [he] at there_; cases there_
      | some e =>
        rw [he] at there_
        cases there_
        next there_ =>
        refine ⟨e, by rw [← since.addr c.1 lt]; exact he, of_cellWith there_ here hA (ch.there c hc).2.2 (fun _ _ => rfl) (fun _ => rfl) h.unsaid h.secret fun p hp => ?_⟩
        obtain ⟨k, v⟩ := p
        cases k with
        | str => rfl
        | sym t =>
          have inCell := (ch.there c hc).2.2
          simp only [withinCell, Bool.and_eq_true] at inCell
          have lt : (t : Nat) < n := Nat.blt_eq.mp (Bool.and_eq_true_iff.1 (List.all_eq_true.1 inCell.1.1.2 _ hp)).1
          have same := (sameCell_spec here).2.2.2.1
          have hk := there_.keys (.sym t, T.property v) (by rw [← same]; exact List.mem_map.2 ⟨(.sym t, v), hp, rfl⟩)
          have hk : F.shared t = false := hk
          show F₀.shared t = false
          cases hs : F₀.shared t with
          | false => rfl
          | true => rw [since.shared t lt hs] at hk; cases hk
    things := by
      obtain ⟨A, placed, own⟩ := h.things
      have touched {i : Nat} (hi : q.Touches i) : i < s.things.length ∧ q.mayChange i = true := by
        rcases hi with ⟨l, hl, rfl⟩ | ⟨hm, _⟩
        · obtain ⟨t, t', v, _, ht', _⟩ := leaves l hl
          exact ⟨(List.getElem?_eq_some_iff.1 ht').1, Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨l, hl, Nat.beq_refl _⟩))⟩
        · rw [makes] at hm; cases hm
      refine ⟨A, fun l hl => ?_, fun i hi => (by rw [makes] at hi; cases hi), fun i hi a ha => ?_, fun i j hi hj ne => placed.once i j (touched hi).1 (touched hj).1 ne⟩
      · obtain ⟨t, t', v, ht, ht', hv, hval, hkind, hc⟩ := leaves l hl
        obtain ⟨k, es, hk, ⟨m, hm, hes⟩, holds⟩ := placed.holds l.1 t' ht'
        obtain ⟨e, he, he'⟩ := madeData_get hr hv
        refine ⟨t, k, es, ht, by rw [hkind]; exact hk, ?_, ?_⟩
        · rw [he, ← he']
          show dataOf env v.val = _
          rw [hc, hm, dataOf_unknown]; exact hes
        · have same : F.val (.sym (opaqueFrom + t'.value)) = F₀.val (.sym (opaqueFrom + t.value)) := by
            obtain ⟨w, hw⟩ := h.passed ht'
            rw [← hval] at hw ⊢
            have old := since.passes (opaqueFrom + t.value) (Nat.add_lt_add_left (good.things ht) _)
            rw [F.val_sym_unknown hw, F₀.val_sym_unknown (old.symm.trans hw)]
          rw [← same]
          exact k.same (h.heapWith_more _) (fun _ _ => rfl) holds
      · obtain ⟨lt, may⟩ := touched hi
        refine ⟨own i lt may a ha, placed.there i lt a ha, ?_⟩
        unfold heapWith
        split
        · next hg =>
          obtain ⟨x, hx, e⟩ := List.any_eq_true.1 hg
          exact absurd (Nat.beq_eq.mp e) (placed.small i lt a ha x (above_ x hx).2.1)
        · exact placed.data i lt a ha }

/-! ## The theorem -/

/-- spec 031 DEC-4: what is said of a piece that leaves `rs` for the data `ds`, with room for so many contexts. Take any real run that is at the place where the piece begins, with any activations
below that make no difference, and any contexts for which there is room. It comes to the end of the piece, and the activation below gets the value. Every other cell that was there is as it was, but for
those that the piece may change, and these have in them what it says (`Left`). The things that it may change are made of the cells of `Own`. -/
def Gives (W : World p answers) (B : Filling sorts) (q : Piece) (room : Nat) (ds rs : List Data) : Prop :=
  ∀ {Own : Nat → Prop} {Φ : Heap} {F : Filling sorts} {d : Config (withAnswers p answers) nobody}, At W B q Own d.store (storeOf W q).size Φ (q.sit W) ds F d →
    ∀ (H : HostOps (withAnswers p answers)) (to : Nat) (a : AlgId) (pc : Nat) (L : Locals (withAnswers p answers)) (dst : Nat) (below : List (Frame sorts)) (more : List Ref),
      quiet (M := withAnswers p answers) W.P (.alg a pc L dst :: below) = true → room + more.length < (withAnswers p answers).limits.callDepth →
      ∃ (ws : List Lang) (τ : Store) (Φ' : Heap) (k : Nat), Left W B q Own F d.store Φ Φ' τ ws rs ∧
        ∀ (h : H.State) (m j : Nat) (cs : List H.Choice), Machine.run (k + j) W.P H (d.within H h m to (.alg a pc L dst :: below) more) cs =
          Machine.run j W.P H ⟨.alg a pc (setLocal L to (returned ws)) dst :: below, d.context.drop q.pops ++ more, d.agent, τ, h, m + k⟩ cs

/-- From a place of a piece, the real run comes to the end of the piece. -/
def Ends (W : World p answers) (B : Filling sorts) (q : Piece) (Own : Nat → Prop) (F₀ : Filling sorts) (first : Store) (Φ₀ : Heap) (rs : List Data) (s : Sit) (F : Filling sorts)
    (d : Config (withAnswers p answers) nobody) (H : HostOps (withAnswers p answers)) (to : Nat) (a : AlgId) (pc : Nat) (L : Locals (withAnswers p answers)) (dst : Nat) (below : List (Frame sorts))
    (more : List Ref) : Prop :=
  ∃ (ws : List Lang) (τ : Store) (Φ' : Heap) (k : Nat), Left W B q Own F₀ first Φ₀ Φ' τ ws rs ∧
    ∀ (h : H.State) (m j : Nat) (cs : List H.Choice), Machine.run (k + j) W.P H (startOf s F d H h m to a pc L dst below more) cs =
      Machine.run j W.P H ⟨.alg a pc (setLocal L to (returned ws)) dst :: below, (q.context.drop q.pops).map F₀.addr ++ more, d.agent, τ, h, m + k⟩ cs

/-- Where a piece calls another one, the activation that gets the value is the one below it. When there is none in this piece, it is the one below this piece. -/
theorem At.receiver {q : Piece} {Own : Nat → Prop} {first : Store} {n : Nat} {Φ : Heap} {s : Sit} {env : List Data} {G S : Filling sorts} {d : Config (withAnswers p answers) nobody}
    (h : At W B q Own first n Φ s env G d) (hw : Whole W.agent s) (none_ : s.over = none) {e : Piece} {c : Call} {rest : List (Frame sorts)}
    (hb : Begins W q e c s S rest) (pops : e.pops ≤ e.context.length) {F' : Filling sorts}
    (frames : (s.frames.take e.frames.length).map G.frame = onto (M := withAnswers p answers) (returnsTo (M := withAnswers p answers) (s.frames.take e.frames.length) 0) [] (e.frames.map F'.frame))
    (context : (s.context.take e.context.length).map G.addr = e.context.map F'.addr) (quiet₁ : isQuiet (p := p) (answers := answers) W.P rest = true) (caller : isCaller rest = true)
    (H : HostOps (withAnswers p answers)) (to : Nat) (a : AlgId) (pc : Nat) (L : Locals (withAnswers p answers)) (dst : Nat) (below : List (Frame sorts)) (more : List Ref)
    (hq : quiet (M := withAnswers p answers) W.P (.alg a pc L dst :: below) = true) :
    ∃ (to' : Nat) (a' : AlgId) (pc' : Nat) (L' : Locals (withAnswers p answers)) (dst' : Nat) (below' : List (Frame sorts)), quiet (M := withAnswers p answers) W.P (.alg a' pc' L' dst' :: below') = true ∧
      (∀ (h : H.State) (m : Nat), startOf s G d H h m to a pc L dst below more =
        (⟨e.frames.map F'.frame, e.context.map F'.addr, d.agent, d.store, (), 0⟩ : Config (withAnswers p answers) nobody).within H h m to' (.alg a' pc' L' dst' :: below')
          ((s.context.drop e.context.length).map G.addr ++ more)) ∧
      ∀ (fs : List Form) {G₂ : Filling sorts} {τ : Store} {v : Val sorts} (h : H.State) (m : Nat), Agree s.K s.store.size G G₂ → G₂.val (s.value W e fs) = v →
        (⟨.alg a' pc' (setLocal L' to' v) dst' :: below', (e.context.map F'.addr).drop e.pops ++ ((s.context.drop e.context.length).map G.addr ++ more), d.agent, τ, h, m⟩ : Config (withAnswers p answers) H) =
          let s' := s.back W e S c (returnsTo (M := withAnswers p answers) (s.frames.take e.frames.length) 0) rest fs
          startOf s' G₂ ⟨s'.frames.map G₂.frame, s'.context.map G₂.addr, d.agent, τ, (), 0⟩ H h m to a pc L dst below more := by
  let dd := returnsTo (M := withAnswers p answers) (s.frames.take e.frames.length) 0
  have split_ : s.frames = s.frames.take e.frames.length ++ rest := by rw [hb.rest, List.take_append_drop]
  let own : List (Frame sorts) := onto (M := withAnswers p answers) dd [] (e.frames.map F'.frame)
  have real : d.frames = own ++ rest.map G.frame := by
    have hu : d.frames = s.frames.map G.frame := h.under.frames
    refine hu.trans ?_
    refine (congrArg (List.map G.frame) split_).trans ?_
    rw [List.map_append]; exact congrArg (· ++ _) frames
  have contexts : d.context ++ more = e.context.map F'.addr ++ ((s.context.drop e.context.length).map G.addr ++ more) := by
    have hu : d.context = s.context.map G.addr := h.under.context
    rw [hu, ← List.append_assoc, ← context, ← List.map_append, List.take_append_drop]
  have contexts' {G₂ : Filling sorts} (hA : Agree s.K s.store.size G G₂) : (s.context.drop e.pops).map G₂.addr ++ more = (e.context.map F'.addr).drop e.pops ++ ((s.context.drop e.context.length).map G.addr ++ more) := by
    have same : (s.context.drop e.pops).map G₂.addr = (s.context.drop e.pops).map G.addr := List.map_congr_left fun r hr =>
      (hA.addr r (Nat.blt_eq.mp (List.all_eq_true.1 hw.context r (List.mem_of_mem_drop hr)))).symm
    have cut : s.context.map G.addr = e.context.map F'.addr ++ (s.context.drop e.context.length).map G.addr := by rw [← context, ← List.map_append, List.take_append_drop]
    rw [same, ← List.append_assoc]
    refine congrArg (· ++ more) ?_
    rw [List.map_drop, cut, List.drop_append_of_le_length (by rw [List.length_map]; exact pops)]
  cases rest with
  | nil =>
    refine ⟨to, a, pc, L, dst, below, hq, fun h m => ?_, fun fs G₂ τ v h m hA hv => ?_⟩
    · unfold startOf; rw [none_]
      refine same_config (M := withAnswers p answers) ?_ contexts rfl _ _ _
      show onto (M := withAnswers p answers) to (.alg a pc L dst :: below) d.frames = onto (M := withAnswers p answers) to (.alg a pc L dst :: below) (e.frames.map F'.frame)
      rw [real]
      refine (congrArg (onto (M := withAnswers p answers) to (.alg a pc L dst :: below)) (List.append_nil _)).trans ?_
      exact onto_twice (M := withAnswers p answers) to dd _ _
    · subst hv
      exact same_config (M := withAnswers p answers) rfl (contexts' hA).symm rfl _ _ _
  | cons f₁ fs₁ =>
    cases f₁ with
    | resumed => cases caller
    | alg a₁ pc₁ L₁ dst₁ =>
      have within_ : ((.alg a₁ pc₁ L₁ dst₁ :: fs₁ : List (Frame sorts))).all (s.K.withinFrame s.store.size) = true := by
        refine List.all_eq_true.2 fun f hf => List.all_eq_true.1 hw.frames f ?_
        rw [split_]; exact List.mem_append_right _ hf
      refine ⟨dd, a₁, pc₁, G.locals L₁, toward (M := withAnswers p answers) to (fs₁.map G.frame) dst₁, onto (M := withAnswers p answers) to (.alg a pc L dst :: below) (fs₁.map G.frame),
        quiet_onto (G := G) (to := to) hq quiet₁, fun h m => ?_, fun fs G₂ τ v h m hA hv => ?_⟩
      · unfold startOf; rw [none_]
        refine same_config (M := withAnswers p answers) ?_ contexts rfl _ _ _
        show onto (M := withAnswers p answers) to (.alg a pc L dst :: below) d.frames = _
        rw [real]
        exact onto_call (M := withAnswers p answers) to dd _ _ _ _ _ _ _
      · subst hv
        refine same_config (M := withAnswers p answers) ?_ (contexts' hA).symm rfl _ _ _
        have same : (.alg a₁ pc₁ (G.locals L₁) dst₁ :: fs₁.map G.frame : List (Frame sorts)) = .alg a₁ pc₁ (G₂.locals L₁) dst₁ :: fs₁.map G₂.frame := hA.frames within_
        injection same with same₁ same₂
        injection same₁ with _ _ locals _
        have both : ∀ {gs gs' : List (Frame sorts)} {L₁ L₂ : Array (Val sorts)}, gs = gs' → L₁ = L₂ →
            (.alg a₁ pc₁ L₁ (toward (M := withAnswers p answers) to gs dst₁) :: onto (M := withAnswers p answers) to (.alg a pc L dst :: below) gs : List (Frame sorts)) =
              .alg a₁ pc₁ L₂ (toward (M := withAnswers p answers) to gs' dst₁) :: onto (M := withAnswers p answers) to (.alg a pc L dst :: below) gs' := by
          rintro _ _ _ _ rfl rfl; rfl
        exact both same₂ ((congrArg (fun L => setLocal L dd _) locals).trans (G₂.setLocal_locals L₁ dd _))

theorem back_less (s : Sit) {e : Piece} {S : Filling sorts} {c : Call} {dd : Nat} {rest : List (Frame sorts)} {fs : List Form} : s.K.Less (s.back W e S c dd rest fs).K := by
  refine ⟨fun r h => ?_, fun _ _ h => h⟩
  show (match atFrom s.next (List.flatMap (fun b : Built => b.shapes) (buildEach W.protos s.store.size s.next fs)) r with
    | some s => some s
    | none => match atFrom (opaqueFrom + s.passes) (List.replicate (match e.makes with | some _ => 1 | none => 0) Shape.any) r with | some s => some s | none => s.K.shape r).isSome = true
  split
  · rfl
  · split
    · rfl
    · exact h

section
variable [AnswersFilled answers] [AnswersGrow answers] (hss : ∀ s ∈ W.ss, s.Right W.P) (plain : IsPlain W.P) (proto : W.protos.isIn W.ground.store.size = true) (agent : W.agent < W.ground.store.size)
  {ps : List Piece} {call : Nat → Nat → List Data → Option (List Data)}
  (ih : ∀ {i room : Nat} {ds rs : List Data}, call i room ds = some rs → ∀ {e : Piece}, ps[i]? = some e → Good W e ∧ Gives W B e room ds rs) {q : Piece} (good : Good W q) (makes : q.makes = none)
  {room : Nat} (high : q.height ≤ room) {Own : Nat → Prop}
  {first : Store} {F₀ : Filling sorts} {Φ₀ : Heap} {rs : List Data} (H : HostOps (withAnswers p answers)) (to : Nat) (a : AlgId) (pc : Nat) (L : Locals (withAnswers p answers)) (dst : Nat)
  (below : List (Frame sorts)) (more : List Ref) (hq : quiet (M := withAnswers p answers) W.P (.alg a pc L dst :: below) = true) (deep : room + more.length < (withAnswers p answers).limits.callDepth)
include hss plain proto agent ih good makes high hq deep

set_option linter.unusedSectionVars false in
mutual
/-- The same for the rest of a piece, from some place of its plan on, when it is so of the pieces that it calls. -/
theorem plan_right : ∀ (plan : Plan) {s : Sit} {env : List Data} {F : Filling sorts} {d : Config (withAnswers p answers) nobody} {Φ : Heap}, check W ps q (storeOf W q).size plan s = true →
    At W B q Own first (storeOf W q).size Φ s env F d → Whole W.agent s → Since first (storeOf W q).size q.passes F₀ F Φ₀ Φ → plan.run p answers call room env = some rs →
    Ends W B q Own F₀ first Φ₀ rs s F d H to a pc L dst below more
  | .nothing, _, _, _, _, _, _, _, _, _, hr => by cases hr
  | .go steps rest, s, env, F, d, Φ, hc, h, hw, since, hr => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next c hx =>
    obtain ⟨whole₁, hc⟩ := Bool.and_eq_true_iff.1 hc
    obtain ⟨none_, G, d', k, h₁, since₁, ag, goes⟩ := h.sees hss plain agent to hq (show q.height + more.length < _ by omega) hw hx
    have hw₁ := (whole_spec (s := { s with frames := c.frames, context := c.context, store := c.store }) hw.store (.refl _) whole₁).1
    obtain ⟨ws, τ, Φ', k₂, left, goes₂⟩ := plan_right rest hc h₁ hw₁ (since.trans since₁ h.size h.passes) hr
    refine ⟨ws, τ, Φ', k + k₂, left, fun h m j cs => ?_⟩
    rw [show k + k₂ + j = k + (k₂ + j) by omega]
    refine (goes h m _ cs).trans ?_
    have same := goes₂ h (m + k) j cs
    unfold startOf at same
    rw [show ({ s with frames := c.frames, context := c.context, store := c.store } : Sit).over = none from none_] at same
    refine same.trans ?_
    rw [show m + k + k₂ = m + (k + k₂) by omega]
    exact congrArg (fun c => Machine.run j W.P H c cs) (same_config (M := withAnswers p answers) rfl rfl ag _ _ _)
  | .term t rest, s, env, F, d, Φ, hc, h, hw, since, hr => by
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨none_, ht⟩, hk⟩, hs⟩, hc⟩ := hc
    have none_ : s.over = none := Option.isNone_iff_eq_none.1 none_
    simp only [Plan.run] at hr
    obtain ⟨w, hv⟩ := h.has_value ht hs
    rw [hv] at hr
    have next := h.also hw ht (Nat.beq_eq.mp hk) hs hv
    have big : (storeOf W q).size ≤ t.ref := by
      rw [Nat.beq_eq.mp hk]; exact Nat.le_trans (Nat.le_trans (Nat.le_trans h.size hw.size) (Nat.le_add_right _ _)) h.next_le
    have big' : opaqueFrom + q.passes ≤ t.ref := by rw [Nat.beq_eq.mp hk]; exact Nat.le_trans (Nat.add_le_add_left h.passes _) h.next_le
    obtain ⟨ws, τ, Φ', k, left, goes⟩ := plan_right rest (F := Filling.also (M := withAnswers p answers) F t) hc next
      (hw.less (also_less _ t) rfl rfl rfl rfl) (since.trans (.also (m := (storeOf W q).size) (o := q.passes) big big') (Nat.le_refl _) (Nat.le_refl _)) hr
    refine ⟨ws, τ, Φ', k, left, fun h m j cs => Eq.trans ?_ (goes h m j cs)⟩
    unfold startOf
    rw [none_]
  | .ask op args yes no, s, env, F, d, Φ, hc, h, hw, since, hr => by
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hk, hs⟩, hy⟩, hn⟩ := hc
    split at hk
    case h_2 => cases hk
    next ss hss' =>
    simp only [Plan.run] at hr
    split at hr
    · next hv =>
      exact plan_right yes (s := { s with K := Knowledge.assume (M := withAnswers p answers) s.K op args true }) hy (h.assume hss' hs hv) (hw.less (assume_less _ op args true) rfl rfl rfl rfl) since hr
    · next hv =>
      exact plan_right no (s := { s with K := Knowledge.assume (M := withAnswers p answers) s.K op args false }) hn (h.assume hss' hs hv) (hw.less (assume_less _ op args false) rfl rfl rfl rfl) since hr
    · cases hr
  | .give outs, s, env, F, d, Φ, hc, h, hw, since, hr => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next u cx σ hx =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨first_, rfl⟩, count⟩, there⟩, changes⟩, leaves⟩ := hc
    obtain ⟨G, τ, k, h₁, since₁, goes⟩ := h.ends hss plain agent to hq (show q.height + more.length < _ by omega) hw hx
    have since₂ := since.trans since₁ h.size h.passes
    refine ⟨_, τ, _, k, h₁.leaves since₂ proto good makes count there changes (fun l hl => ?_) hr, fun h m j cs => (goes h m j cs).trans ?_⟩
    · have := leaves l hl
      split at this
      case h_2 => cases this
      next t t' v ht ht' hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at this
      exact ⟨t, t', v, ht, ht', hv, this.1.1, this.1.2, this.2⟩
    refine congrArg (fun c => Machine.run j W.P H c cs) (same_config (M := withAnswers p answers) ?_ (congrArg (· ++ more) (List.map_congr_left fun r hr => ?_)) rfl _ _ _)
    · cases outs with
      | nil => cases first_
      | cons out outs => have first_ := of_decide_eq_true first_; subst first_; rfl
    · exact since₂.addr r (Nat.blt_eq.mp (List.all_eq_true.1 good.whole.context r (List.mem_of_mem_drop hr)))
  | .call c rest, s, env, F, d, Φ, hc, h, hw, since, hr => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next x e hx he =>
    dsimp only at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨whole₁, le⟩, there⟩, keys⟩, hid⟩, hc⟩ := hc
    split at hc
    case h_2 => cases hc
    next S rest_ hb =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨quiet₁, caller⟩, hc⟩ := hc
    have hb := begins_spec hb
    simp only [Plan.run] at hr
    split at hr
    case h_2 => cases hr
    next ds hds =>
    split at hr
    case h_2 => cases hr
    next rs₁ hr₁ =>
    have le := Nat.ble_eq.mp le
    -- the run comes to the call
    obtain ⟨none_, G, d', k, h₁, since₁, ag, goes⟩ := h.sees hss plain agent to hq (show q.height + more.length < _ by omega) hw hx
    have hw₁ := (whole_spec (s := { s with frames := x.frames, context := x.context, store := x.store }) hw.store (.refl _) whole₁).1
    -- there the other piece begins
    obtain ⟨goodE, gives⟩ := ih hr₁ he
    obtain ⟨A, placed, mayOwn⟩ := h₁.things
    obtain ⟨atE, frames, context⟩ := h₁.entered hw₁ agent proto hb there hds goodE.whole goodE.changes.within placed
    have context : (x.context.take e.context.length).map G.addr = e.context.map (inner G S (storeOf W e).size e.mine).addr := context
    obtain ⟨to', a', pc', L', dst', below', hq', enters_, leaves⟩ := h₁.receiver hw₁ none_ hb goodE.pops frames context quiet₁ caller H to a pc L dst below more hq
    have room' : room - c.depth + ((x.context.drop e.context.length).map G.addr ++ more).length < (withAnswers p answers).limits.callDepth := by
      have : x.context.length = e.context.length + c.depth := hb.deep
      rw [List.length_append, List.length_map, List.length_drop]; omega
    obtain ⟨ws₁, τ₁, Φ₁, k₁, left₁, goes₁⟩ := gives (d := ⟨e.frames.map (inner G S (storeOf W e).size e.mine).frame, e.context.map fun r => G.addr (S.addr r), d'.agent, d'.store, (), 0⟩) atE H to' a' pc' L' dst' below' _ hq' room'
    -- and behind it
    obtain ⟨fs, parts, plan, closed, count, whole₂, hp, hc₂, hr₂, next⟩ := plans_right rest hc hr
    have hw₂ := (whole_spec hw₁.store (back_less _) whole₂).1
    obtain ⟨G₂, h₂, agree, since₂, value⟩ := h₁.gained hw₁ agent proto hb there goodE.changes keys hid placed mayOwn left₁ closed hp count
      (returnsTo (M := withAnswers p answers) (x.frames.take e.frames.length) 0) (by rw [hb.passes]; exact goodE.whole.passes) hw₂.passes
    obtain ⟨ws, τ, Φ', k₂, left, goes₂⟩ := next h₂ hw₂ ((since.trans since₁ h.size h.passes).trans since₂ h₁.size h₁.passes)
    refine ⟨ws, τ, Φ', k + (k₁ + k₂), left, fun h m j cs => ?_⟩
    rw [show k + (k₁ + k₂) + j = k + (k₁ + (k₂ + j)) by omega]
    refine (goes h m _ cs).trans ?_
    have enters_ := enters_ h (m + k)
    unfold startOf at enters_
    rw [show ({ s with frames := x.frames, context := x.context, store := x.store } : Sit).over = none from none_] at enters_
    dsimp only at enters_
    rw [enters_]
    refine (goes₁ h (m + k) _ cs).trans ?_
    refine (congrArg (fun c => Machine.run (k₂ + j) W.P H c cs) (leaves fs h (m + k + k₁) agree value)).trans ?_
    refine (goes₂ h (m + k + k₁) j cs).trans ?_
    rw [show m + k + k₁ + k₂ = m + (k + (k₁ + k₂)) by omega]
    exact congrArg (fun c => Machine.run j W.P H c cs) (same_config (M := withAnswers p answers) rfl rfl ag _ _ _)
/-- The same for the plan whose forms fit. -/
theorem plans_right : ∀ (plans : Plans) {k : Nat} {at_ : List Form → Sit} {seen : Store} {env ds : List Data}, checkCases W ps q (storeOf W q).size k at_ seen plans = true →
    plans.run p answers call room env ds = some rs →
    ∃ (fs : List Form) (parts : List Data) (plan : Plan), allClosed W.ground.store.size fs = true ∧ fs.length = k ∧ (at_ fs).whole W.agent seen = true ∧ allParts fs ds = some parts ∧
      check W ps q (storeOf W q).size plan (at_ fs) = true ∧ plan.run p answers call room (env ++ parts) = some rs ∧
      ∀ {F : Filling sorts} {d : Config (withAnswers p answers) nobody} {Φ : Heap}, At W B q Own first (storeOf W q).size Φ (at_ fs) (env ++ parts) F d → Whole W.agent (at_ fs) →
        Since first (storeOf W q).size q.passes F₀ F Φ₀ Φ → Ends W B q Own F₀ first Φ₀ rs (at_ fs) F d H to a pc L dst below more
  | .none, _, _, _, _, _, _, hr => by cases hr
  | .case fs plan more_, k, at_, seen, env, ds, hc, hr => by
    simp only [checkCases, Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨⟨⟨⟨count, closed⟩, whole⟩, hc⟩, hm⟩ := hc
    simp only [Plans.run] at hr
    split at hr
    · next parts hp =>
      exact ⟨fs, parts, plan, closed, count, whole, hp, hc, hr, fun h hw since => plan_right plan hc h hw since hr⟩
    · exact plans_right more_ hm hr
end

omit [AnswersFilled answers] [AnswersGrow answers] hss plain proto agent ih good makes high hq deep in
/-- The same for the forms of what a piece gets. -/
theorem forms_right : ∀ (plans : Plans) {ds : List Data}, checkForms W ps q plans = true → plans.run p answers call room [] ds = some rs →
    plans.isNone = false ∧ ∃ (fs : List Form) (parts : List Data) (plan : Plan), allClosed W.ground.store.size fs = true ∧ (q.sitWith W fs).whole W.agent W.ground.store = true ∧ allParts fs ds = some parts ∧
      check W ps q (storeOf W q).size plan (q.sitWith W fs) = true ∧ plan.run p answers call room parts = some rs
  | .none, _, _, hr => by cases hr
  | .case fs plan more_, ds, hc, hr => by
    simp only [checkForms, Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨⟨⟨⟨_, closed⟩, whole⟩, hc⟩, hm⟩ := hc
    simp only [Plans.run] at hr
    refine ⟨rfl, ?_⟩
    split at hr
    · next parts hp => exact ⟨fs, parts, plan, closed, whole, hp, hc, by rw [List.nil_append] at hr; exact hr⟩
    · exact (forms_right more_ hm hr).2

end

theorem checkPiece_spec {ps : List Piece} {q : Piece} (h : checkPiece W ps q = true) :
    W.protos.isIn W.ground.store.size = true ∧ W.agent < W.ground.store.size ∧ Good W q ∧ (q.cases.isNone = false → q.makes = none) ∧ checkForms W ps q q.cases = true := by
  simp only [checkPiece, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨proto, agent⟩, whole⟩, pops⟩, once⟩, there⟩, things⟩, makes⟩, each⟩ := h
  exact ⟨proto, agent, ⟨(whole_spec W.ground.closed (Knowledge.nothing_less _) whole).1, ⟨once, fun c hc => ⟨(there c hc).1.1, (there c hc).1.2, (there c hc).2⟩⟩, pops, fun ht => things _ (List.mem_of_getElem? ht)⟩,
    fun some_ => by rw [some_, Bool.or_false] at makes; exact Option.isNone_iff_eq_none.1 makes, each⟩

/-- spec 031 DEC-3, DEC-4: when the run with unknowns does what the plans say, then a piece leaves in every real run what the small program gives for these data. What is known of other pieces has to
be so. -/
theorem pieces_right [AnswersFilled answers] [AnswersGrow answers] (hss : ∀ s ∈ W.ss, s.Right W.P) (plain : IsPlain W.P) {ps : List Piece} (hps : ∀ q ∈ ps, checkPiece W ps q = true)
    {known : Nat → Nat → List Data → Option (List Data)} (given : ∀ {i room : Nat} {ds rs : List Data}, known i room ds = some rs → ∀ {q : Piece}, ps[i]? = some q → Gives W B q room ds rs) :
    ∀ {fuel i room : Nat} {ds rs : List Data}, run p answers known ps fuel i room ds = some rs → ∀ {q : Piece}, ps[i]? = some q → Good W q ∧ Gives W B q room ds rs
  | 0, _, _, _, _, hr, _, _ => by cases hr
  | fuel + 1, i, room, ds, rs, hr, q, hq => by
    obtain ⟨proto, agent, good, makes, each⟩ := checkPiece_spec (hps q (List.mem_of_getElem? hq))
    refine ⟨good, ?_⟩
    unfold run at hr
    split at hr
    · next h => cases hr; exact given h hq
    rw [hq] at hr
    dsimp only at hr
    split at hr
    case h_2 => cases hr
    next high =>
    obtain ⟨some_, fs, parts, plan, closed, whole, hp, hc, hr⟩ := forms_right q.cases each hr
    have whole := (whole_spec W.ground.closed (Knowledge.nothing_less _) whole).1
    intro Own Φ F d h H to a pc L dst below more quiet_ deep
    obtain ⟨G, h', since⟩ := h.split good.whole proto closed hp
    obtain ⟨ws, τ, Φ', k, left, goes⟩ := plan_right hss plain proto agent (fun hc => pieces_right hss plain hps given hc) good (makes some_) (Nat.ble_eq.mp high) H to a pc L dst below more quiet_ deep plan hc h' whole since hr
    refine ⟨ws, τ, Φ', k, left, fun h m j cs => (goes h m j cs).trans ?_⟩
    have context : d.context = q.context.map F.addr := (show At W B q Own d.store (storeOf W q).size Φ (q.sit W) ds F d from by assumption).under.context
    rw [context, List.map_drop]

end

end Facts.Pieces
