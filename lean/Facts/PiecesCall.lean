import Facts.Frames
import Facts.PiecesRight

/-!
# A function called in a real run

What the pieces say is about places in a run with unknowns. Here is what it says of a real call: whoever calls a function of the loaded program, from a context that the program had when it was
loaded, with values that stand for some data, gets a value that stands for what the small program gives for these data (spec 031 DEC-2, DEC-4).

The store at the call is any one that has all that the loaded program had, as it was. So it says nothing yet of a program whose own variables have changed since then.
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

/-! ## The beginning of a call -/

/-- The [[Call]] of a function of a script (§10.2.1). -/
abbrev callOf : AlgId := n%"ECMAScript function object.[[Call]]"

/-- How many locals it has. -/
def localsOf (P : Machine.Program) (a : AlgId) : Nat := match P.def? a with
  | some (.proc q) => q.size
  | _ => 0

/-- The activation with which a call of the function at `f` begins, when its arguments are in a List at `l`. -/
def callFrame (P : Machine.Program) (f l : Ref) (to : Nat) : Frame sorts := .alg callOf 0 (initialLocals (M := EcmaEngine.model .v8) [.obj f, .undefined, .list l] (localsOf P callOf)) to

/-- A cell is a List with these elements. -/
structure IsList (c : Cell) (vs : List (Val sorts)) : Prop where
  kind : c.kind = n%"List"
  fields : c.fields = []
  elems : c.elems.toList = vs
  props : c.props.toList = []
  bindings : c.bindings.toList = []
  suspended : c.suspended = []

/-- A List with `n` unknowns. -/
def unknownList (n : Nat) : Cell := { listCell.cell with last := ((List.range n).map fun i => Val.sym (unknownsFrom + i)).toArray }

/-- The cells that are neither of the loaded program, which has `m` cells, nor the List of arguments at `l`. That's where the data are. -/
def beside (m l : Nat) (σ : Store) : Heap := fun t => if t < m ∨ t = l then none else σ.cell? t

/-- The piece that is such a call, from the context `cx`, with `n` arguments. The rest is as `q` has it. -/
def Piece.calling {p : Profile} {answers : Answers} (q : Piece) (W : World p answers) (f : Ref) (cx : List Ref) (n : Nat) : Piece :=
  { q with frames := [callFrame W.P f W.ground.store.size 0], context := cx, state := [], cells := [unknownList n], vars := n, passes := 0, things := [], changes := [], leaves := [], makes := none, pops := 0, outs := 1 }

section
variable {p : Profile} {answers : Answers} {W : World p answers} {τ : Store} {Φ : Heap}

/-- The things that a real call gives to a piece: the value of each, the cells that it's made of, and what is in it. These cells are apart from all others. -/
structure GivesThings (W : World p answers) (q : Piece) (τ : Store) (Φ : Heap) (cells : List Nat) (passes : List Lang) (ds : List Data) (A : Nat → List Nat) : Prop where
  holds : ∀ (i : Nat) (t : Thing), q.things[i]? = some t → ∃ (k : Kind) (es : List Data) (w : Lang), W.kinds[t.kind]? = some k ∧ (∃ m, t.content = .sym (unknownsFrom + m) ∧ ds[m]? = some (.content es)) ∧
    passes[t.value]? = some w ∧ k.holds .same W.protos Φ τ.cell? w.val (A i) es
  apart : ∀ i : Nat, i < q.things.length → ∀ a ∈ A i, W.ground.store.size ≤ a ∧ a < τ.size ∧ a ∉ cells ∧ Φ a = none
  once : ∀ i j : Nat, i < q.things.length → j < q.things.length → i ≠ j → ∀ a ∈ A i, a ∉ A j

theorem GivesThings.none {q : Piece} {cells : List Nat} {passes : List Lang} {ds : List Data} (h : q.things = []) : GivesThings W q τ Φ cells passes ds fun _ => [] where
  holds i t ht := by rw [h] at ht; cases ht
  apart _ _ _ ha := by cases ha
  once _ _ _ _ _ _ ha := by cases ha

/-- spec 031 DEC-4: a real run is at the place where a piece begins. Its store has all that the loaded program had, but for the cells of the piece's `state`, the cells of the piece are somewhere behind
that, and the data are beside both. -/
theorem At.begin {q : Piece} {cells : List Nat} {args passes : List Lang} {hidden : List (Val sorts)} {ds : List Data} {A : Nat → List Nat} (good : Good W q) (agent : W.agent < W.ground.store.size)
    (ap : areApart W.ground.store.size τ.size cells = true) (len : args.length = q.vars) (size : cells.length = q.cells.length) (lenP : passes.length = q.passes)
    (given : GivesThings W q τ Φ cells passes ds A)
    (rest : ∀ r : Nat, r < W.ground.store.size → (∀ c ∈ q.state, c.1 ≠ r) → τ.cell? r = W.ground.store.cell? r) (once : (q.state.map (·.1)).Nodup)
    (state : ∀ c ∈ q.state, c.1 < W.ground.store.size ∧ (W.ground.store.cell? c.1).isSome = true ∧ ∃ e, τ.cell? c.1 = some e ∧ CellFilled (inner .same (enters ap args passes hidden) (storeOf W q).size q.mine) c.1 c.2 e)
    (own : ∀ (j : Nat) (c : Cell), q.cells[j]? = some c → ∃ r e, cells[j]? = some r ∧ τ.cell? r = some e ∧
      CellFilled (inner .same (enters ap args passes hidden) (storeOf W q).size q.mine) (W.ground.store.size + j) c e)
    (stands : ∀ (i : Nat) (w : Lang) (d : Data), args[i]? = some w → ds[i]? = some d → Stands .same W.protos Φ w.val d) (dsLen : ds.length = q.vars)
    (old : ∀ r : Nat, r < W.ground.store.size → Φ r = none) (mine : ∀ r ∈ cells, Φ r = none) (heap : ∀ t c, Φ t = some c → τ.cell? t = some c) :
    At W .same q (fun t => ∃ l ∈ q.leaves, t ∈ A l.1) τ (storeOf W q).size Φ (q.sit W) ds (inner .same (enters ap args passes hidden) (storeOf W q).size q.mine)
      ⟨q.frames.map (inner .same (enters ap args passes hidden) (storeOf W q).size q.mine).frame, q.context.map (enters ap args passes hidden).addr, W.agent, τ, (), 0⟩ := by
  let m := W.ground.store.size
  let S := enters ap args passes hidden
  let n := (storeOf W q).size
  let F : Filling sorts := inner .same S n q.mine
  have le : m ≤ n := by show m ≤ (storeOf W q).size; rw [storeOf_size]; exact Nat.le_add_right _ _
  have nU : n ≤ opaqueFrom := good.whole.size
  have most : q.passes ≤ opaqueFrom := good.whole.passes
  have nEq : n = m + cells.length := by show (storeOf W q).size = _; rw [storeOf_size, size]
  have addr (r : Nat) : F.addr r = S.addr r := rfl
  have unk (r : Nat) : F.unknown r = (valueAt args passes r).map (Filling.lang .same) := rfl
  have sh (r : Nat) : F.shared r = false := rfl
  have shapes (r : Nat) : (q.sit W).K.shape r = shapeAt (List.replicate q.vars Shape.any) q.passes r := rfl
  have fixed (r : Nat) : F.fixed r = (Nat.blt r n && !q.mine.contains r) := by
    show (false || (Nat.blt r n && !q.mine.contains r)) = _
    rw [Bool.false_or]
  have low (r : Nat) (hr : r < m) : F.addr r = r := enters_ground ap args passes hidden hr
  have ground : Agree (Knowledge.nothing (S := sorts)) m .same F := by
    refine ⟨fun r hr => (low r hr).symm, fun r hr => ?_, fun r hr => (by cases hr), fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    have lt : r < m := hr.resolve_left (by exact Bool.noConfusion)
    rw [Filling.same.val_sym rfl, F.val_sym (r := r) (by rw [unk, valueAt_less _ _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le lt le) nU)]; rfl), low r lt]; rfl
  have filled : Filled F (storeOf W q) τ := by
    refine ⟨fun k => ?_, fun k => by rw [fixed, show Nat.blt (n + k) n = false by rw [← Bool.not_eq_true, Nat.blt_eq]; exact Nat.not_lt.2 (Nat.le_add_right _ _)]; rfl, fun (r : Nat) => ?_⟩
    · show S.addr (n + k) = _
      rw [nEq]; exact enters_later ap args passes hidden k
    have cell : (storeOf W q).cell? r = if r < m then (put W.ground.store q.state).cell? r else q.cells[r - m]? := storeOf_cell q r
    by_cases hr : r < m
    · rw [cell, ite_eq_left hr, low r hr]
      by_cases st : ∃ c ∈ q.state, c.1 = r
      · obtain ⟨c, hc, rfl⟩ := st
        obtain ⟨_, there, e, he, hf⟩ := state c hc
        rw [put_here once hc there, he]; exact .some hf
      · have no : ∀ c ∈ q.state, c.1 ≠ r := fun c hc e => st ⟨c, hc, e⟩
        rw [put_other no, rest r hr no]
        cases hg : W.ground.store.cell? r with
        | none => exact .none
        | some c => exact .some ((CellFilled.same r c).agree ground (fun p _ => by cases p.1 <;> rfl) (withinStore_spec W.ground.closed hg))
    · obtain ⟨j, rfl⟩ : ∃ j, r = m + j := ⟨r - m, by omega⟩
      rw [cell, ite_eq_right hr, Nat.add_sub_cancel_left]
      cases hq : q.cells[j]? with
      | some c =>
        obtain ⟨t, e, ht, he, hf⟩ := own j c hq
        rw [show F.addr (m + j) = t from enters_own ap args passes hidden ht, he]
        exact .some hf
      | none =>
        have big := List.getElem?_eq_none_iff.1 hq
        obtain ⟨k, rfl⟩ : ∃ k, j = cells.length + k := ⟨j - cells.length, by omega⟩
        rw [show F.addr (m + (cells.length + k)) = τ.size + k by rw [← Nat.add_assoc]; exact enters_later ap args passes hidden k, show τ.cell? (τ.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _)]
        exact .none
  have lang (w : Lang) : (Filling.same (S := sorts)).lang w = w := LanguageValue.same (Filling.same_val _)
  exact {
    knows := {
      known := fun r hr => by rw [unk, (shapeAt_none (shapes := List.replicate q.vars Shape.any) (n := q.passes) (by rw [List.length_replicate]; exact len) lenP).2 hr]; rfl
      has := fun r sh' hr => by
        rw [shapes] at hr
        obtain ⟨v, hv, rfl⟩ := valueAt_any len lenP most hr
        exact ⟨Filling.lang .same v, by rw [unk, hv]; rfl, .any _ (LanguageValue.isLanguageValue _)⟩
      made := fun _ _ _ _ hm => by cases hm
      shared := fun r hr => by cases hr
      stays := fun (r : Nat) hr => by
        have hr : (Nat.blt r n && !q.mine.contains r) = true := hr
        show (_ || (Nat.blt r n && !q.mine.contains r)) = true
        rw [hr, Bool.or_true] }
    closed := knownAt_closed _ _ _ _ _
    both := rfl
    unsaid := fun _ _ => rfl
    secret := fun _ => rfl
    under := ⟨rfl, rfl, (low _ agent).symm, filled, trivial⟩
    bigger := Nat.le_refl _
    rest := fun _ _ _ _ => rfl
    within := good.changes.within
    low := fun r hr => filled.addr_lt hr
    stays := fun r hr hm => by rw [fixed, Nat.blt_eq.mpr hr, show q.mine.contains r = false by rw [← Bool.not_eq_true]; exact fun hc => hm (List.contains_iff_mem.1 hc)]; rfl
    high := fun r hr _ => filled.low.high r hr
    owned := fun r hr fixed_ => by rw [fixed, show Nat.blt r n = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega] at fixed_; cases fixed_
    size := Nat.le_refl _
    above := le
    ground := ground
    stands := fun i e he => by
      refine ⟨fun _ => ?_, fun hk => by cases hk⟩
      have lt := (List.getElem?_eq_some_iff.1 he).1
      have ha : args[i]? = some (args[i]'(by omega)) := List.getElem?_eq_getElem _
      rw [F.val_sym_unknown (w := Filling.lang .same (args[i]'(by omega))) (by rw [unk, valueAt_add, ha]; rfl), lang]
      exact stands i _ e ha he
    next := by show unknownsFrom + q.vars = _; rw [dsLen]
    known := fun r hr => by
      have := shapeAt_where hr
      rw [List.length_replicate] at this; exact this
    marks := fun r hr => by cases hr
    solid := fun r _ => rfl
    heap := heap
    apart := fun r _ => by
      rcases Nat.lt_or_ge r m with lt | ge
      · rw [low r lt]; exact old r lt
      · obtain ⟨j, rfl⟩ : ∃ j, r = m + j := ⟨r - m, by omega⟩
        cases hc : cells[j]? with
        | some t => rw [show F.addr (m + j) = t from enters_own ap args passes hidden hc]; exact mine t (List.mem_of_getElem? hc)
        | none =>
          have big := List.getElem?_eq_none_iff.1 hc
          obtain ⟨k, rfl⟩ : ∃ k, j = cells.length + k := ⟨j - cells.length, by omega⟩
          cases hΦ : Φ (F.addr (m + (cells.length + k))) with
          | none => rfl
          | some c =>
            have := heap _ c hΦ
            rw [show F.addr (m + (cells.length + k)) = τ.size + k by rw [← Nat.add_assoc]; exact enters_later ap args passes hidden k,
              show τ.cell? (τ.size + k) = none from Memory.get?_none _ (Nat.le_add_right _ _)] at this
            cases this
    bare := fun _ => ⟨rfl, rfl⟩
    passes := Nat.le_refl _
    most
    count := Nat.le_refl _
    values := fun r h₁ h₂ => shapeAt_values most h₁ h₂
    known_thing := good.things
    things := by
      refine ⟨A, ⟨fun i t ht => ?_, fun i hi a ha => (given.apart i hi a ha).2.1, fun i hi a ha => (given.apart i hi a ha).2.2.2, fun i hi a ha r hr e => ?_, given.once⟩, fun i hi may a ha => .inl ?_⟩
      · obtain ⟨k, es, w, hk, hm, hw, holds⟩ := given.holds i t ht
        refine ⟨k, es, hk, hm, ?_⟩
        rw [F.val_sym_unknown (w := Filling.lang .same w) (by rw [unk, valueAt_passes _ _ (Nat.lt_of_lt_of_le (good.things ht) most), hw]; rfl), lang]
        exact holds
      · obtain ⟨h₁, -, h₂, -⟩ := given.apart i hi a ha
        rcases Nat.lt_or_ge r m with lt | ge
        · rw [low r lt] at e; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt (e ▸ h₁))
        · have hr : r < n := hr
          obtain ⟨j, rfl⟩ : ∃ j, r = m + j := ⟨r - m, by omega⟩
          have hc : cells[j]? = some (cells[j]'(by omega)) := List.getElem?_eq_getElem _
          rw [show F.addr (m + j) = cells[j]'(by omega) from enters_own ap args passes hidden hc] at e
          exact h₂ (by rw [← e]; exact List.getElem_mem _)
      · rcases Bool.or_eq_true_iff.1 may with no | yes
        · exact absurd hi (Nat.not_lt.2 (Nat.ble_eq.mp no))
        · obtain ⟨l, hl, e⟩ := List.any_eq_true.1 yes
          exact ⟨l, hl, by rw [Nat.beq_eq.mp e]; exact ha⟩ }

/-! ## What a call returns -/

/-- What a call of the function at `f` comes to, when a real run is at its first step, and its arguments are in a List at `l`. Whoever called it is below, and has to be somebody for whom it makes
no difference what he called (`quiet`). The run comes back to him with a value and a store of which `Q` is so, and takes the same number of steps whatever the host is and has. -/
def Returns (P : Machine.Program) (H : HostOps (withAnswers p answers)) (context : List Ref) (agent : Ref) (τ : Store) (f l : Ref) (Q : Val sorts → Store → Prop) : Prop :=
  ∀ (to : Nat) (a : AlgId) (pc : Nat) (L : Locals (withAnswers p answers)) (dst : Nat) (below : List (Frame sorts)), quiet (M := withAnswers p answers) P (.alg a pc L dst :: below) = true →
    ∃ (u : Val sorts) (τ' : Store) (k : Nat), Q u τ' ∧ ∀ (h : H.State) (m j : Nat) (cs : List H.Choice),
      Machine.run (k + j) P H ⟨callFrame P f l to :: .alg a pc L dst :: below, context, agent, τ, h, m⟩ cs =
        Machine.run j P H ⟨.alg a pc (setLocal L to (.completion n%"normal" u (.enum n%"empty"))) dst :: below, context, agent, τ', h, m + k⟩ cs

/-- The List of arguments stands for one with unknowns. -/
theorem unknownList_filled {F : Filling sorts} {r : Ref} {args : List Lang} {e : Cell} (is : IsList e (args.map (·.val))) (unknown : ∀ i : Nat, F.val (.sym (unknownsFrom + i)) = (args[i]?.map (·.val)).getD (F.val (.sym (unknownsFrom + i)))) :
    CellFilled F r (unknownList args.length) e where
  kind := is.kind
  fields := by rw [is.fields]; rfl
  elems := by
    rw [is.elems]
    show _ = ((List.range args.length).map fun i => Val.sym (unknownsFrom + i)).map F.val
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_map]
    rcases Nat.lt_or_ge i args.length with lt | ge
    · rw [List.getElem?_range lt, List.getElem?_eq_getElem lt]
      have := unknown i
      rw [List.getElem?_eq_getElem lt] at this
      exact congrArg some this.symm
    · rw [List.getElem?_eq_none ge, List.getElem?_eq_none (by rw [List.length_range]; exact ge)]; rfl
  props := by rw [is.props]; exact .none
  bindings := by rw [is.bindings]; rfl
  suspended := is.suspended
  keys _ hp := by cases hp

/-- spec 031 FR10, DEC-2, DEC-4: a real call of a function of the loaded program, from a context that it had when it was loaded, with values that stand for some data. When the small program gives
something for these data, the call returns a value that stands for it, and every cell that was there is as it was. What it returns can be a new object. -/
theorem call_right [AnswersFilled answers] [AnswersGrow answers] (hss : ∀ s ∈ W.ss, s.Right W.P) (plain : IsPlain W.P) {ps : List Piece} (hps : ∀ q ∈ ps, checkPiece W ps q = true)
    {i fuel room : Nat} {q : Piece} {f l : Ref} {cx more : List Ref} {args : List Lang} (hq : ps[i]? = some (q.calling W f cx args.length))
    {known : Nat → Nat → List Data → Option (List Data)}
    (given : ∀ {i room : Nat} {ds rs : List Data}, known i room ds = some rs → ∀ {q : Piece}, ps[i]? = some q → Gives W .same q room ds rs)
    {ds : List Data} {r : Data} (hr : run p answers known ps fuel i room ds = some [r]) (later : Grows W.ground.store τ) (hf : (f : Nat) < W.ground.store.size)
    (hcx : ∀ r ∈ cx, (r : Nat) < W.ground.store.size) {e : Cell} (hl : W.ground.store.size ≤ (l : Nat)) (he : τ.cell? l = some e) (is : IsList e (args.map (·.val))) (size : ds.length = args.length)
    (stands : ∀ (i : Nat) (w : Lang) (d : Data), args[i]? = some w → ds[i]? = some d → Stands .same W.protos (beside W.ground.store.size l τ) w.val d)
    (deep : room + more.length < (withAnswers p answers).limits.callDepth) (H : HostOps (withAnswers p answers)) :
    Returns W.P H (cx ++ more) W.agent τ f l fun u τ' => Grows τ τ' ∧ Stands .same W.protos (beside W.ground.store.size l τ') u r := by
  intro to a pc L dst below quiet_
  let m := W.ground.store.size
  let q' := q.calling W f cx args.length
  obtain ⟨good, gives⟩ := pieces_right hss plain hps given hr hq
  obtain ⟨-, agent, -, -⟩ := checkPiece_spec (hps _ (List.mem_of_getElem? hq))
  have small_ : (l : Nat) < τ.size := Nat.lt_of_not_le fun le => by rw [show τ.cell? l = none from Memory.get?_none _ le] at he; cases he
  have ap : areApart m τ.size [(l : Nat)] = true := by
    simp only [areApart, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq]
    exact ⟨⟨⟨hl, small_⟩, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩⟩, later.size⟩
  let F : Filling sorts := inner .same (enters ap args [] []) (storeOf W q').size q'.mine
  have low (r : Nat) (hr : r < m) : F.addr r = r := enters_ground ap args [] [] hr
  have at_ : F.addr m = l := enters_own (j := 0) ap args [] [] rfl
  have unknown (i : Nat) (w : Lang) (hw : args[i]? = some w) : F.val (.sym (unknownsFrom + i)) = w.val := by
    have : F.unknown (unknownsFrom + i) = some (Filling.lang .same w) := by
      show (valueAt args [] (unknownsFrom + i)).map _ = _
      rw [valueAt_add, hw]; rfl
    rw [F.val_sym_unknown this]
    exact Filling.same_val _
  have begun := At.begin (W := W) (q := q') (τ := τ) (cells := [(l : Nat)]) (args := args) (passes := []) (hidden := []) (ds := ds) (Φ := beside m l τ) good agent ap rfl rfl rfl (.none rfl) (fun r hr _ => later.same r hr) List.nodup_nil
    (fun c hc => by cases hc)
    (fun j c hj => by
      cases j with
      | succ j => cases hj
      | zero =>
        cases hj
        refine ⟨l, e, rfl, he, unknownList_filled is fun i => ?_⟩
        cases hw : args[i]? with
        | none => rfl
        | some w => exact unknown i w hw)
    stands size (fun r hr => ite_eq_left (.inl hr)) (fun r hr => by rw [List.mem_singleton.1 hr]; exact ite_eq_left (.inr rfl)) fun t c ht => by
      unfold beside at ht
      split at ht
      · cases ht
      · exact ht
  obtain ⟨ws, τ', Φ', k, left, goes⟩ := gives (d := ⟨q'.frames.map F.frame, q'.context.map (enters ap args [] []).addr, W.agent, τ, (), 0⟩) begun H to a pc L dst below more quiet_ deep
  obtain ⟨u, rfl⟩ : ∃ u, ws = [u] := by
    have := left.size
    match ws, this with
    | [u], _ => exact ⟨u, rfl⟩
  have grows : Grows τ τ' := ⟨left.bigger, fun t ht => left.rest t ht (fun r hr => by cases hr) fun ⟨l, hl, _⟩ => by cases hl⟩
  have behind : ∀ t c, Φ' t = some c → beside m l τ' t = some c := fun t c ht => by
    have no : ¬ (t < m ∨ t = l) := by
      rcases left.new t c ht with h | h
      · unfold beside at h
        split at h
        · cases h
        · assumption
      · have h : τ.size ≤ t := h
        have := later.size
        rintro (h' | h')
        · omega
        · exact absurd small_ (Nat.not_lt.2 (h' ▸ h))
    exact (ite_eq_right no).trans (left.heap t c ht)
  refine ⟨u.val, τ', k, ⟨grows, (left.stands 0 u r rfl rfl).more behind⟩, fun h m' j cs => ?_⟩
  have context : cx.map (enters ap args [] []).addr = cx := by
    refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
    exact low r (hcx r hr)
  have frames : q'.frames.map F.frame = [callFrame W.P f l 0] := by
    show [F.frame (.alg callOf 0 (initialLocals (M := EcmaEngine.model .v8) [.obj f, .undefined, .list m] (localsOf W.P callOf)) 0)] = _
    refine congrArg (fun L => [Frame.alg callOf 0 L 0]) ?_
    refine (initialLocals_eq (M := EcmaEngine.model .v8) (F := F) [.obj f, .undefined, .list m] _).symm.trans ?_
    refine congrArg (fun vs => initialLocals (M := EcmaEngine.model .v8) vs _) ?_
    show [Val.obj (F.addr f), .undefined, .list (F.addr m)] = _
    rw [low f hf, at_]
  have go := goes h m' j cs
  have start : (⟨q'.frames.map F.frame, q'.context.map (enters ap args [] []).addr, W.agent, τ, (), 0⟩ : Config (withAnswers p answers) nobody).within H h m' to (.alg a pc L dst :: below) more =
      ⟨callFrame W.P f l to :: .alg a pc L dst :: below, cx ++ more, W.agent, τ, h, m'⟩ :=
    same_config (M := withAnswers p answers) (congrArg (onto (M := withAnswers p answers) to (.alg a pc L dst :: below)) frames) (congrArg (· ++ more) context) rfl _ _ _
  rw [start] at go
  refine go.trans ?_
  exact congrArg (fun cx => Machine.run j W.P H ⟨_, cx ++ more, W.agent, τ', h, m' + k⟩ cs) context

end

end Facts.Pieces
