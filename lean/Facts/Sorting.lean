import Facts.Calls
import Facts.Order

/-!
# What a sort comes to

ECMA-262 says what a sort comes to, and leaves open which pairs of elements it compares (§23.1.3.30.1). So nothing that is proved here may depend on that. `SortsAsAsked` is what the
standard asks of `SortItems`, the operation that sorts a List: it is a hypothesis about an engine, and not about V8's steps.

`sortsTo` runs the comparison once for each pair of elements, from the store at the beginning. When each run ends with a Number and changes nothing that was there, and the Numbers say one
order, every engine that does what the standard asks ends with the same List (spec 028 FR4).
-/

namespace Facts.Exact

open Ecma Ecma.Machine Ecma.Terms EcmaEngine EcmaEngine.ShortcutCorrect Facts.Order

variable {p : Profile} {answers : Answers}

/-! ## What the standard asks of an engine -/

/-- Whether a value is *undefined*. "*undefined* property values always sort to the end of the result" (§23.1.3.30), and nobody compares them. -/
def isUndefined : Val sorts → Bool
  | .undefined => true
  | _ => false

/-- The elements that are compared. -/
def compared (vs : List (Val sorts)) : List (Val sorts) := vs.filter fun v => !isUndefined v

/-- The List after a sort, when `order` has the places of the elements that are compared, in the order in which they stand then. -/
def arranged (vs : List (Val sorts)) (order : List Nat) : List (Val sorts) :=
  order.map (fun i => (compared vs).getD i .undefined) ++ List.replicate (vs.length - (compared vs).length) .undefined

/-- Whether an algorithm takes so many values, one for each parameter. What a closure holds are values for its first parameters, and these can be missing (`.optional`). -/
def takes (q : Proc) (n : Nat) : Bool := Nat.beq q.params.length n && q.params.all fun m => !decide (m = .rest)

/-- Then a call binds the values as they are. Whoever shows `SortsAsAsked` of an engine needs it. -/
theorem takes_binds {M : Model} {σ : M.Store} : ∀ {ps : List Notation.ParamMode} {vs : List (Value M)}, ps.length = vs.length → (ps.all fun m => !decide (m = .rest)) = true →
    bindArgs false ps vs σ = .ok vs σ
  | [], [], _, _ => rfl
  | m :: ps, v :: vs, hl, hm => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 hm
    have ih := takes_binds (M := M) (σ := σ) (ps := ps) (vs := vs) (Nat.succ.inj hl) h₂
    cases m <;> first
      | (simp only [bindArgs, ih]; rfl)
      | simp at h₁
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by cases hl

/-- A call of the closure `c` with two of the elements `xs` ends with the Number `compare i j` for the places `i` and `j`, whoever calls it, from every store that has all that `σ` has. It
leaves only more behind. -/
structure Compares (P : Machine.Program) (H : HostOps (withAnswers p answers)) (cx : List Ref) (ag : Ref) (σ : Store) (c : Val sorts) (xs : List (Val sorts)) (compare : Nat → Nat → NumberView)
    (a : AlgId) (caps : List (Val sorts)) (q : Proc) : Prop where
  closure : c = .closure a caps
  plain : isBehaviour P a = false
  steps : P.def? a = some (.proc q)
  known : q.shortcut = none
  /-- It takes what it holds and the two elements as they are. -/
  params : takes q (caps.length + 2) = true
  ends : ∀ i j, i < xs.length → j < xs.length → ∀ σ' : Store, Grows σ σ' → ∀ (d : Nat) (a' : AlgId) (pc : Nat) (L : Locals (withAnswers p answers)) (dst : Nat) (below : List (Frame sorts)),
    quiet (M := withAnswers p answers) P (.alg a' pc L dst :: below) = true → ∃ (k : Nat) (x : sorts.Number) (τ : Store), (withAnswers p answers).numView x = compare i j ∧ Grows σ' τ ∧
      GoesTo (M := withAnswers p answers) P H cx ag k
        (.alg q.id 0 (initialLocals (M := withAnswers p answers) (caps ++ [xs.getD i .undefined, xs.getD j .undefined]) q.size) d :: .alg a' pc L dst :: below) σ'
        (.alg a' pc (setLocal L d (.normal (.num x))) dst :: below) τ

/-- §23.1.3.30.1, of the program of an engine: when calls of the comparison always return the same Number for the same two elements and change nothing, and these Numbers are an order, then
`SortItems` ends, and the List has the same elements, in that order, and equal ones as they stood. It writes into no other cell that was there. Which elements it compares, and how often,
nobody knows. -/
def SortsAsAsked (p : Profile) (answers : Answers) (P : Machine.Program) : Prop :=
  ∃ q, P.def? n%"SortItems" = some (.proc q) ∧ q.shortcut = none ∧ q.params = [.required, .required] ∧
    ∀ (H : HostOps (withAnswers p answers)) (cx : List Ref) (ag : Ref) (σ : Store) (r : Ref) (c : Val sorts) (compare : Nat → Nat → NumberView) (rank : Nat → Nat) (a : AlgId)
      (caps : List (Val sorts)) (q' : Proc), (r : Nat) < σ.size →
      Compares (p := p) (answers := answers) P H cx ag σ c (compared (σ.elems r).toList) compare a caps q' →
      (∀ i j, i < (compared (σ.elems r).toList).length → j < (compared (σ.elems r).toList).length → Order.Says (compare i j) (Ord.compare (rank i) (rank j))) →
      ∀ (d : Nat) (a' : AlgId) (pc : Nat) (L : Locals (withAnswers p answers)) (dst : Nat) (below : List (Frame sorts)), quiet (M := withAnswers p answers) P (.alg a' pc L dst :: below) = true →
        ∃ (k : Nat) (order : List Nat) (π : Nat → Nat) (τ : Store), IsSortOf order (List.range (compared (σ.elems r).toList).length) compare π ∧
          GrowsWith r (arranged (σ.elems r).toList order) σ τ ∧
          GoesTo (M := withAnswers p answers) P H cx ag k (.alg q.id 0 (initialLocals (M := withAnswers p answers) [.list r, c] q.size) d :: .alg a' pc L dst :: below) σ
            (.alg a' pc (setLocal L d (.normal (.enum n%"unused"))) dst :: below) τ

/-! ## The check -/

/-- What a Number says of two elements, if it says something. -/
def sign (x : sorts.Number) : Option Ordering :=
  match Binary64.view x with
  | .nan => none
  | .posInf => some .gt
  | .negInf => some .lt
  | .negZero => some .eq
  | .real q => some (if q < 0 then .lt else if q = 0 then .eq else .gt)

theorem sign_says {x : sorts.Number} {o : Ordering} (h : sign x = some o) : Order.Says (Binary64.view x) o := by
  unfold sign at h
  cases hx : Binary64.view x with
  | nan => rw [hx] at h; cases h
  | posInf => rw [hx] at h; cases h; exact .more (by simp [NumberView.Lt])
  | negInf => rw [hx] at h; cases h; exact .less (by simp [NumberView.Lt])
  | negZero => rw [hx] at h; cases h; exact .equal rfl
  | real q =>
    rw [hx] at h
    simp only [Option.some.injEq] at h
    split at h
    · next lt => subst h; exact .less (by simpa [NumberView.Lt, NumberView.value] using lt)
    · next nlt =>
      split at h
      · next eq => subst h; exact .equal (by simp [NumberView.isZero, eq])
      · next ne => subst h; exact .more (by
          simp only [NumberView.Lt, NumberView.value]
          rcases Std.lt_trichotomy q 0 with h | h | h
          · exact absurd h nlt
          · exact absurd h ne
          · exact h)

/-- The Number that a comparison returns, when it is one that is known. -/
def numberOf : Option (Val sorts) → Option sorts.Number
  | some (.completion t (.num x) (.enum e)) => match Nat.beq t n%"normal" && Nat.beq e n%"empty" with
    | true => some x
    | false => none
  | _ => none

theorem numberOf_some {o : Option (Val sorts)} {x : sorts.Number} (h : numberOf o = some x) : o = some (.normal (.num x)) := by
  unfold numberOf at h
  split at h
  · split at h
    · next hb =>
      simp only [Bool.and_eq_true] at hb
      cases h
      rw [Nat.eq_of_beq_eq_true hb.1, Nat.eq_of_beq_eq_true hb.2]; rfl
    · cases h
  · cases h

/-- The places of `n` elements after a sort, when `says i j` is what the comparison says of the places `i` and `j`: if that is an order. The rank of an element is how many come before it. -/
def orderOf (n : Nat) (says : Nat → Nat → Option Ordering) : Option (List Nat × List Nat) :=
  let table := (List.range n).map fun i => (List.range n).map fun j => says i j
  let ranks := table.map fun row => row.countP (· == some .gt)
  match decide (table = ranks.map fun a => ranks.map fun b => some (Ord.compare a b)) with
  | true => some (ranks, sorted (ranks.getD · 0) n)
  | false => none

theorem orderOf_spec {n : Nat} {says : Nat → Nat → Option Ordering} {ranks order : List Nat} (h : orderOf n says = some (ranks, order)) :
    order = sorted (ranks.getD · 0) n ∧ ∀ i j, i < n → j < n → says i j = some (Ord.compare (ranks.getD i 0) (ranks.getD j 0)) := by
  unfold orderOf at h
  simp only at h
  split at h
  case h_2 => cases h
  next hd =>
  have e := of_decide_eq_true hd
  cases h
  refine ⟨rfl, fun i j hi hj => ?_⟩
  generalize hr : (((List.range n).map fun i => (List.range n).map fun j => says i j).map fun row => row.countP (· == some .gt)) = ranks at e ⊢
  have len : ranks.length = n := by rw [← hr]; simp
  have at_ := congrArg (fun t => (t[i]?.bind (·[j]?))) e
  simpa [List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj, List.getElem?_eq_getElem (len.symm ▸ hi), List.getElem?_eq_getElem (len.symm ▸ hj), List.getD_eq_getElem?_getD]
    using at_

/-- The frame in which the comparison of two elements starts. -/
def comparison (q : Proc) (caps : List (Val sorts)) (x y : Val sorts) : Frame sorts := .alg q.id 0 (initialLocals (M := withAnswers p answers) (caps ++ [x, y]) q.size) 0

/-- The List after a sort of `vs` with the closure of `q` that holds `caps`, in the store `σ`: if the comparison ends for each pair, within `budget` steps, with a Number that is known. -/
def sortsTo (K : Knowledge sorts) (ss : List (Summary (withAnswers p answers))) (P : Machine.Program) (most budget : Nat) (cx : List Ref) (ag : Ref) (σ : Store) (vs : List (Val sorts))
    (q : Proc) (caps : List (Val sorts)) : Option (List (Val sorts)) :=
  let xs := compared vs
  match vs.all (fun v => (K.same (M := withAnswers p answers) v .undefined).isSome) && Nat.ble xs.length most && K.withins σ.size (caps ++ vs) with
  | false => none
  | true => match orderOf xs.length fun i j =>
      (numberOf (endsQuietly (p := p) (answers := answers) K ss P budget [comparison (p := p) (answers := answers) q caps (xs.getD i .undefined) (xs.getD j .undefined)] cx ag σ)).bind sign with
    | some (_, order) => some (arranged vs order)
    | none => none

/-! ## It is right -/

/-- Activations with unknowns make no difference to a question, whatever the unknowns are, when they make none without these and no environment of a catch clause is hidden. -/
theorem quiet_frames {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} (hF : F.Knows K) {P : Machine.Program} {fs : List (Frame M.toSorts)} (hq : quiet P fs = true)
    (hh : fs.all (fun f => !K.isHidden (aliasOf P n%"catchEnv" f)) = true) : quiet P (fs.map F.frame) = true := by
  have none_ (as : List AlgId) (fs : List (Frame M.toSorts)) (h : noneOf as fs = true) : noneOf as (fs.map F.frame) = true := by
    unfold noneOf at h ⊢
    rw [List.all_map]
    exact List.all_eq_true.2 fun f hf => by have := List.all_eq_true.1 h f hf; cases f <;> exact this
  refine List.all_eq_true.2 fun q hq' => ?_
  have h := List.all_eq_true.1 hq q hq'
  cases q with
  | node => rfl
  | garbage => cases h
  | operator =>
    show noneOf _ ((fs.map F.frame).take 1) = true
    rw [← List.map_take]; exact none_ _ _ h
  | strictEval | directEval | json | joined | sorted | copied => exact none_ _ _ h
  | caught =>
    show (fs.map F.frame).all _ = true
    rw [List.all_map]
    refine List.all_eq_true.2 fun f hf => ?_
    have h := List.all_eq_true.1 (show fs.all _ = true from h) f hf
    have hh := hF.hides (by simpa only [Bool.not_eq_true'] using List.all_eq_true.1 hh f hf)
    simp only [Function.comp, aliasOf_frame]
    revert h hh
    generalize aliasOf P n%"catchEnv" f = v
    intro h hh
    cases v with
    | record r => cases h
    | sym r =>
      simp only [Filling.val]
      cases F.unknown r with
      | none => rfl
      | some w => obtain ⟨w, hw⟩ := w; cases w <;> first | rfl | cases hw
    | real x =>
      unfold Filling.hides at hh
      simp only [Filling.val]
      revert hh
      cases F.behind x with
      | none => exact fun _ => rfl
      | some w => obtain ⟨w, hw⟩ := w; cases w <;> first | exact fun _ => rfl | exact fun h => by cases h
    | _ => rfl

variable {K : Knowledge sorts} {ss : List (Summary (withAnswers p answers))} {P Q : Machine.Program} {F : Filling sorts}

theorem isUndefined_val (hF : Filling.Knows (M := withAnswers p answers) F K) {v : Val sorts} (h : (K.same (M := withAnswers p answers) v .undefined).isSome = true) :
    isUndefined (F.val v) = isUndefined v := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
  have same (v : Val sorts) : isUndefined v = isSame (M := withAnswers p answers) v .undefined := by
    cases v <;> first | rfl | (next o k => show false = isSameFlat (M := withAnswers p answers) (.prop o k) .undefined; cases k <;> rfl)
  rw [same, same v, Knowledge.same_here hb]
  exact Knowledge.same_sound hF hb

theorem compared_val (hF : Filling.Knows (M := withAnswers p answers) F K) : ∀ {vs : List (Val sorts)},
    vs.all (fun v => (K.same (M := withAnswers p answers) v .undefined).isSome) = true → compared (vs.map F.val) = (compared vs).map F.val
  | [], _ => rfl
  | v :: vs, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
    have ih := compared_val hF h₂
    unfold compared at ih ⊢
    rw [List.map_cons, List.filter_cons, List.filter_cons, isUndefined_val hF h₁, ih]
    cases isUndefined v <;> rfl

theorem getD_val (xs : List (Val sorts)) (i : Nat) : (xs.map F.val).getD i .undefined = F.val (xs.getD i .undefined) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> rfl

theorem arranged_val (hF : Filling.Knows (M := withAnswers p answers) F K) {vs : List (Val sorts)}
    (h : vs.all (fun v => (K.same (M := withAnswers p answers) v .undefined).isSome) = true) (order : List Nat) : arranged (vs.map F.val) order = (arranged vs order).map F.val := by
  unfold arranged
  rw [compared_val hF h, List.map_append, List.map_map, List.map_replicate, List.length_map, List.length_map]
  congr 1
  exact List.map_congr_left fun i _ => getD_val _ i

theorem withins_all (K : Knowledge sorts) (n : Nat) : ∀ vs : List (Val sorts), K.withins n vs = vs.all (K.within n)
  | [] => rfl
  | v :: vs => by rw [Knowledge.withins, List.all_cons, withins_all K n vs]

theorem withins_pad (K : Knowledge sorts) (n : Nat) : ∀ (vs : List (Val sorts)) (size : Nat), K.withins n vs = true → K.withins n (initialLocals.pad (M := withAnswers p answers) vs size) = true
  | [], size, _ => (withins_all K n (List.replicate size .absent)).trans (List.all_eq_true.2 fun v hv => by rw [(List.mem_replicate.1 hv).2]; rfl)
  | v :: vs, size, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
    exact Bool.and_eq_true_iff.2 ⟨h₁, withins_pad K n vs (size - 1) h₂⟩

theorem initialLocals_val {M : Model} {F : Filling M.toSorts} (vs : List (Value M)) (n : Nat) : initialLocals (vs.map F.val) n = F.locals (initialLocals vs n) := initialLocals_eq vs n

/-- The runs of the pairs say what each later call of the comparison returns, in the real run. -/
theorem compares (stands : Stands P Q) [AnswersFilled answers] [AnswersGrow answers] {H : HostOps (withAnswers p answers)} (hss : ∀ s ∈ ss, s.Right Q) (hF : Filling.Knows (M := withAnswers p answers) F K)
    (hK : Knowledge.Closed (M := withAnswers p answers) K) (nb : F.both = false) {σ τ : Store} (hR : Filled F σ τ) {cx : List Ref} {ag : Ref} (hw : withinStore K σ.size σ = true)
    (hcx : cx.all (fun r => Nat.blt r σ.size) = true) (hag : Nat.blt ag σ.size = true) {a : AlgId} {caps : List (Val sorts)} {q : Proc} (plain : isBehaviour P a = false)
    (steps : P.def? a = some (.proc q)) (known : q.shortcut = none) (params : takes q (caps.length + 2) = true) {xs : List (Val sorts)}
    (hv : K.withins σ.size (caps ++ xs) = true) {budget : Nat} {number : Nat → Nat → sorts.Number}
    (runs : ∀ i j, i < xs.length → j < xs.length → endsQuietly (p := p) (answers := answers) K ss P budget
      [comparison (p := p) (answers := answers) q caps (xs.getD i .undefined) (xs.getD j .undefined)] cx ag σ = some (.normal (.num (number i j)))) :
    Compares (p := p) (answers := answers) Q H (cx.map F.addr) (F.addr ag) τ (F.val (.closure a caps)) (xs.map F.val) (fun i j => Binary64.view (number i j)) a (caps.map F.val) q := by
  refine ⟨by rw [Filling.val, F.vals_eq], (stands.isBehaviour a).trans plain, stands.has steps, known, by rw [List.length_map]; exact params, fun i j hi hj σ' hg d a' pc L dst below hq => ?_⟩
  rw [List.length_map] at hi hj
  have inside {i : Nat} (hi : i < xs.length) : K.within σ.size (xs.getD i .undefined) = true := by
    rw [withins_all] at hv
    refine List.all_eq_true.1 hv _ (List.mem_append_right _ ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  have hfs : [comparison (p := p) (answers := answers) q caps (xs.getD i .undefined) (xs.getD j .undefined)].all (K.withinFrame σ.size) = true := by
    rw [List.all_cons, List.all_nil, Bool.and_true]
    show K.withins σ.size (initialLocals.pad (M := withAnswers p answers) (caps ++ [xs.getD i .undefined, xs.getD j .undefined]) q.size) = true
    refine withins_pad K σ.size _ _ ?_
    rw [withins_all] at hv ⊢
    refine List.all_eq_true.2 fun v hm => ?_
    rcases List.mem_append.1 hm with h | h
    · exact List.all_eq_true.1 hv v (List.mem_append_left _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact inside hi
      · rw [List.mem_singleton.1 h]; exact inside hj
  obtain ⟨G, τ'', k, moved, same, grows, goes⟩ := later_call (H := H) d stands hss hF hK nb hR hg (runs i j hi hj) hw hfs hcx hag hq
  refine ⟨k, number i j, τ'', rfl, grows, ?_⟩
  have value : G.val (.normal (.num (number i j))) = .normal (.num (number i j)) := rfl
  rw [value] at goes
  refine Eq.mp (congrArg (fun f => GoesTo (M := withAnswers p answers) Q H (cx.map F.addr) (F.addr ag) k (f :: .alg a' pc L dst :: below) σ' _ τ'') ?_) goes
  refine congrArg (fun L => Frame.alg (S := sorts) q.id 0 L d) ((initialLocals_val (M := withAnswers p answers) _ q.size).symm.trans (congrArg (initialLocals (M := withAnswers p answers) · q.size) ?_))
  show List.map F.val _ = _
  rw [List.map_append, List.map_cons, List.map_cons, List.map_nil, getD_val, getD_val]

/-- spec 028 FR4: whatever elements an engine compares, and how often, its `SortItems` ends with the List that `sortsTo` says, in the real run, where the unknowns have any values. It leaves
only more behind. -/
theorem sortsTo_right (stands : Stands P Q) [AnswersFilled answers] [AnswersGrow answers] {H : HostOps (withAnswers p answers)} (sorts_ : SortsAsAsked p answers Q) (hss : ∀ s ∈ ss, s.Right Q)
    (hF : Filling.Knows (M := withAnswers p answers) F K) (hK : Knowledge.Closed (M := withAnswers p answers) K) (nb : F.both = false) {σ τ : Store} (hR : Filled F σ τ) {cx : List Ref} {ag : Ref}
    (hw : withinStore K σ.size σ = true) (hcx : cx.all (fun r => Nat.blt r σ.size) = true) (hag : Nat.blt ag σ.size = true) {r : Ref} (hr : (r : Nat) < σ.size) {a : AlgId}
    {caps : List (Val sorts)} {q : Proc} (plain : isBehaviour P a = false) (steps : P.def? a = some (.proc q)) (known : q.shortcut = none)
    (params : takes q (caps.length + 2) = true) {most budget : Nat} {new : List (Val sorts)}
    (h : sortsTo (p := p) (answers := answers) K ss P most budget cx ag σ (σ.elems r).toList q caps = some new)
    {d : Nat} {a' : AlgId} {pc : Nat} {L : Locals (withAnswers p answers)} {dst : Nat} {below : List (Frame sorts)} (hq : quiet (M := withAnswers p answers) Q (.alg a' pc L dst :: below) = true) :
    ∃ q', Q.def? n%"SortItems" = some (.proc q') ∧ q'.shortcut = none ∧ q'.params = [.required, .required] ∧ ∃ (k : Nat) (τ' : Store),
      GrowsWith (F.addr r) (new.map F.val) τ τ' ∧ GoesTo (M := withAnswers p answers) Q H (cx.map F.addr) (F.addr ag) k
        (.alg q'.id 0 (initialLocals (M := withAnswers p answers) [.list (F.addr r), F.val (.closure a caps)] q'.size) d :: .alg a' pc L dst :: below) τ
        (.alg a' pc (setLocal L d (.normal (.enum n%"unused"))) dst :: below) τ' := by
  unfold sortsTo at h
  simp only at h
  split at h
  case h_1 => cases h
  next hb =>
  split at h
  case h_2 => cases h
  next ranks order ho =>
  cases h
  rw [Bool.and_eq_true, Bool.and_eq_true] at hb
  obtain ⟨⟨hu, _⟩, hv⟩ := hb
  obtain ⟨rfl, says⟩ := orderOf_spec ho
  have hv' : K.withins σ.size (caps ++ compared (σ.elems r).toList) = true := by
    rw [withins_all] at hv ⊢
    refine List.all_eq_true.2 fun v hm => List.all_eq_true.1 hv v ?_
    rcases List.mem_append.1 hm with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_filter.1 h).1
  -- the Number of each pair
  have runs (i j : Nat) (hi : i < (compared (σ.elems r).toList).length) (hj : j < (compared (σ.elems r).toList).length) :
      ∃ x, endsQuietly (p := p) (answers := answers) K ss P budget [comparison (p := p) (answers := answers) q caps ((compared (σ.elems r).toList).getD i .undefined)
        ((compared (σ.elems r).toList).getD j .undefined)] cx ag σ = some (.normal (.num x)) ∧ sign x = some (Ord.compare (ranks.getD i 0) (ranks.getD j 0)) := by
    obtain ⟨x, hx, hs⟩ := Option.bind_eq_some_iff.1 (says i j hi hj)
    exact ⟨x, numberOf_some hx, hs⟩
  let number (i j : Nat) : sorts.Number := ((numberOf (endsQuietly (p := p) (answers := answers) K ss P budget [comparison (p := p) (answers := answers) q caps
    ((compared (σ.elems r).toList).getD i .undefined) ((compared (σ.elems r).toList).getD j .undefined)] cx ag σ)).getD .nan)
  have number_eq {i j : Nat} {x : sorts.Number} (h : endsQuietly (p := p) (answers := answers) K ss P budget [comparison (p := p) (answers := answers) q caps
      ((compared (σ.elems r).toList).getD i .undefined) ((compared (σ.elems r).toList).getD j .undefined)] cx ag σ = some (.normal (.num x))) : number i j = x := by
    show (numberOf _).getD _ = _
    rw [h]; rfl
  have hc := compares stands (H := H) hss hF hK nb hR hw hcx hag plain steps known params hv' (budget := budget) (number := number) fun i j hi hj => by
    obtain ⟨x, hx, _⟩ := runs i j hi hj
    rw [number_eq hx]; exact hx
  obtain ⟨q', hq', hs', hp', sorted_⟩ := sorts_
  have helems : (τ.elems (F.addr r)).toList = (σ.elems r).toList.map F.val := hR.elems r
  rw [← compared_val hF hu, ← helems] at hc
  have len : (compared (τ.elems (F.addr r)).toList).length = (compared (σ.elems r).toList).length := by rw [helems, compared_val hF hu, List.length_map]
  obtain ⟨k, order, π, τ', is, grows, goes⟩ := sorted_ H (cx.map F.addr) (F.addr ag) τ (F.addr r) _ _ (ranks.getD · 0) a _ q (hR.addr_lt hr) hc (fun i j hi hj => by
    rw [len] at hi hj
    obtain ⟨x, hx, hs⟩ := runs i j hi hj
    show Order.Says (Binary64.view (number i j)) _
    rw [number_eq hx]; exact sign_says hs) d a' pc L dst below hq
  refine ⟨q', hq', hs', hp', k, τ', ?_, goes⟩
  have only := sort_unique (n := (compared (τ.elems (F.addr r)).toList).length) (r := (ranks.getD · 0)) (fun i j hi hj => by
    rw [len] at hi hj
    obtain ⟨x, hx, hs⟩ := runs i j hi hj
    show Order.Says (Binary64.view (number i j)) _
    rw [number_eq hx]; exact sign_says hs) is
  rw [only, len, helems, arranged_val hF hu] at grows
  exact grows

/-! ## Without unknowns -/

/-- Nothing is unknown, and every cell is where it is. What both runs fail with isn't asked. -/
def still : Filling sorts where
  addr r := r
  addr_inj h := .inl h
  unknown _ := none

theorem still_val (v : Val sorts) : still.val v = v := (Filling.val_congr (F := still) (G := .same) rfl rfl rfl v).trans (Filling.same_val v)

theorem map_still {α : Type} {f : α → α} (h : ∀ a, f a = a) (as : List α) : as.map f = as := (List.map_congr_left fun a _ => h a).trans (List.map_id as)

theorem filled_still (σ : Store) (hw : withinStore .nothing σ.size σ = true) : Filled still σ σ :=
  (Filled.same σ).agree (K := .nothing) (n := σ.size) ⟨fun _ _ => rfl, fun _ _ => ((still_val _).trans (Filling.same_val _).symm).symm, fun _ _ => rfl, fun _ _ h => h, fun _ h => h⟩ rfl
    (fun _ h => h) (fun _ => rfl) hw

/-- spec 028 FR4: the same for a run of lean-web's machine in which nothing is unknown, such as that of a page that prints. Every engine that does what the standard asks of `SortItems`
comes from there to the sorted List. -/
theorem sortsTo_plain (stands : Stands P Q) [AnswersFilled answers] [AnswersGrow answers] {H : HostOps (withAnswers p answers)} (sorts_ : SortsAsAsked p answers Q) {σ : Store} {cx : List Ref} {ag : Ref}
    (hw : withinStore .nothing σ.size σ = true) (hcx : cx.all (fun r => Nat.blt r σ.size) = true) (hag : Nat.blt ag σ.size = true) {r : Ref} (hr : (r : Nat) < σ.size) {a : AlgId}
    {caps : List (Val sorts)} {q : Proc} (plain : isBehaviour P a = false) (steps : P.def? a = some (.proc q)) (known : q.shortcut = none)
    (params : takes q (caps.length + 2) = true) {most budget : Nat} {new : List (Val sorts)}
    (h : sortsTo (p := p) (answers := answers) .nothing [] P most budget cx ag σ (σ.elems r).toList q caps = some new)
    {d : Nat} {a' : AlgId} {pc : Nat} {L : Locals (withAnswers p answers)} {dst : Nat} {below : List (Frame sorts)} (hq : quiet (M := withAnswers p answers) Q (.alg a' pc L dst :: below) = true) :
    ∃ q', Q.def? n%"SortItems" = some (.proc q') ∧ q'.shortcut = none ∧ q'.params = [.required, .required] ∧ ∃ (k : Nat) (τ : Store), GrowsWith r new σ τ ∧
      GoesTo (M := withAnswers p answers) Q H cx ag k
        (.alg q'.id 0 (initialLocals (M := withAnswers p answers) [.list r, .closure a caps] q'.size) d :: .alg a' pc L dst :: below) σ
        (.alg a' pc (setLocal L d (.normal (.enum n%"unused"))) dst :: below) τ := by
  have knows : Filling.Knows (M := withAnswers p answers) still .nothing := Filling.Pure.knows ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨q', hq', hs', hp', k, τ, grows, goes⟩ := sortsTo_right (H := H) stands sorts_ (ss := []) (fun _ h => by cases h) knows (fun _ _ _ h => by cases h) rfl (filled_still σ hw) hw hcx hag hr
    plain steps known params h hq
  refine ⟨q', hq', hs', hp', k, τ, ?_, ?_⟩
  · rw [map_still still_val] at grows; exact grows
  · rw [still_val, show cx.map still.addr = cx from List.map_id cx] at goes; exact goes

end Facts.Exact
