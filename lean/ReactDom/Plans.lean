import ReactDom.Commit

/-!
# Which fibers stay

For a list of children React looks for the fibers that stay (`inOrder`, `fromMap`, `single`). Here is what each of these gives: every fiber of before stays for one child or goes, a fiber stays only
for a child of the same kind, and those that React doesn't move are in the order that they had (`Planned`).
-/

namespace ReactDom.Page

def Plan.kept (p : Plan) : Option Fiber := if p.isPlaced then none else p.old

/-- The fibers that stay, and those of them that aren't moved. -/
def usedOf (ps : List (Option Plan)) : List Fiber := ps.filterMap fun p => p.bind Plan.old
def keptOf (ps : List (Option Plan)) : List Fiber := ps.filterMap fun p => p.bind Plan.kept

theorem usedOf_cons (p : Option Plan) (ps : List (Option Plan)) : usedOf (p :: ps) = (p.bind Plan.old).toList ++ usedOf ps := by
  unfold usedOf; rw [List.filterMap_cons]; cases p.bind Plan.old <;> rfl
theorem keptOf_cons (p : Option Plan) (ps : List (Option Plan)) : keptOf (p :: ps) = (p.bind Plan.kept).toList ++ keptOf ps := by
  unfold keptOf; rw [List.filterMap_cons]; cases p.bind Plan.kept <;> rfl

theorem kept_used : ∀ ps : List (Option Plan), (keptOf ps).Sublist (usedOf ps)
  | [] => .refl _
  | p :: ps => by
    rw [usedOf_cons, keptOf_cons]
    refine List.Sublist.append ?_ (kept_used ps)
    cases p with
    | none => exact .refl _
    | some p => simp only [Option.bind_some, Plan.kept]; split <;> first | exact List.nil_sublist _ | exact .refl _

/-- Each child that shows something has a plan, with its position. -/
def Aligned (index : Nat) : List (Option Plan) → List Tree → Prop
  | [], [] => True
  | p :: ps, t :: ts => p.isSome = (formOf t).isSome ∧ (∀ q, p = some q → q.index = index) ∧ Aligned (index + 1) ps ts
  | _, _ => False

/-- A fiber stays only for a child of the same kind, and a new one has to be put at its place. -/
def Fit : List (Option Plan) → List Tree → Prop
  | p :: ps, t :: ts => (∀ q, p = some q → (q.old = none → q.isPlaced = true) ∧ ∀ f, q.old = some f → ∃ key, formOf t = some (f.form, key)) ∧ Fit ps ts
  | _, _ => True

structure Planned (old : List Fiber) (last : Nat) (ts : List Tree) (ps : List (Option Plan)) (gone : List Fiber) : Prop where
  fit : Fit ps ts
  split : old.Perm (gone ++ usedOf ps)
  sorted : (keptOf ps).Pairwise fun f g => f.at_.index ≤ g.at_.index
  from_ : ∀ f ∈ keptOf ps, last ≤ f.at_.index

/-! ## By the keys -/

theorem nameOf_remember {f : Fiber} : ∀ {gs : List Fiber}, (∀ g ∈ gs, nameOf g ≠ nameOf f) → remember f gs = gs ++ [f]
  | [], _ => rfl
  | g :: gs, h => by
    have : (nameOf g == nameOf f) = false := by simpa using h g List.mem_cons_self
    unfold remember
    rw [this, nameOf_remember fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl

/-- When no two fibers have the same key, the map has them all in their order. -/
theorem map_is {old : List Fiber} (h : (old.map nameOf).Nodup) : mapRemainingChildren old = old := by
  have all : ∀ (old gs : List Fiber), ((gs ++ old).map nameOf).Nodup → old.foldl (fun gs f => remember f gs) gs = gs ++ old := by
    intro old
    induction old with
    | nil => intro gs _; simp
    | cons f old ih =>
      intro gs h
      have apart : ∀ g ∈ gs, nameOf g ≠ nameOf f := by
        rw [List.map_append, List.nodup_append] at h
        exact fun g hg => h.2.2 _ (List.mem_map_of_mem hg) _ (List.mem_map_of_mem List.mem_cons_self)
      rw [List.foldl_cons, nameOf_remember apart, ih _ (by simpa using h)]; simp
  exact (all old [] h).trans (List.nil_append _)

theorem take_out : ∀ {old : List Fiber} {f : Fiber}, (old.map nameOf).Nodup → f ∈ old → old.Perm (f :: old.filter (nameOf · != nameOf f))
  | g :: old, f, h, hf => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hf with rfl | hf
    · have : old.filter (nameOf · != nameOf f) = old := List.filter_eq_self.2 fun x hx => by
        have : nameOf x ≠ nameOf f := fun e => h.1 (by rw [← e]; exact List.mem_map_of_mem hx)
        simpa using this
      rw [List.filter_cons_of_neg (by simp), this]
    · have ne : nameOf g ≠ nameOf f := fun e => h.1 (by rw [e]; exact List.mem_map_of_mem hf)
      rw [List.filter_cons_of_pos (by simpa using ne)]
      exact ((take_out h.2 hf).cons g).trans (.swap ..)

theorem place_moved {tracks : Bool} {g : Fiber} {last index : Nat} (h : g.at_.index < last) : placeChild tracks (some g) last index = (⟨index, some g, true⟩, last) := by
  show (if g.at_.index < last then _ else _) = _
  rw [ite_eq_left h]
theorem place_stays {tracks : Bool} {g : Fiber} {last index : Nat} (h : ¬ g.at_.index < last) : placeChild tracks (some g) last index = (⟨index, some g, false⟩, g.at_.index) := by
  show (if g.at_.index < last then _ else _) = _
  rw [ite_eq_right h]
theorem place_old (tracks : Bool) (f : Option Fiber) (last index : Nat) : (placeChild tracks f last index).1.old = f := by
  cases f with
  | none => rfl
  | some g => by_cases h : g.at_.index < last
              · rw [place_moved h]
              · rw [place_stays h]

/-- `placeChild` for a child, with what comes after it. -/
theorem planned_cons {old rest : List Fiber} {f : Option Fiber} {last index : Nat} {t : Tree} {ts : List Tree} {ps : List (Option Plan)} {gone : List Fiber} (out : List Fiber)
    (form : ∀ g, f = some g → ∃ key, formOf t = some (g.form, key)) (split : old.Perm (out ++ f.toList ++ rest)) (h : Planned rest (placeChild true f last index).2 ts ps gone) :
    Planned old last (t :: ts) (some (placeChild true f last index).1 :: ps) (out ++ gone) := by
  have fit : Fit (some (placeChild true f last index).1 :: ps) (t :: ts) := by
    refine ⟨fun q hq => ?_, h.fit⟩
    obtain rfl := Option.some.inj hq
    refine ⟨fun e => ?_, fun x hx => form x (by rw [place_old] at hx; exact hx)⟩
    rw [place_old] at e; subst e; rfl
  have split' : old.Perm (out ++ gone ++ usedOf (some (placeChild true f last index).1 :: ps)) := by
    rw [usedOf_cons, Option.bind_some, place_old]
    refine split.trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact ((h.split.append_left f.toList).trans (List.perm_append_comm_assoc ..)).append_left out
  refine ⟨fit, split', ?_, ?_⟩ <;> rw [keptOf_cons]
  · cases f with
    | none => exact h.sorted
    | some g =>
      by_cases lt : g.at_.index < last
      · rw [place_moved lt] at h ⊢; exact h.sorted
      · rw [place_stays lt] at h ⊢; exact List.pairwise_cons.2 ⟨h.from_, h.sorted⟩
  · cases f with
    | none => exact h.from_
    | some g =>
      by_cases lt : g.at_.index < last
      · rw [place_moved lt] at h ⊢; exact h.from_
      · rw [place_stays lt] at h ⊢
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Nat.le_of_not_lt lt
        · exact Nat.le_trans (Nat.le_of_not_lt lt) (h.from_ x hx)

theorem planned_none {old : List Fiber} {last : Nat} {t : Tree} {ts : List Tree} {ps : List (Option Plan)} {gone : List Fiber} (h : Planned old last ts ps gone) : Planned old last (t :: ts) (none :: ps) gone :=
  ⟨⟨fun _ e => (nomatch e), h.fit⟩, h.split, h.sorted, h.from_⟩

theorem fromMap_planned : ∀ (ts : List Tree) (rest : List Fiber) (last index : Nat), (rest.map nameOf).Nodup → Planned rest last ts (fromMap true rest last index ts).1 (fromMap true rest last index ts).2
  | [], rest, last, index, _ => ⟨trivial, by simp [fromMap, usedOf], .nil, fun _ h => nomatch h⟩
  | t :: ts, rest, last, index, h => by
    unfold fromMap
    cases ht : formOf t with
    | none => exact planned_none (fromMap_planned ts rest last (index + 1) h)
    | some fk =>
      obtain ⟨form, key⟩ := fk
      cases hf : lookFor rest (nameFor index key) form with
      | none =>
        have := planned_cons (old := rest) (t := t) (index := index) (last := last) (f := none) [] (fun _ e => nomatch e) (by simp) (fromMap_planned ts rest _ (index + 1) h)
        simp only [hf]; exact this
      | some g =>
        unfold lookFor at hf
        have both := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at both
        have mem := List.mem_of_find?_eq_some hf
        have rest' := (List.filter_sublist (p := (nameOf · != nameOf g)) (l := rest)).map nameOf
        have := planned_cons (old := rest) (t := t) (index := index) (last := last) (f := some g) [] (fun _ e => by cases e; exact ⟨key, by rw [ht, both.2]⟩)
          (by simpa using take_out h mem) (fromMap_planned ts _ _ (index + 1) (h.sublist rest'))
        rw [both.1] at this
        simp only [lookFor, hf]; exact this

/-- What is so of the fibers that React has: no two have the same key, and they are in the order of their positions. -/
structure Ordered (old : List Fiber) : Prop where
  names : (old.map nameOf).Nodup
  sorted : old.Pairwise fun f g => f.at_.index < g.at_.index

theorem Ordered.sublist {old rest : List Fiber} (h : Ordered old) (sub : rest.Sublist old) : Ordered rest := ⟨h.names.sublist (sub.map _), h.sorted.sublist sub⟩

/-- `reconcileChildrenArray` -/
theorem inOrder_planned : ∀ (ts : List Tree) (old : List Fiber) (last index : Nat), Ordered old → Planned old last ts (inOrder true last index old ts).1 (inOrder true last index old ts).2
  | [], old, last, index, _ => by unfold inOrder; exact ⟨trivial, by simp [usedOf], .nil, fun _ h => nomatch h⟩
  | t :: ts, [], last, index, _ => by unfold inOrder; exact fromMap_planned (t :: ts) [] last index .nil
  | t :: ts, f :: old, last, index, h => by
    have byKey : Planned (f :: old) last (t :: ts) (fromMap true (mapRemainingChildren (f :: old)) last index (t :: ts)).1 (fromMap true (mapRemainingChildren (f :: old)) last index (t :: ts)).2 := by
      rw [map_is h.names]; exact fromMap_planned (t :: ts) (f :: old) last index h.names
    unfold inOrder
    cases ht : formOf t with
    | none => exact byKey
    | some fk =>
      obtain ⟨form, key⟩ := fk
      have parts : (f :: old).Perm ((nextOld index f old).1.toList ++ (nextOld index f old).2) ∧ Ordered (nextOld index f old).2 := by
        unfold nextOld; split
        · exact ⟨.refl _, h⟩
        · exact ⟨.refl _, h.sublist (List.sublist_cons_self _ _)⟩
      simp only
      split
      · generalize nextOld index f old = n at parts
        obtain ⟨here, later⟩ := n
        refine planned_cons _ (fun g e => ?_) (parts.1.trans ?_) (inOrder_planned ts later _ (index + 1) parts.2)
        · obtain ⟨-, hg⟩ := Option.filter_eq_some_iff.1 e
          exact ⟨key, by rw [ht, show form = g.form from (LawfulBEq.eq_of_beq hg).symm]⟩
        · cases here with
          | none => exact .refl _
          | some g => by_cases e : (g.form == form) = true <;> simp [outOf, Option.filter, e]
      · exact byKey

/-- One child: what its plan is, and what goes. -/
theorem single_planned {old : List Fiber} (t : Tree) (h : Ordered old) : Planned old 0 [t] [(single true old t).1] (single true old t).2 := by
  have new (g : List Fiber) (e : old = g) (form : Form) (key : Option Units) (ht : formOf t = some (form, key)) : Planned old 0 [t] [some ⟨0, none, true⟩] g :=
    ⟨⟨fun q hq => by cases hq; exact ⟨fun _ => rfl, fun _ e => nomatch e⟩, trivial⟩, by subst e; simp [usedOf, Option.bind], .nil, fun _ h => nomatch h⟩
  have same {g : Fiber} {rest : List Fiber} (split : old.Perm (g :: rest)) (key : Option Units) (ht : formOf t = some (g.form, key)) : Planned old 0 [t] [some ⟨0, some g, false⟩] rest := by
    refine ⟨⟨fun q hq => by cases hq; exact ⟨fun e => (nomatch e), fun x hx => by cases hx; exact ⟨key, ht⟩⟩, trivial⟩, ?_, ?_, fun _ _ => Nat.zero_le _⟩
    · have : usedOf [some ⟨0, some g, false⟩] = [g] := rfl
      rw [this]; exact split.trans (List.perm_append_singleton g rest).symm
    · have : keptOf [some ⟨0, some g, false⟩] = [g] := rfl
      rw [this]; exact List.pairwise_singleton _ _
  unfold single
  split
  · exact ⟨⟨fun _ e => (nomatch e), trivial⟩, by simp [usedOf], .nil, fun _ h => nomatch h⟩
  · next key ht =>
    cases old with
    | nil => exact new [] rfl _ _ ht
    | cons g rest =>
      by_cases e : (g.form == .text) = true
      · simp only [e, ite_true]
        exact same (.refl _) key (by rw [ht, show g.form = .text from LawfulBEq.eq_of_beq e])
      · simp only [e]; exact new _ rfl _ _ ht
  · next form key _ ht =>
    have whole := List.takeWhile_append_dropWhile (p := (·.at_.key != key)) (l := old)
    cases hr : old.dropWhile (·.at_.key != key) with
    | nil => exact new _ rfl _ _ ht
    | cons g rest =>
      rw [hr] at whole
      by_cases e : (g.form == form) = true
      · simp only [e, ite_true]
        exact same ((List.Perm.of_eq whole.symm).trans List.perm_middle) key (by rw [ht, show g.form = form from LawfulBEq.eq_of_beq e])
      · simp only [e]; exact new _ rfl _ _ ht

/-! ## The positions -/

theorem fromMap_aligned (tracks : Bool) : ∀ (ts : List Tree) (rest : List Fiber) (last index : Nat), Aligned index (fromMap tracks rest last index ts).1 ts
  | [], _, _, _ => trivial
  | t :: ts, rest, last, index => by
    unfold fromMap
    cases ht : formOf t with
    | none => exact ⟨by rw [ht]; rfl, fun _ e => (nomatch e), fromMap_aligned tracks ts ..⟩
    | some fk => exact ⟨by rw [ht]; rfl, fun q e => by cases e; exact place_index .., fromMap_aligned tracks ts ..⟩
where
  place_index (tracks : Bool) (f : Option Fiber) (last index : Nat) : (placeChild tracks f last index).1.index = index := by
    cases f with
    | none => rfl
    | some g => by_cases h : g.at_.index < last
                · rw [place_moved h]
                · rw [place_stays h]

theorem inOrder_aligned (tracks : Bool) : ∀ (ts : List Tree) (old : List Fiber) (last index : Nat), Aligned index (inOrder tracks last index old ts).1 ts
  | [], _, _, _ => by unfold inOrder; trivial
  | t :: ts, [], last, index => by unfold inOrder; exact fromMap_aligned tracks (t :: ts) ..
  | t :: ts, f :: old, last, index => by
    unfold inOrder
    cases ht : formOf t with
    | none => exact fromMap_aligned tracks (t :: ts) ..
    | some fk =>
      simp only
      split
      · exact ⟨by rw [ht]; rfl, fun q e => by cases e; exact fromMap_aligned.place_index .., inOrder_aligned tracks ts ..⟩
      · exact fromMap_aligned tracks (t :: ts) ..

/-! ## A first render -/

/-- Plans without a fiber of before. What is below something new isn't put at a place. -/
def New (ps : List (Option Plan)) : Prop := ∀ q, some q ∈ ps → q.old = none ∧ q.isPlaced = false

theorem fromMap_new : ∀ (ts : List Tree) (last index : Nat), New (fromMap false [] last index ts).1 ∧ (fromMap false [] last index ts).2 = []
  | [], _, _ => ⟨fun _ h => (nomatch h), rfl⟩
  | t :: ts, last, index => by
    unfold fromMap
    cases ht : formOf t with
    | none =>
      have := fromMap_new ts last (index + 1)
      exact ⟨fun q h => this.1 q ((List.mem_cons.1 h).resolve_left (fun e => nomatch e)), this.2⟩
    | some fk =>
      have := fromMap_new ts last (index + 1)
      refine ⟨fun q h => ?_, this.2⟩
      rcases List.mem_cons.1 h with e | h
      · cases e; exact ⟨rfl, rfl⟩
      · exact this.1 q h

theorem inOrder_new (ts : List Tree) : New (inOrder false 0 0 [] ts).1 ∧ (inOrder false 0 0 [] ts).2 = [] := by
  cases ts with
  | nil => unfold inOrder; exact ⟨fun _ h => (nomatch h), rfl⟩
  | cons t ts => unfold inOrder; exact fromMap_new (t :: ts) 0 0

theorem single_new (t : Tree) : New [(single false [] t).1] ∧ (single false [] t).2 = [] := by
  unfold single
  split
  · exact ⟨fun q h => by simp at h, rfl⟩
  · exact ⟨fun q h => by cases List.mem_singleton.1 h; exact ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨fun q h => by cases List.mem_singleton.1 h; exact ⟨rfl, rfl⟩, rfl⟩

end ReactDom.Page
