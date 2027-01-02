import ReactDom.Fibers

/-!
# Which fibers stay, on lists

When a fiber has other children than before, React looks for each of them among the fibers that were there, one behind the other, and changes these in place. Here is the same as functions on lists,
without a store. `olds` are the fibers of before with their numbers. A child comes as its form (`formOf`), and *none* is one that shows nothing. What comes back is what becomes of each child that
shows something (`Fate`), and which fibers of before go, in React's order.

`reconcile_gives` in `Children.lean` says that React's functions do this on a store, for every list and every kind of component. So who wants to know which component keeps its state can think about
`fatesOf`, and forget the store.

`Update.lean` has the same functions for trees without components.
-/

namespace ReactDom.Client.Tree

/-! ## On lists -/

/-- A fiber of before: its number, and what it was when the children were compared -/
abbrev Old := Nat × FiberNode

/-- Fibers of before by their key, or by their position where there is none -/
abbrev OldMap := List ((Nat ⊕ Units) × Old)

/-- What becomes of a child: its form, its position, the fiber of before that stays for it, and the flags that it gets from `placeChild`. With 2 in them it has to be put at its place. -/
structure Fate where
  form : Form
  index : Nat
  old : Option Old
  flags : Nat

/-- `placeChild`, line 3612: the flags of a child, and the last index of those that stay where they are -/
def placed (tracks : Bool) (old : Option Old) (last : Nat) : Nat × Nat := match tracks, old with
  | false, _ => (1048576, last)
  | true, some (_, v) => if v.index < last then (2, last) else (0, v.index)
  | true, none => (134217730, last)

def nameFor (index : Nat) : Option Units → Nat ⊕ Units
  | some k => .inr k
  | none => .inl index

/-- The second and the third loop of `reconcileChildrenArray`, lines 3951 and 3967: each child finds its fiber by its key, or by its position. What nobody has found goes. -/
def byName (tracks : Bool) : OldMap → (index last : Nat) → List (Option Form) → List Fate × List Nat
  | map, _, _, [] => ([], map.map (·.2.1))
  | map, index, last, none :: forms => byName tracks map (index + 1) last forms
  | map, index, last, some form :: forms =>
    let name := nameFor index form.key
    let old := (map.lookup name).filter (·.2.isFor form)
    let (flags, last) := placed tracks old last
    let (fates, gone) := byName tracks (if old.isSome then map.filter (·.1 != name) else map) (index + 1) last forms
    (⟨form, index, old, flags⟩ :: fates, gone)

/-- `mapRemainingChildren`, line 3598 -/
def named : List Old → OldMap → OldMap
  | [], map => map
  | (c, v) :: olds, map =>
    let name := nameFor v.index v.key
    named olds (if map.any (·.1 == name) then map.map fun e => if e.1 == name then (name, (c, v)) else e else map ++ [(name, (c, v))])

/-- The fiber that a child is compared with, and those behind it. Where a child showed nothing, the positions of before have a gap. -/
def nextOld (index : Nat) (o : Old) (olds : List Old) : Option Old × List Old := if o.2.index > index then (none, o :: olds) else (some o, olds)

/-- `reconcileChildrenArray`, line 3905: as long as the keys are the same, the next fiber is the one of the next child. -/
def inOrder (tracks : Bool) : List Old → (index last : Nat) → List (Option Form) → List Fate × List Nat
  | olds, _, _, [] => ([], olds.map (·.1))
  | [], index, last, forms => byName tracks [] index last forms
  | o :: olds, index, last, none :: forms => byName tracks (named (o :: olds) []) index last (none :: forms)
  | o :: olds, index, last, some form :: forms =>
    let (here, later) := nextOld index o olds
    if form.key = here.bind (·.2.key) then
      let old := here.filter (·.2.isFor form)
      let (flags, last) := placed tracks old last
      let (fates, gone) := inOrder tracks later (index + 1) last forms
      (⟨form, index, old, flags⟩ :: fates, (if old.isNone then here.toList.map (·.1) else []) ++ gone)
    else byName tracks (named (o :: olds) []) index last (some form :: forms)
termination_by _ _ _ forms => forms.length

theorem nextOld_is (index : Nat) (o : Old) (olds : List Old) :
    nextOld index o olds = (none, o :: olds) ∧ index < o.2.index ∨ nextOld index o olds = (some o, olds) ∧ o.2.index ≤ index := by
  unfold nextOld; split
  · next h => exact .inl ⟨rfl, h⟩
  · next h => exact .inr ⟨rfl, Nat.le_of_not_lt h⟩

/-- One child, line 4092 and 4233: which fiber of before stays for it, and which ones go. A text takes the first one when that's a text, too, and everything else the first one with its key. -/
def pick (olds : List Old) (form : Form) : Option Old × List Nat :=
  let others := if form.tag = 6 then [] else olds.takeWhile (·.2.key != form.key)
  match olds.drop others.length with
  | (c, v) :: rest => if (if form.tag = 6 then v.tag == 6 else v.isFor form) then (some (c, v), (others ++ rest).map (·.1)) else (none, olds.map (·.1))
  | [] => (none, olds.map (·.1))

def single (tracks : Bool) (olds : List Old) (form : Form) : List Fate × List Nat :=
  let (old, gone) := pick olds form
  ([⟨form, 0, old, if tracks && old.isNone then 134217730 else 0⟩], gone)

/-- What React looks at in the content of a fiber: of a fragment without a key and a ref only what is in it. -/
def contentIn : Val → Val
  | v@(.obj _ (.element type none props)) => if objectIs type fragment && props.get "ref" matches .undefined then props.get children else v
  | v => v

/-- `reconcileChildFibersImpl`, line 4078: what becomes of each child that shows something, and which fibers go. Of a fragment without a key only the content comes here (`contentIn`). -/
def fatesOf (tracks : Bool) (olds : List Old) : Val → Option (List Fate × List Nat)
  | .obj _ (.list items) => (items.mapM formOf).map (inOrder tracks olds 0 0)
  | child => (formOf child).map fun
    | none => ([], olds.map (·.1))
    | some form => single tracks olds form

/-! ## Each fiber of before stays once at most -/

/-- The fibers of before, one behind the other -/
def Line : Option Nat → List Old → Prop
  | first, [] => first = none
  | first, (c, v) :: rest => first = some c ∧ Line v.sibling rest

theorem byName_uses (tracks : Bool) : ∀ (forms : List (Option Form)) (map : OldMap) (index last : Nat),
    ∀ f ∈ (byName tracks map index last forms).1, ∀ o, f.old = some o → o ∈ map.map (·.2)
  | [], _, _, _, _, h, _, _ => nomatch h
  | none :: forms, map, index, last, f, h, o, ho => byName_uses tracks forms map (index + 1) last f h o ho
  | some form :: forms, map, index, last, f, h, o, ho => by
    unfold byName at h
    simp only at h
    rcases List.mem_cons.1 h with rfl | h
    · obtain ⟨hl, -⟩ := Option.filter_eq_some_iff.1 ho
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hl
      rw [e]; simp
    · have := byName_uses tracks forms _ _ _ f h o ho
      split at this
      · exact ((List.filter_sublist (l := map)).map _).subset this
      · exact this

/-- The map has each name once, and under it the last fiber with this name. -/
theorem named_right : ∀ (olds : List Old) (map : OldMap), (map.map (·.1)).Nodup → (∀ e ∈ map, e.1 = nameFor e.2.2.index e.2.2.key) →
    ((named olds map).map (·.1)).Nodup ∧ (∀ e ∈ named olds map, e.1 = nameFor e.2.2.index e.2.2.key) ∧ ∀ e ∈ named olds map, e.2 ∈ olds ∨ e ∈ map
  | [], map, h, h' => ⟨h, h', fun e he => .inr he⟩
  | (c, v) :: olds, map, h, h' => by
    unfold named
    simp only
    split
    · next any =>
      have names : (map.map fun e => if (e.1 == nameFor v.index v.key) = true then (nameFor v.index v.key, (c, v)) else e).map (·.1) = map.map (·.1) := by
        rw [List.map_map]
        refine List.map_congr_left fun e _ => ?_
        simp only [Function.comp]
        split
        · next e' => exact (eq_of_beq e').symm
        · rfl
      obtain ⟨a, b, d⟩ := named_right olds _ (names ▸ h) fun e he => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        split
        · rfl
        · exact h' e' he'
      refine ⟨a, b, fun e he => ?_⟩
      rcases d e he with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · obtain ⟨e', he', rfl⟩ := List.mem_map.1 h
        split
        · exact .inl List.mem_cons_self
        · exact .inr he'
    · next none_ =>
      obtain ⟨a, b, d⟩ := named_right olds (map ++ [(nameFor v.index v.key, (c, v))]) (by
        rw [List.map_append, List.nodup_append]
        refine ⟨h, by simp, fun x hx y hy e => none_ ?_⟩
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
        exact List.any_eq_true.2 ⟨e', he', by rw [e, hy]; exact beq_self_eq_true _⟩) fun e he => by
        rcases List.mem_append.1 he with he | he
        · exact h' e he
        · rw [List.mem_singleton.1 he]
      refine ⟨a, b, fun e he => ?_⟩
      rcases d e he with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_append.1 h with h | h
        · exact .inr h
        · rw [List.mem_singleton.1 h]; exact .inl List.mem_cons_self

theorem inOrder_uses (tracks : Bool) : ∀ (forms : List (Option Form)) (olds : List Old) (index last : Nat), ∀ f ∈ (inOrder tracks olds index last forms).1, ∀ o, f.old = some o → o ∈ olds
  | [], olds, _, _, f, h, _, _ => by unfold inOrder at h; cases h
  | child :: forms, [], index, last, f, h, o, ho => by unfold inOrder at h; exact byName_uses tracks (child :: forms) [] index last f h o ho
  | child :: forms, o' :: olds, index, last, f, h, o, ho => by
    have map : ∀ cs, f ∈ (byName tracks (named (o' :: olds) []) index last cs).1 → o ∈ o' :: olds := fun cs h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (byName_uses tracks _ _ _ _ f h o ho)
      exact ((named_right (o' :: olds) [] .nil (fun _ h => nomatch h)).2.2 e he).resolve_right fun h => nomatch h
    cases child with
    | none => unfold inOrder at h; exact map _ h
    | some form =>
      unfold inOrder at h
      simp only at h
      split at h
      · rcases nextOld_is index o' olds with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h
        · rcases List.mem_cons.1 h with rfl | h
          · cases ho
          · exact inOrder_uses tracks forms _ _ _ f h o ho
        · rcases List.mem_cons.1 h with rfl | h
          · obtain ⟨h, -⟩ := Option.filter_eq_some_iff.1 (show Option.filter (·.2.isFor form) (some o') = some o from ho)
            cases h; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (inOrder_uses tracks forms _ _ _ f h o ho)
      · exact map _ h
termination_by forms => forms.length

theorem inOrder_nil (tracks : Bool) (olds : List Old) (index last : Nat) : inOrder tracks olds index last [] = ([], olds.map (·.1)) := by unfold inOrder; rfl
theorem inOrder_new (tracks : Bool) (index last : Nat) (form : Option Form) (forms : List (Option Form)) :
    inOrder tracks [] index last (form :: forms) = byName tracks [] index last (form :: forms) := by unfold inOrder; rfl

theorem pick_cons {form : Form} (text : form.tag ≠ 6) (c : Nat) (v : FiberNode) (olds : List Old) : pick ((c, v) :: olds) form =
    if v.key = form.key then (if v.isFor form then (some (c, v), olds.map (·.1)) else (none, c :: olds.map (·.1))) else ((pick olds form).1, c :: (pick olds form).2) := by
  unfold pick
  simp only [ite_eq_right text]
  by_cases h : v.key = form.key
  · rw [ite_eq_left h, List.takeWhile_cons, ite_eq_right (by simp [h])]
    simp
  · rw [ite_eq_right h, List.takeWhile_cons, ite_eq_left (by simpa using h)]
    simp only [List.length_cons, List.drop_succ_cons]
    split
    · split <;> simp
    · simp

theorem pick_mem {form : Form} (olds : List Old) : ∀ o, (pick olds form).1 = some o → o ∈ olds := fun o h => by
  unfold pick at h
  simp only at h
  split at h
  · next c v rest e =>
    generalize (if form.tag = 6 then v.tag == 6 else v.isFor form) = is at h
    cases is with
    | true => cases h; exact List.mem_of_mem_drop (e ▸ List.mem_cons_self)
    | false => cases h
  · cases h

/-! ## Nothing stays and goes -/

/-- The fibers of before that stay for some children -/
def stays (fates : List Fate) : List Nat := fates.filterMap fun fate => fate.old.map (·.1)

theorem lookup_count (name : Nat ⊕ Units) (x : Nat) : ∀ {map : OldMap} {o : Old}, map.lookup name = some o →
    ((map.filter (·.1 != name)).map (·.2.1)).count x + [o.1].count x ≤ (map.map (·.2.1)).count x
  | (n, o') :: map, o, h => by
    rw [List.lookup_cons] at h
    have rest : ((map.filter (·.1 != name)).map (·.2.1)).count x ≤ (map.map (·.2.1)).count x := ((List.filter_sublist (l := map)).map _).count_le x
    cases e : name == n with
    | true =>
      rw [e] at h; cases h
      have e' : n = name := (eq_of_beq e).symm
      rw [List.filter_cons, ite_eq_right (by simp [e'])]
      simp only [List.map_cons, List.count_cons, List.count_nil] at rest ⊢
      omega
    | false =>
      rw [e] at h
      have ih := lookup_count name x h
      have ne : (n != name) = true := by simpa using fun h => (beq_eq_false_iff_ne.1 e) h.symm
      rw [List.filter_cons, ite_eq_left ne]
      simp only [List.map_cons, List.count_cons, List.count_nil] at ih ⊢
      omega

theorem byName_count (tracks : Bool) (x : Nat) : ∀ (forms : List (Option Form)) (map : OldMap) (index last : Nat),
    (stays (byName tracks map index last forms).1 ++ (byName tracks map index last forms).2).count x ≤ (map.map (·.2.1)).count x
  | [], map, _, _ => by simp [byName, stays]
  | none :: forms, map, index, last => by unfold byName; exact byName_count tracks x forms map (index + 1) last
  | some form :: forms, map, index, last => by
    unfold byName
    simp only
    cases h : Option.filter (fun o : Old => o.2.isFor form) (map.lookup (nameFor index form.key)) with
    | none =>
      have ih := byName_count tracks x forms map (index + 1) (placed tracks none last).2
      simpa [stays] using ih
    | some o =>
      obtain ⟨hl, -⟩ := Option.filter_eq_some_iff.1 h
      have ih := byName_count tracks x forms (map.filter (·.1 != nameFor index form.key)) (index + 1) (placed tracks (some o) last).2
      have := lookup_count (nameFor index form.key) x hl
      simp only [Option.isSome_some, ite_true, stays, List.filterMap_cons, Option.map_some, List.cons_append, List.count_cons, List.count_nil] at ih this ⊢
      omega

theorem replace_count (name : Nat ⊕ Units) (o : Old) (x : Nat) : ∀ {map : OldMap}, (map.map (·.1)).Nodup →
    ((map.map fun e => if (e.1 == name) = true then (name, o) else e).map (·.2.1)).count x ≤ (map.map (·.2.1)).count x + [o.1].count x
  | [], _ => by simp
  | (n, o') :: map, nodup => by
    rw [List.map_cons, List.nodup_cons] at nodup
    have ih := replace_count name o x nodup.2
    by_cases e : n = name
    · subst e
      have same : (map.map fun e => if (e.1 == n) = true then (n, o) else e) = map := by
        rw [List.map_congr_left (g := id) fun e he => ?_, List.map_id]
        have : e.1 ≠ n := fun h => nodup.1 (List.mem_map.2 ⟨e, he, h⟩)
        simp [this]
      rw [List.map_cons, same]
      simp only [beq_self_eq_true, ite_true, List.map_cons, List.count_cons, List.count_nil]
      omega
    · rw [List.map_cons]
      simp only [show (n == name) = false by simpa using e, Bool.false_eq_true, ite_false, List.map_cons, List.count_cons] at ih ⊢
      omega

theorem named_count (x : Nat) : ∀ (olds : List Old) (map : OldMap), (map.map (·.1)).Nodup → (∀ e ∈ map, e.1 = nameFor e.2.2.index e.2.2.key) →
    ((named olds map).map (·.2.1)).count x ≤ (olds.map (·.1)).count x + (map.map (·.2.1)).count x
  | [], map, _, _ => by simp [named]
  | (c, v) :: olds, map, h, h' => by
    unfold named
    simp only
    split
    · have names : (map.map fun e => if (e.1 == nameFor v.index v.key) = true then (nameFor v.index v.key, (c, v)) else e).map (·.1) = map.map (·.1) := by
        rw [List.map_map]
        refine List.map_congr_left fun e _ => ?_
        simp only [Function.comp]
        split
        · next e' => exact (eq_of_beq e').symm
        · rfl
      have ih := named_count x olds (map.map fun e => if (e.1 == nameFor v.index v.key) = true then (nameFor v.index v.key, (c, v)) else e) (by rw [names]; exact h) fun e he => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        split
        · rfl
        · exact h' e' he'
      have := replace_count (nameFor v.index v.key) (c, v) x h
      simp only [List.map_cons, List.count_cons, List.count_nil] at ih this ⊢
      omega
    · next none_ =>
      have ih := named_count x olds (map ++ [(nameFor v.index v.key, (c, v))]) (by
        rw [List.map_append, List.nodup_append]
        refine ⟨h, by simp, fun x hx y hy e => none_ ?_⟩
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
        exact List.any_eq_true.2 ⟨e', he', by rw [e, hy]; exact beq_self_eq_true _⟩) fun e he => by
        rcases List.mem_append.1 he with he | he
        · exact h' e he
        · rw [List.mem_singleton.1 he]
      rw [List.map_append, List.count_append] at ih
      simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil] at ih ⊢
      omega

theorem inOrder_count (tracks : Bool) (x : Nat) : ∀ (forms : List (Option Form)) (olds : List Old) (index last : Nat),
    (stays (inOrder tracks olds index last forms).1 ++ (inOrder tracks olds index last forms).2).count x ≤ (olds.map (·.1)).count x
  | [], olds, _, _ => by rw [inOrder_nil]; simp [stays]
  | child :: forms, [], index, last => by rw [inOrder_new]; exact byName_count tracks x (child :: forms) [] index last
  | child :: forms, o :: olds, index, last => by
    have map : ∀ cs, (stays (byName tracks (named (o :: olds) []) index last cs).1 ++ (byName tracks (named (o :: olds) []) index last cs).2).count x ≤ ((o :: olds).map (·.1)).count x := fun cs => by
      have := byName_count tracks x cs (named (o :: olds) []) index last
      have := named_count x (o :: olds) [] .nil fun _ h => nomatch h
      simp only [List.map_nil, List.count_nil] at this
      omega
    cases child with
    | none => unfold inOrder; exact map _
    | some form =>
      unfold inOrder
      simp only
      split
      · rcases nextOld_is index o olds with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
        · have ih := inOrder_count tracks x forms (o :: olds) (index + 1) (placed tracks none last).2
          simpa [stays] using ih
        · simp only [Option.filter_some]
          split
          · have ih := inOrder_count tracks x forms olds (index + 1) (placed tracks (some o) last).2
            simp only [stays, List.filterMap_cons, Option.map_some, List.cons_append, List.count_cons, List.map_cons, Option.isNone_some, Bool.false_eq_true, ite_false, List.nil_append] at ih ⊢
            omega
          · have ih := inOrder_count tracks x forms olds (index + 1) (placed tracks none last).2
            simp only [stays, List.filterMap_cons, Option.map_none, Option.isNone_none, ite_true, Option.toList_some, List.map_cons, List.map_nil, List.count_append, List.count_cons,
              List.count_nil] at ih ⊢
            omega
      · exact map _
termination_by forms => forms.length

theorem pick_count (form : Form) (x : Nat) (olds : List Old) : (((pick olds form).1.map (·.1)).toList ++ (pick olds form).2).count x ≤ (olds.map (·.1)).count x := by
  unfold pick
  simp only
  generalize ho : (if form.tag = 6 then [] else olds.takeWhile (·.2.key != form.key)) = others
  have split_ : olds = others ++ olds.drop others.length := by
    subst ho
    split
    · rfl
    · exact (List.prefix_iff_eq_append.1 (List.takeWhile_prefix _)).symm
  split
  · next c v rest e =>
    generalize (if form.tag = 6 then v.tag == 6 else v.isFor form) = is
    cases is
    · simp
    · rw [e] at split_
      rw [split_]
      simp only [ite_true, Option.map_some, Option.toList_some, List.map_append, List.map_cons, List.count_append, List.count_cons, List.count_nil]
      omega
  · simp

/-- **Each fiber of before stays once, or goes once, and not both.** With a key that is there twice one of them can also do neither, and then React has lost it. -/
theorem fatesOf_count {tracks : Bool} {olds : List Old} {child : Val} {fates : List Fate} {gone : List Nat} (h : fatesOf tracks olds child = some (fates, gone)) (x : Nat) :
    (stays fates ++ gone).count x ≤ (olds.map (·.1)).count x := by
  unfold fatesOf at h
  split at h
  · next items =>
    cases hf : items.mapM formOf with
    | none => rw [hf] at h; cases h
    | some forms =>
      rw [hf] at h
      have := inOrder_count tracks x forms olds 0 0
      simp only [Option.map_some, Option.some.injEq] at h
      rw [h] at this; exact this
  · cases hf : formOf child with
    | none => rw [hf] at h; cases h
    | some form =>
      rw [hf] at h
      cases form with
      | none => cases h; simp [stays]
      | some form =>
        have := pick_count form x olds
        simp only [Option.map_some, single, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases hp : (pick olds form).1 <;> rw [hp] at this <;> simpa [stays, hp] using this

/-- So when no fiber is there twice, none of those that stay goes, and they were all there. -/
theorem fatesOf_apart {tracks : Bool} {olds : List Old} {child : Val} {fates : List Fate} {gone : List Nat} (h : fatesOf tracks olds child = some (fates, gone)) (nodup : (olds.map (·.1)).Nodup) :
    (stays fates ++ gone).Nodup ∧ ∀ c ∈ stays fates ++ gone, c ∈ olds.map (·.1) := by
  have count := fatesOf_count h
  refine ⟨List.nodup_iff_count.2 fun c => Nat.le_trans (count c) (List.nodup_iff_count.1 nodup c), fun c hc => ?_⟩
  have := List.count_pos_iff.2 hc
  exact List.count_pos_iff.1 (Nat.lt_of_lt_of_le this (count c))

/-! ## Who is lost -/

/-- What is in the map stays or goes, as long as no name is there twice. -/
theorem byName_all (tracks : Bool) : ∀ (forms : List (Option Form)) (map : OldMap) (index last : Nat), (map.map (·.1)).Nodup → ∀ e ∈ map,
    e.2.1 ∈ stays (byName tracks map index last forms).1 ++ (byName tracks map index last forms).2
  | [], map, _, _, _, e, he => List.mem_append_right _ (List.mem_map_of_mem (f := (·.2.1)) he)
  | none :: forms, map, index, last, nodup, e, he => by unfold byName; exact byName_all tracks forms map (index + 1) last nodup e he
  | some form :: forms, map, index, last, nodup, e, he => by
    unfold byName
    simp only
    cases h : Option.filter (fun o : Old => o.2.isFor form) (map.lookup (nameFor index form.key)) with
    | none => simpa [stays] using byName_all tracks forms map (index + 1) (placed tracks none last).2 nodup e he
    | some o =>
      obtain ⟨hl, -⟩ := Option.filter_eq_some_iff.1 h
      by_cases same : e.1 = nameFor index form.key
      · obtain ⟨l₁, l₂, rfl, no⟩ := List.lookup_eq_some_iff.1 hl
        have : e = (nameFor index form.key, o) := by
          rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at nodup
          rcases List.mem_append.1 he with m | m
          · exact absurd same (nodup.2.2 _ (List.mem_map_of_mem m) _ List.mem_cons_self)
          · rcases List.mem_cons.1 m with e | m
            · exact e
            · exact absurd (List.mem_map.2 ⟨e, m, same⟩) nodup.2.1.1
        subst this
        simp [stays]
      · have ih := byName_all tracks forms (map.filter (·.1 != nameFor index form.key)) (index + 1) (placed tracks (some o) last).2 (nodup.sublist ((List.filter_sublist (l := map)).map _)) e
          (List.mem_filter.2 ⟨he, by simpa using same⟩)
        simp only [Option.isSome_some, ite_true, stays, List.filterMap_cons, Option.map_some, List.cons_append]
        exact List.mem_cons_of_mem _ ih

/-- To React both have the same name: the same key, or the same position where there is none. -/
def SameName (o o' : Old) : Prop := nameFor o'.2.index o'.2.key = nameFor o.2.index o.2.key

/-- A fiber comes into the map, or a later one with the same name comes there in its place. -/
theorem named_all : ∀ (olds : List Old) (map : OldMap), (olds.map (·.1)).Nodup →
    (∀ e ∈ map, e ∈ named olds map ∨ ∃ o' ∈ olds, nameFor o'.2.index o'.2.key = e.1) ∧ ∀ o ∈ olds, (∃ e ∈ named olds map, e.2 = o) ∨ ∃ o' ∈ olds, o'.1 ≠ o.1 ∧ SameName o o'
  | [], map, _ => ⟨fun e he => .inl he, fun _ h => nomatch h⟩
  | (c, v) :: olds, map, nodup => by
    rw [List.map_cons, List.nodup_cons] at nodup
    obtain ⟨before, new, e_new⟩ : ∃ map' : OldMap, (∀ e ∈ map, e ∈ map' ∨ nameFor v.index v.key = e.1) ∧ (nameFor v.index v.key, (c, v)) ∈ map' ∧ named ((c, v) :: olds) map = named olds map' := by
      refine ⟨_, fun e he => ?_, ?_, by rw [named]⟩
      · split
        · by_cases same : e.1 = nameFor v.index v.key
          · exact .inr same.symm
          · exact .inl (List.mem_map.2 ⟨e, he, by simp [same]⟩)
        · exact .inl (List.mem_append_left _ he)
      · split
        · next any =>
          obtain ⟨e, he, same⟩ := List.any_eq_true.1 any
          exact List.mem_map.2 ⟨e, he, by rw [ite_eq_left same]⟩
        · exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨a, b⟩ := named_all olds before nodup.2
    rw [e_new.2]
    refine ⟨fun e he => ?_, fun o ho => ?_⟩
    · rcases new e he with m | same
      · exact (a e m).imp_right fun ⟨o', ho', h⟩ => ⟨o', List.mem_cons_of_mem _ ho', h⟩
      · exact .inr ⟨_, List.mem_cons_self, same⟩
    · rcases List.mem_cons.1 ho with rfl | ho
      · rcases a _ e_new.1 with m | ⟨o', ho', h⟩
        · exact .inl ⟨_, m, rfl⟩
        · exact .inr ⟨o', List.mem_cons_of_mem _ ho', fun e => nodup.1 (e ▸ List.mem_map_of_mem ho'), h⟩
      · exact (b o ho).imp_right fun ⟨o', ho', h⟩ => ⟨o', List.mem_cons_of_mem _ ho', h⟩

theorem inOrder_all (tracks : Bool) : ∀ (forms : List (Option Form)) (olds : List Old) (index last : Nat), (olds.map (·.1)).Nodup → ∀ o ∈ olds,
    o.1 ∈ stays (inOrder tracks olds index last forms).1 ++ (inOrder tracks olds index last forms).2 ∨ ∃ o' ∈ olds, o'.1 ≠ o.1 ∧ SameName o o'
  | [], olds, _, _, _, o, ho => by rw [inOrder_nil]; exact .inl (List.mem_append_right _ (List.mem_map_of_mem ho))
  | child :: forms, [], _, _, _, o, ho => nomatch ho
  | child :: forms, o₀ :: olds, index, last, nodup, o, ho => by
    have map : ∀ cs, o.1 ∈ stays (byName tracks (named (o₀ :: olds) []) index last cs).1 ++ (byName tracks (named (o₀ :: olds) []) index last cs).2 ∨ ∃ o' ∈ o₀ :: olds, o'.1 ≠ o.1 ∧ SameName o o' :=
      fun cs =>
      ((named_all (o₀ :: olds) [] nodup).2 o ho).imp_left fun ⟨e, he, h⟩ => h ▸ byName_all tracks cs _ index last (named_right (o₀ :: olds) [] .nil fun _ h => nomatch h).1 e he
    cases child with
    | none => unfold inOrder; exact map _
    | some form =>
      unfold inOrder
      simp only
      split
      · rcases nextOld_is index o₀ olds with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
        · simpa [stays] using inOrder_all tracks forms (o₀ :: olds) (index + 1) (placed tracks none last).2 nodup o ho
        · rw [List.map_cons, List.nodup_cons] at nodup
          simp only [Option.filter_some]
          rcases List.mem_cons.1 ho with rfl | ho
          · left; split <;> simp [stays]
          · have ih (last : Nat) : o.1 ∈ stays (inOrder tracks olds (index + 1) last forms).1 ++ (inOrder tracks olds (index + 1) last forms).2 ∨ ∃ o' ∈ o₀ :: olds, o'.1 ≠ o.1 ∧ SameName o o' :=
              (inOrder_all tracks forms olds (index + 1) last nodup.2 o ho).imp_right fun ⟨o', ho', h⟩ => ⟨o', List.mem_cons_of_mem o₀ ho', h⟩
            split
            · rcases ih (placed tracks (some o₀) last).2 with h | h
              · exact .inl (by simpa [stays] using Or.inr (List.mem_append.1 h))
              · exact .inr h
            · rcases ih (placed tracks none last).2 with h | h
              · rcases List.mem_append.1 h with h | h
                · exact .inl (List.mem_append_left _ (by simpa [stays] using h))
                · exact .inl (List.mem_append_right _ (List.mem_append_right _ h))
              · exact .inr h
      · exact map _
termination_by forms => forms.length

theorem pick_all (form : Form) (olds : List Old) : ∀ o ∈ olds, (pick olds form).1 = some o ∨ o.1 ∈ (pick olds form).2 := fun o ho => by
  unfold pick
  simp only
  generalize ho' : (if form.tag = 6 then [] else olds.takeWhile (·.2.key != form.key)) = others
  have split_ : olds = others ++ olds.drop others.length := by
    subst ho'
    split
    · rfl
    · exact (List.prefix_iff_eq_append.1 (List.takeWhile_prefix _)).symm
  split
  · next c v rest e =>
    generalize (if form.tag = 6 then v.tag == 6 else v.isFor form) = is
    cases is with
    | false => exact .inr (List.mem_map_of_mem ho)
    | true =>
      rw [e] at split_
      rw [split_] at ho
      rcases List.mem_append.1 ho with m | m
      · exact .inr (List.mem_map_of_mem (List.mem_append_left _ m))
      · rcases List.mem_cons.1 m with rfl | m
        · exact .inl rfl
        · exact .inr (List.mem_map_of_mem (List.mem_append_right _ m))
  · exact .inr (List.mem_map_of_mem ho)

/-- **A fiber of before stays, or it goes, or another one had its name**, and then React has lost it. -/
theorem fatesOf_all {tracks : Bool} {olds : List Old} {child : Val} {fates : List Fate} {gone : List Nat} (h : fatesOf tracks olds child = some (fates, gone)) (nodup : (olds.map (·.1)).Nodup) :
    ∀ o ∈ olds, o.1 ∈ stays fates ++ gone ∨ ∃ o' ∈ olds, o'.1 ≠ o.1 ∧ SameName o o' := fun o ho => by
  unfold fatesOf at h
  split at h
  · next items =>
    cases hf : items.mapM formOf with
    | none => rw [hf] at h; cases h
    | some forms =>
      rw [hf] at h
      have := inOrder_all tracks forms olds 0 0 nodup o ho
      simp only [Option.map_some, Option.some.injEq] at h
      rw [h] at this; exact this
  · cases hf : formOf child with
    | none => rw [hf] at h; cases h
    | some form =>
      rw [hf] at h
      cases form with
      | none => cases h; exact .inl (List.mem_append_right _ (List.mem_map_of_mem ho))
      | some form =>
        simp only [Option.map_some, single, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases pick_all form olds o ho with e | m
        · exact .inl (List.mem_append_left _ (by simp [stays, e]))
        · exact .inl (List.mem_append_right _ m)

/-! ## The flags of the children -/

theorem placed_flags (tracks : Bool) (old : Option Old) (last : Nat) : (placed tracks old last).1 ∈ [0, 2, 1048576, 134217730] := by
  unfold placed; split <;> try split
  all_goals simp

theorem byName_flags (tracks : Bool) : ∀ (forms : List (Option Form)) (map : OldMap) (index last : Nat), ∀ f ∈ (byName tracks map index last forms).1, f.flags ∈ [0, 2, 1048576, 134217730]
  | [], _, _, _, _, h => nomatch h
  | none :: forms, map, index, last, f, h => byName_flags tracks forms map (index + 1) last f h
  | some form :: forms, map, index, last, f, h => by
    unfold byName at h
    simp only at h
    rcases List.mem_cons.1 h with rfl | h
    · exact placed_flags ..
    · exact byName_flags tracks forms _ _ _ f h

theorem inOrder_flags (tracks : Bool) : ∀ (forms : List (Option Form)) (olds : List Old) (index last : Nat), ∀ f ∈ (inOrder tracks olds index last forms).1, f.flags ∈ [0, 2, 1048576, 134217730]
  | [], olds, _, _, f, h => by rw [inOrder_nil] at h; cases h
  | child :: forms, [], index, last, f, h => by rw [inOrder_new] at h; exact byName_flags tracks _ _ _ _ f h
  | child :: forms, o :: olds, index, last, f, h => by
    cases child with
    | none => unfold inOrder at h; exact byName_flags tracks _ _ _ _ f h
    | some form =>
      unfold inOrder at h
      simp only at h
      split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact placed_flags ..
        · exact inOrder_flags tracks forms _ _ _ f h
      · exact byName_flags tracks _ _ _ _ f h
termination_by forms => forms.length

/-- A child gets no flags but these: 2 when it has to be put at its place, 134217728 when it's new, and 1048576 in a list that is new as a whole. -/
theorem fatesOf_flags {tracks : Bool} {olds : List Old} {child : Val} {made : List Fate × List Nat} (h : fatesOf tracks olds child = some made) :
    ∀ fate ∈ made.1, fate.flags ∈ [0, 2, 1048576, 134217730] := by
  unfold fatesOf at h
  split at h
  · next items =>
    cases hf : items.mapM formOf with
    | none => rw [hf] at h; cases h
    | some forms => rw [hf] at h; cases h; exact inOrder_flags tracks forms olds 0 0
  · cases hf : formOf child with
    | none => rw [hf] at h; cases h
    | some form =>
      rw [hf] at h
      cases form with
      | none => cases h; exact fun _ h => nomatch h
      | some form =>
        cases h
        intro fate hf
        rw [show (single tracks olds form).1 = [⟨form, 0, (pick olds form).1, if tracks && (pick olds form).1.isNone then 134217730 else 0⟩] from rfl, List.mem_singleton] at hf
        subst hf
        simp only
        split <;> decide

theorem fatesOf_uses {tracks : Bool} {olds : List Old} {child : Val} {made : List Fate × List Nat} (h : fatesOf tracks olds child = some made) :
    ∀ fate ∈ made.1, ∀ o, fate.old = some o → o ∈ olds := by
  unfold fatesOf at h
  split at h
  · next items =>
    cases hf : items.mapM formOf with
    | none => rw [hf] at h; cases h
    | some forms => rw [hf] at h; cases h; exact inOrder_uses tracks forms olds 0 0
  · cases hf : formOf child with
    | none => rw [hf] at h; cases h
    | some form =>
      rw [hf] at h
      cases form with
      | none => cases h; exact fun _ h => nomatch h
      | some form =>
        cases h
        intro fate hf o ho
        rw [show (single tracks olds form).1 = [⟨form, 0, (pick olds form).1, if tracks && (pick olds form).1.isNone then 134217730 else 0⟩] from rfl, List.mem_singleton] at hf
        subst hf
        exact pick_mem olds o ho

/-! ## An example -/

/-- A list item, as a form and as a fiber of before with the number `f` -/
private def item (key : Units) : Form := { tag := 5, gets := .null, key, type := .text "li" }
private def was (f index : Nat) (key : Units) : Old := (f, { tag := 5, index, key, elementType := .text "li", type := .text "li" })

/-- The fibers that stay, with the flags of each child, and those that go -/
private def short (r : List Fate × List Nat) : List (Option Nat × Nat) × List Nat := (r.1.map fun f => (f.old.map (·.1), f.flags), r.2)

-- `a b c` becomes `c a d`: `a` has to move behind `c`, `d` is new, and `b` goes.
#guard short (inOrder true [was 7 0 "a", was 8 1 "b", was 9 2 "c"] 0 0 [some (item "c"), some (item "a"), some (item "d")]) = ([(some 9, 0), (some 7, 2), (none, 134217730)], [8])
-- Of two fibers with the same key only the last one is found. The other one doesn't stay, and doesn't go either.
#guard short (inOrder true [was 7 0 "a", was 8 1 "a"] 0 0 [some (item "b"), some (item "a")]) = ([(none, 134217730), (some 8, 0)], [])

end ReactDom.Client.Tree
