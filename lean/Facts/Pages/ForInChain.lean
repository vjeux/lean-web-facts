import Facts.Pages.ForInEntry

/-!
# The objects that a loop goes through

A `for-in` loop goes through an object and everything above it. `BuiltIns.ChainForIn` notes an entry of each at the start. Here the chain is a list of objects, the last of which has no prototype, and each can have any
properties (spec 025 FR5).

`EntryAt` says in one store what an entry says of an object, and that this is so of the object now. So it holds as long as nobody changes the properties of these objects, whatever else changes.
-/

namespace Facts.Walking

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties Facts.Own Facts.Setting Facts.Making
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_record evalAll_two evalAll_cons eval_var test_is test_not evalArgs_one test_and)

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ₂ σ' τ : M.Store} {K : List (Frame M.toSorts) → Prop} {Q : Value M → M.Store → Prop} {rs : List Ref}

/-- The String keys of an object in the order of a loop, and whether each is enumerable. -/
def keysOf (σ : M.Store) (o : Ref) : List (Value M × Bool) := (names (M.propKeys σ o)).map fun k => (k, isShown σ o k)

/-- An object of the chain with its keys, and where its entry and the two Lists of it are. -/
structure Seen (M : Model) where
  object : Ref
  keys : List (Value M × Bool)
  entry : Ref
  allAt : Ref
  shownAt : Ref

/-- Its String keys. -/
def Seen.names (x : Seen M) : List (Value M) := x.keys.map (·.1)

/-- The enumerable ones. -/
def Seen.shown (x : Seen M) : List (Value M) := (x.keys.filter (·.2)).map (·.1)

/-- All that an entry speaks of: the object, the entry and its two Lists. -/
def Seen.cells (x : Seen M) : List Ref := [x.object, x.entry, x.allAt, x.shownAt]

theorem keysOf_names (σ : M.Store) (o : Ref) : (keysOf σ o).map (·.1) = names (M.propKeys σ o) := by
  unfold keysOf; rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)

theorem keysOf_shown (σ : M.Store) (o : Ref) : ((keysOf σ o).filter (·.2)).map (·.1) = (names (M.propKeys σ o)).filter (isShown σ o) := by
  unfold keysOf
  rw [List.filter_map, List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)

/-- The entry of an object says what is so of the object now. -/
structure EntryAt (σ : M.Store) (x : Seen M) : Prop where
  object : M.field σ x.entry n%"Object" = .obj x.object
  all : M.field σ x.entry n%"All" = .list x.allAt
  shown : M.field σ x.entry n%"Enumerable" = .list x.shownAt
  all_kind : M.kind σ x.allAt ≠ none
  all_elems : M.elems σ x.allAt = x.names
  shown_kind : M.kind σ x.shownAt ≠ none
  shown_elems : M.elems σ x.shownAt = x.shown
  keys : keysOf σ x.object = x.keys
  is : IsLoopable σ x.object

theorem EntryAt.there {x : Seen M} (h : EntryAt σ x) : ∀ r ∈ x.cells, There σ r := fun r hr => by
  rcases List.mem_cons.1 hr with rfl | hr
  · exact there_of_kind h.is.there
  rcases List.mem_cons.1 hr with rfl | hr
  · exact there_of_field (f := n%"Object") (by rw [h.object]; exact nofun)
  rcases List.mem_cons.1 hr with rfl | hr
  · exact there_of_kind h.all_kind
  · cases List.mem_singleton.1 hr; exact there_of_kind h.shown_kind

/-- The keys of an object depend on what it has, and on nothing else. -/
theorem keysOf_same {o : Ref} (h : M.contents τ o = M.contents σ o) : keysOf τ o = keysOf σ o := by
  have shown : isShown τ o = isShown σ o := funext fun k => by unfold isShown; rw [show M.prop τ o = M.prop σ o from congrArg Contents.prop h]
  unfold keysOf; rw [show M.propKeys τ o = M.propKeys σ o from congrArg Contents.propKeys h, shown]

theorem field_same {r : Ref} (h : M.contents τ r = M.contents σ r) (f : Name) : M.field τ r f = M.field σ r f := by
  rw [M.laws.fields_eq, M.laws.fields_eq]; exact congrArg (fun c => (find? f (Contents.fields c)).getD .absent) h

/-- It depends on these four cells alone. -/
theorem EntryAt.same {x : Seen M} (h : EntryAt σ x) (hs : ∀ r ∈ x.cells, M.contents τ r = M.contents σ r) : EntryAt τ x := by
  have m₀ := hs x.object (.head _)
  have m₁ := hs x.entry (.tail _ (.head _))
  have m₂ := hs x.allAt (.tail _ (.tail _ (.head _)))
  have m₃ := hs x.shownAt (.tail _ (.tail _ (.tail _ (.head _))))
  exact {
    object := (field_same m₁ _).trans h.object
    all := (field_same m₁ _).trans h.all
    shown := (field_same m₁ _).trans h.shown
    all_kind := by rw [show M.kind τ x.allAt = M.kind σ x.allAt from congrArg Contents.kind m₂]; exact h.all_kind
    all_elems := (congrArg Contents.elems m₂).trans h.all_elems
    shown_kind := by rw [show M.kind τ x.shownAt = M.kind σ x.shownAt from congrArg Contents.kind m₃]; exact h.shown_kind
    shown_elems := (congrArg Contents.elems m₃).trans h.shown_elems
    keys := (keysOf_same m₀).trans h.keys
    is := h.is.same (congrArg Contents.kind m₀) (field_same m₀) }

theorem EntryAt.since {x : Seen M} (h : EntryAt σ x) (hs : Since rs σ τ) (apart : ∀ r ∈ x.cells, r ∉ rs) : EntryAt τ x := h.same fun r hr => hs r (h.there r hr) (apart r hr)

theorem EntryAt.keeps {x : Seen M} (h : EntryAt σ x) (hk : Keeps σ τ) : EntryAt τ x := h.since (rs := []) (.of_keeps hk) nofun

/-- The entry and its Lists were made since `σ`, and the List at `l` is none of the cells. -/
def Fresh (σ : M.Store) (l : Ref) (x : Seen M) : Prop := (∀ r ∈ [x.entry, x.allAt, x.shownAt], M.contents σ r = .none M.toSorts) ∧ l ∉ x.cells

/-- The value of a prototype: the first of some objects, or *null*. -/
def headOf : List Ref → Value M
  | [] => .null
  | o :: _ => .obj o

/-- Each of these objects is the prototype of the one before it, and the last one has none. -/
def Linked (σ : M.Store) : List Ref → Prop
  | [] => True
  | o :: os => M.field σ o n%"Prototype" = headOf os ∧ Linked σ os

theorem Linked.same : ∀ {os : List Ref}, Linked σ os → (∀ o ∈ os, M.contents τ o = M.contents σ o) → Linked τ os
  | [], _, _ => trivial
  | o :: _, h, all => ⟨(field_same (all o (.head _)) _).trans h.1, h.2.same fun o ho => all o (.tail _ ho)⟩

/-- The object behind some others in a chain has the first one after it as its prototype. -/
theorem Linked.at_ : ∀ {before : List Ref} {o : Ref} {after : List Ref}, Linked σ (before ++ o :: after) → M.field σ o n%"Prototype" = headOf after
  | [], _, _, h => h.1
  | _ :: _, _, _, h => h.2.at_

section
variable (has : HasWalking P)
include has

/-- The loop over the chain. -/
theorem chain_loop {l : Ref} : ∀ (os : List Ref) {L : Locals M} {σ₁ : M.Store} {xs : List (Seen M)}, (∀ o ∈ os, IsLoopable σ o) → Linked σ os → Adds σ σ₁ →
    Mine σ σ₁ l (xs.map fun x => .record x.entry) → (∀ x ∈ xs, EntryAt σ₁ x ∧ Fresh σ l x) → L.size = 7 → local? L 0 = headOf os → local? L 1 = .list l → local? L 2 = .bool false →
    (∀ L' σ₂ ys, L'.size = 7 → local? L' 1 = .list l → Adds σ σ₂ → ys.map Seen.object = os → ys.map Seen.keys = os.map (keysOf σ) → Mine σ σ₂ l ((xs ++ ys).map fun x => .record x.entry) →
      (∀ x ∈ xs ++ ys, EntryAt σ₂ x ∧ Fresh σ l x) → Ends P H cx ag K σ₂ n%"BuiltIns.ChainForIn" 15 L' Q) → Ends P H cx ag K σ₁ n%"BuiltIns.ChainForIn" 2 L Q := by
  have at_ := has.fetch (a := n%"BuiltIns.ChainForIn") (by decide)
  intro os
  induction os with
  | nil =>
    intro L σ₁ xs _ _ adds mine each hs h0 h1 _ next
    refine .no (at_ 2) (fun E _ => test_not (b := true) (test_is (v := .null) (w := .null) (eval_var h0 nofun) rfl)) (next L σ₁ [] hs h1 adds rfl rfl ?_ ?_) <;> rw [List.append_nil]
    · exact mine
    · exact each
  | cons o os ih =>
    intro L σ₁ xs all linked adds mine each hs h0 h1 h2 next
    have is := all o (.head _)
    have is₁ := is.keeps adds.keeps
    have there := there_of_kind is.there
    refine .yes (at_ 2) (fun E _ => test_not (b := false) (test_is (v := .obj o) (w := .null) (eval_var h0 nofun) rfl))
      (.gives (at_ 3) (vs := [.obj o]) (fun E _ => args_var h0 rfl) (entry_of has is₁) fun x σ₂ ⟨adds₂, e, hx, new, lists, _, entered⟩ => ?_)
    subst hx
    have all₂ := adds.trans adds₂
    have same_keys : M.propKeys σ₁ o = M.propKeys σ o := congrArg Contents.propKeys (adds.keeps o there)
    have same_shown : isShown σ₁ o = isShown σ o := funext fun k => by unfold isShown; rw [show M.prop σ₁ o = M.prop σ o from congrArg Contents.prop (adds.keeps o there)]
    rw [same_keys, same_shown] at entered
    have a0 : local? (setLocal L 3 (.record e)) 0 = .obj o := (local?_apart _ (by decide)).trans h0
    have a1 : local? (setLocal L 3 (.record e)) 1 = .list l := (local?_apart _ (by decide)).trans h1
    have a2 : local? (setLocal L 3 (.record e)) 2 = .bool false := (local?_apart _ (by decide)).trans h2
    have a3 : local? (setLocal L 3 (.record e)) 3 = .record e := local?_same _ (by rw [hs]; decide)
    have mine₂ := mine.keeps adds₂.keeps
    have adds₃ : Adds σ (M.push σ₂ l (.record e)) := .element all₂ mine₂.new mine₂.there _
    have list : There σ₁ l := there_of_kind mine.there
    have push : Since [l] σ₂ (M.push σ₂ l (.record e)) := .write (.push l (.record e)) (.head _) mine₂.there
    have keys₂ : keysOf σ₂ o = keysOf σ o := by
      have shown : isShown σ₂ o = isShown σ o := funext fun k => by unfold isShown; rw [show M.prop σ₂ o = M.prop σ o from congrArg Contents.prop (all₂.keeps o there)]
      unfold keysOf; rw [show M.propKeys σ₂ o = M.propKeys σ o from congrArg Contents.propKeys (all₂.keeps o there), shown]
    obtain ⟨r, f, kind, elems⟩ := entered.all
    obtain ⟨r', f', kind', elems'⟩ := entered.shown
    have entry : EntryAt σ₂ ⟨o, keysOf σ o, e, r, r'⟩ :=
      ⟨entered.object, f, f', by rw [kind]; exact nofun, elems.trans (keysOf_names σ o).symm, by rw [kind']; exact nofun, elems'.trans (keysOf_shown σ o).symm, keys₂, is.keeps all₂.keeps⟩
    have fresh : Fresh σ l (⟨o, keysOf σ o, e, r, r'⟩ : Seen M) := by
      have news : ∀ s ∈ [e, r, r'], M.contents σ₁ s = .none M.toSorts := fun s hs => by
        rcases List.mem_cons.1 hs with rfl | hs
        · exact new
        rcases List.mem_cons.1 hs with rfl | hs
        · exact lists _ (.inl f)
        · cases List.mem_singleton.1 hs; exact lists _ (.inr f')
      refine ⟨fun s hs => adds.empty (news s hs), fun m => ?_⟩
      rcases List.mem_cons.1 m with e | m
      · exact there ((show M.contents σ l = .none M.toSorts from mine.new) ▸ congrArg (M.contents σ) e.symm)
      · exact list (news l m)
    have is₃ := is.keeps adds₃.keeps
    refine .no (at_ 4) (fun E _ => Dates.test_bool (b := false) (c := true) a2) (.no (at_ 9) (fun E _ => ?_) (.act (at_ 11) (vs := [.record e, .list l]) (fun E _ => args_var a3 (args_var a1 rfl)) (fun E _ => rfl)
      (.internal (at_ 12) (vs := []) (fun E _ => args_var a0 rfl) rfl (ordinary_is has.making.writing.objects is₃.proto rfl)
        (prototype_of has.making.writing ((kept_field adds₃.keeps there _).trans linked.1) (by cases os with | nil => exact .inl rfl | cons o' _ => exact .inr ⟨o', rfl⟩)) fun x σ₄ ⟨e', s⟩ => ?_)))
    · show about _ (readLocal (local? _ 0) _) = _
      rw [a0]
      show Res.ofExcept _ (Except.ok (isThere (M.field σ₂ o n%"TypedArrayName"))) = _
      rw [kept_field all₂.keeps there, is.typed]; rfl
    subst e'; subst s
    refine .must (at_ 13) (local?_same _ (by rw [size_setLocal, hs]; decide)) (.loop (at_ 14) (ih (xs := xs ++ [⟨o, keysOf σ o, e, r, r'⟩]) (fun o ho => all o (.tail _ ho)) linked.2 adds₃ ?_ ?_ (by simp only [size_setLocal]; exact hs)
      (local?_same _ (by simp only [size_setLocal, hs]; decide)) ?_ ?_ fun L' σ₂ ys s' b1 adds' objects keys mine' each' =>
        next L' σ₂ (⟨o, keysOf σ o, e, r, r'⟩ :: ys) s' b1 adds' (by rw [List.map_cons, objects]) (by rw [List.map_cons, keys]; rfl) ?_ ?_))
    · rw [List.map_append]; exact mine₂.push _
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨((each x hx).1.keeps adds₂.keeps).since push fun s hs m => (each x hx).2.2 (List.mem_singleton.1 m ▸ hs), (each x hx).2⟩
      · cases List.mem_singleton.1 hx; exact ⟨entry.since push fun s hs m => fresh.2 (List.mem_singleton.1 m ▸ hs), fresh⟩
    · rw [local?_apart _ (by decide), local?_apart _ (by decide)]; exact a1
    · rw [local?_apart _ (by decide), local?_apart _ (by decide)]; exact a2
    · rw [List.append_assoc] at mine'; exact mine'
    · rw [List.append_assoc] at each'; exact each'

/-- spec 025 FR5: **the chain of an object has the entries of it and of all objects above it**, for any properties. -/
theorem chain_of {o : Ref} {os : List Ref} (all : ∀ x ∈ o :: os, IsLoopable σ x) (linked : Linked σ (o :: os)) :
    EndsIn P H cx ag σ n%"BuiltIns.ChainForIn" [.obj o] fun v σ' => Adds σ σ' ∧ ∃ (l : Ref) (xs : List (Seen M)), v = .list l ∧ xs.map Seen.object = o :: os ∧ xs.map Seen.keys = (o :: os).map (keysOf σ) ∧
      Mine σ σ' l (xs.map fun x => .record x.entry) ∧ ∀ x ∈ xs, EntryAt σ' x ∧ Fresh σ l x := by
  have at_ := has.fetch (a := n%"BuiltIns.ChainForIn") (by decide)
  obtain ⟨l, σ₁, made, adds, mine⟩ := newList_mine σ ([] : List (Value M))
  exact ⟨_, has.steps n%"BuiltIns.ChainForIn" (by decide), rfl, rfl, .eval (at_ 0) (v := .list l) (σ' := σ₁) (fun E _ => made) (.eval (at_ 1) (v := .bool false) (fun E _ => rfl)
    (chain_loop has (o :: os) (xs := []) all linked adds mine nofun rfl rfl rfl rfl fun L' σ₂ ys hs h1 adds' objects keys mine' each =>
      .ret (at_ 15) (fun E _ => eval_var h1 nofun) ⟨adds', l, ys, rfl, objects, keys, mine', each⟩))⟩

end

end Facts.Walking
