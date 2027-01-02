import Facts.Pages.ForInAsked

/-!
# What an iterator asks when it comes to an object

`BuiltIns.KeysForIn` takes the entry of the object, and compares it with a new one: the same keys in the same order, and the same of them enumerable. Then it looks whether an object before this one got a key since that
this one shows. When nobody has changed the objects, all of that is so, and it returns the keys of the entry (spec 025 FR5).
-/

namespace Facts.Walking

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties EcmaEngine.ShortcutCorrect.Arguments Facts.Own Facts.Setting Facts.Making
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_record eval_prim evalAll_two evalAll_cons eval_var test_is test_not evalArgs_one test_and)

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ₂ σ' τ : M.Store} {K : List (Frame M.toSorts) → Prop} {Q : Value M → M.Store → Prop}

theorem eval_elements_of {E : Env M} {L : Locals M} {e : Exp} {r : Ref} {vs : List (Value M)} (he : eval E L e σ = .ok (.list r) σ) (hr : M.elems σ r = vs) : eval E L (.elements e) σ = .ok (.rest vs) σ := by
  show elementsOf (eval E L e σ) = _
  rw [he, ← hr]; rfl

/-- "Remove the first element from" a List that isn't empty. -/
theorem first_goes {r : Ref} {v : Value M} {vs : List (Value M)} (E : Env M) (cx : List Ref) (h : M.elems σ r = v :: vs) : Act.run .removeFirst E [(.list r : Value M)] σ cx = .ok (M.removeFirst σ r) cx := by
  show (match M.elem σ r 0 with | some _ => Acted.ok (M.removeFirst σ r) cx | none => _) = _
  rw [M.laws.elem_eq, h]; rfl

section
variable (has : HasWalking P)
include has

/-- The elements of a List, compared with those of another one that are the same. -/
theorem elements_same {b : Ref} {vs : List (Value M)} (text : ∀ v ∈ vs, isText v = true) (hb : M.elems σ b = vs) : ∀ (rest done : List (Value M)) {L : Locals M}, done ++ rest = vs → L.size = 13 → local? L 6 = .list b →
    local? L 7 = Prim.nat done.length → local? L 11 = .rest rest → (∀ L' : Locals M, L'.size = 13 → (∀ y, y ≠ 7 → y ≠ 8 → y ≠ 11 → local? L' y = local? L y) → Ends P H cx ag K σ n%"BuiltIns.KeysForIn" 4 L' Q) →
    Ends P H cx ag K σ n%"BuiltIns.KeysForIn" 15 L Q := by
  have at_ := has.fetch (a := n%"BuiltIns.KeysForIn") (by decide)
  intro rest
  induction rest with
  | nil => exact fun done L _ hs h6 h7 h11 next => .past (at_ 15) (by rw [h11]; rfl) (.loop (at_ 20) (next L hs fun _ _ _ _ => rfl))
  | cons v rest ih =>
    intro done L whole hs h6 h7 h11 next
    have mem : v ∈ vs := whole ▸ List.mem_append_right _ (.head _)
    have a8 : local? (setLocal (setLocal L 11 (.rest rest)) 8 v) 8 = v := local?_same _ (by rw [size_setLocal, hs]; decide)
    have keep (y : Nat) (n8 : (8 : Nat) ≠ y) (n11 : (11 : Nat) ≠ y) : local? (setLocal (setLocal L 11 (.rest rest)) 8 v) y = local? L y := by rw [local?_apart _ n8, local?_apart _ n11]
    have element : M.elem σ b done.length = some v := by
      rw [M.laws.elem_eq, hb, ← whole, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have there : v ≠ .absent := by rintro rfl; cases text _ mem
    refine .next (at_ 15) (by rw [h11]; rfl) (.no (at_ 16) (fun E _ => test_not (b := true) ?_) (.eval (at_ 18) (v := Prim.nat (done.length + 1)) (fun E _ => ?_) (.loop (at_ 19) (ih (done ++ [v]) (by rw [List.append_assoc]; exact whole)
      (by simp only [size_setLocal]; exact hs) ?_ ?_ ?_ fun L' s same => next L' s fun y n7 n8 n11 => (same y n7 n8 n11).trans ?_))))
    · refine (test_is (eval_var a8 there) (w := v) ?_).trans (by rw [(strings_same (text _ mem) v).2 rfl])
      show getElement (eval E _ (.var 7)) (eval E _ (.var 6) σ) = _
      rw [eval_var ((keep 6 (by decide) (by decide)).trans h6) nofun]
      show elementAt b (eval E _ (.var 7) σ) = _
      rw [eval_var ((keep 7 (by decide) (by decide)).trans h7) nofun]
      show (match M.elem σ b done.length with | some v => Res.ok v σ | none => _) = _
      rw [element]
    · exact Dates.eval_add (a := done.length) (b := 1) (eval_var ((keep 7 (by decide) (by decide)).trans h7) nofun) rfl
    · rw [local?_apart _ (by decide)]; exact (keep 6 (by decide) (by decide)).trans h6
    · rw [List.length_append]; exact local?_same _ (by rw [size_setLocal, size_setLocal, hs]; decide)
    · rw [local?_apart _ (by decide), local?_apart _ (by decide)]; exact local?_same _ (by rw [hs]; decide)
    · rw [local?_apart _ (Ne.symm n7), local?_apart _ (Ne.symm n8), local?_apart _ (Ne.symm n11)]

/-- Two Lists with the same Strings pass the comparison. -/
theorem lists_same {a b : Ref} {vs : List (Value M)} {L : Locals M} (text : ∀ v ∈ vs, isText v = true) (ha : M.elems σ a = vs) (hb : M.elems σ b = vs) (hs : L.size = 13) (h5 : local? L 5 = .list a) (h6 : local? L 6 = .list b)
    (next : ∀ L' : Locals M, L'.size = 13 → (∀ y, y ≠ 7 → y ≠ 8 → y ≠ 11 → local? L' y = local? L y) → Ends P H cx ag K σ n%"BuiltIns.KeysForIn" 4 L' Q) : Ends P H cx ag K σ n%"BuiltIns.KeysForIn" 11 L Q := by
  have at_ := has.fetch (a := n%"BuiltIns.KeysForIn") (by decide)
  have length {x : Nat} {r : Ref} {E : Env M} (hx : local? L x = .list r) (hr : M.elems σ r = vs) : eval E L (.prim .listLength [.var x]) σ = .ok (Dates.int vs.length) σ := by
    refine (eval_prim (vs := [.list r]) (args_var hx rfl)).trans ?_
    show Res.ok (Prim.nat (M.length σ r)) σ = _
    rw [M.laws.length_eq, hr]; rfl
  refine .no (at_ 11) (fun E _ => test_not (b := true) ?_) (.eval (at_ 13) (v := Prim.nat 0) (fun E _ => rfl) (.eval (at_ 14) (v := .rest vs) (fun E _ => eval_elements_of (eval_var (by rw [local?_apart _ (by decide)]; exact h5) nofun) ha)
    (elements_same has text hb vs [] rfl (by rw [size_setLocal, size_setLocal]; exact hs) (by rw [local?_apart _ (by decide), local?_apart _ (by decide)]; exact h6)
      (by rw [local?_apart _ (by decide)]; exact local?_same _ (by rw [hs]; decide)) (local?_same _ (by rw [size_setLocal, hs]; decide))
      fun L' s same => next L' s fun y n7 n8 n11 => (same y n7 n8 n11).trans (by rw [local?_apart _ (Ne.symm n11), local?_apart _ (Ne.symm n7)]))))
  refine (Dates.test_compare .eq (length h5 ha) (length h6 hb)).trans ?_
  rw [show decide ((vs.length : Int) = vs.length) = true from decide_eq_true rfl]

/-- Whether an object has a property with this key itself. -/
def hasKey (σ : M.Store) (o : Ref) (v : Value M) : Bool := match v.key? with
  | some k => (M.prop σ o k).isSome
  | none => false

/-- An object before this one has each String key that it has in its entry, too. -/
theorem none_came {y : Seen M} (entry : EntryAt σ y) : ∀ (n : Nat) {vs : List (Value M)} {L : Locals M}, vs.length ≤ n → (∀ v ∈ vs, isText v = true) → L.size = 13 → local? L 9 = .record y.entry → local? L 11 = .rest vs →
    (∀ L' : Locals M, L'.size = 13 → (∀ z, z ≠ 8 → z ≠ 11 → local? L' z = local? L z) → Ends P H cx ag K σ n%"BuiltIns.KeysForIn" 22 L' Q) → Ends P H cx ag K σ n%"BuiltIns.KeysForIn" 24 L Q := by
  have at_ := has.fetch (a := n%"BuiltIns.KeysForIn") (by decide)
  intro n
  induction n with
  | zero =>
    intro vs L hn _ hs h9 h11 next
    obtain rfl : vs = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    exact .such (is := hasKey σ y.object) (at_ 24) (by decide) 0 (Nat.le_refl _) (by rw [hs]; decide) (by rw [hs]; decide) h11 (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
      fun _ L' size same => .loop (at_ 28) (next L' (size.trans hs) same)
  | succ n ih =>
    intro vs L hn text hs h9 h11 next
    refine .such (is := hasKey σ y.object) (at_ 24) (by decide) vs.length (Nat.le_refl _) (by rw [hs]; decide) (by rw [hs]; decide) h11 (fun E _ v hv L' _ h8 same => ?_) (fun v rest found L' size h8 h11' same => ?_)
      fun _ L' size same => .loop (at_ 28) (next L' (size.trans hs) same)
    · have h9' : local? L' 9 = .record y.entry := (same 9 (by decide) (by decide)).trans h9
      have t := text v hv
      cases v <;> first | cases t | skip
      next s => exact test_pred (vs := [.obj y.object, .str s]) (evalAll_two (eval_field (eval_var h9' nofun) entry.object nofun) (eval_var h8 nofun)) rfl
    · have h9' : local? L' 9 = .record y.entry := (same 9 (by decide) (by decide)).trans h9
      have sub : ∀ {vs : List (Value M)}, suchThat (hasKey σ y.object) vs = some (v, rest) → v ∈ vs ∧ hasKey σ y.object v = true ∧ (∀ w ∈ rest, w ∈ vs) ∧ rest.length < vs.length := by
        intro vs
        induction vs with
        | nil => intro h; cases h
        | cons w vs ih =>
          intro h
          unfold suchThat at h
          split at h
          · next hw => cases h; exact ⟨.head _, hw, fun _ h => .tail _ h, Nat.lt_succ_self _⟩
          · obtain ⟨h₁, h₂, h₃, h₄⟩ := ih h
            exact ⟨.tail _ h₁, h₂, fun _ h => .tail _ (h₃ _ h), Nat.lt_succ_of_lt h₄⟩
      obtain ⟨mem, there, rest_, less⟩ := sub found
      have t := text v mem
      cases v <;> first | cases t | skip
      next s =>
      refine .no (at_ 25) (fun E _ => test_not (b := true) ?_) (.loop (at_ 27) (ih (by omega) (fun v hv => text v (rest_ v hv)) (size.trans hs) h9' h11' fun L₂ s₂ same₂ => next L₂ s₂ fun z n8 n11 => (same₂ z n8 n11).trans (same z n8 n11)))
      show containsOf (evalAll E L' [.field (.var 9) n%"All", .var 8] σ) = _
      rw [evalAll_two (eval_field (eval_var h9' nofun) entry.all nofun) (eval_var h8 nofun)]
      show Res.ofExcept σ (Except.ok (isAmong _ (M.elems σ y.allAt))) = _
      have names : y.names = Walking.names (M.propKeys σ y.object) := by unfold Seen.names; rw [← entry.keys]; exact keysOf_names σ y.object
      rw [entry.all_elems, (isAmong_mem (strings_same rfl)).2 (names ▸ names_all there)]; rfl

/-- The loop over the objects before this one. -/
theorem none_came_before {x : Seen M} {shown : List (Value M)} (hx : M.field σ x.entry n%"Enumerable" = .list x.shownAt) (hshown : M.elems σ x.shownAt = shown) (text : ∀ v ∈ shown, isText v = true) :
    ∀ (ys : List (Seen M)) {L : Locals M}, (∀ y ∈ ys, EntryAt σ y) → L.size = 13 → local? L 2 = .record x.entry → local? L 10 = .rest (ys.map fun y => .record y.entry) →
      (∀ L' : Locals M, L'.size = 13 → (∀ z, z ≠ 8 → z ≠ 9 → z ≠ 10 → z ≠ 11 → local? L' z = local? L z) → Ends P H cx ag K σ n%"BuiltIns.KeysForIn" 29 L' Q) → Ends P H cx ag K σ n%"BuiltIns.KeysForIn" 22 L Q := by
  have at_ := has.fetch (a := n%"BuiltIns.KeysForIn") (by decide)
  intro ys
  induction ys with
  | nil => exact fun _ hs _ h10 next => .past (at_ 22) (by rw [h10]; rfl) (next _ hs fun _ _ _ _ _ => rfl)
  | cons y ys ih =>
    intro L each hs h2 h10 next
    let L₁ := setLocal (setLocal L 10 (.rest (ys.map fun y => .record y.entry))) 9 (.record y.entry)
    have s₁ : L₁.size = 13 := by show (setLocal (setLocal L _ _) _ _).size = _; rw [size_setLocal, size_setLocal]; exact hs
    have b2 : local? L₁ 2 = .record x.entry := by show local? (setLocal (setLocal L _ _) _ _) 2 = _; rw [local?_apart _ (by decide), local?_apart _ (by decide)]; exact h2
    have b9 : local? L₁ 9 = .record y.entry := local?_same _ (by rw [size_setLocal, hs]; decide)
    have b10 : local? L₁ 10 = .rest (ys.map fun y => .record y.entry) := by show local? (setLocal (setLocal L _ _) _ _) 10 = _; rw [local?_apart _ (by decide)]; exact local?_same _ (by rw [hs]; decide)
    refine .next (at_ 22) (by rw [h10]; rfl) (.eval (at_ 23) (v := .rest shown) (fun E _ => eval_elements_of (eval_field (eval_var b2 nofun) hx nofun) hshown)
      (none_came has (each y (.head _)) shown.length (Nat.le_refl _) text (by rw [size_setLocal]; exact s₁) (by rw [local?_apart _ (by decide)]; exact b9) (local?_same _ (by rw [s₁]; decide))
        fun L₂ s₂ same₂ => ih (fun z hz => each z (.tail _ hz)) s₂ ?_ ?_ fun L₃ s₃ same₃ => next L₃ s₃ fun z n8 n9 n10 n11 => ((same₃ z n8 n9 n10 n11).trans (same₂ z n8 n11)).trans ?_))
    · rw [same₂ 2 (by decide) (by decide), local?_apart _ (by decide)]; exact b2
    · rw [same₂ 10 (by decide) (by decide), local?_apart _ (by decide)]; exact b10
    · rw [local?_apart _ (Ne.symm n11)]
      show local? (setLocal (setLocal L _ _) _ _) z = _
      rw [local?_apart _ (Ne.symm n9), local?_apart _ (Ne.symm n10)]

/-- spec 025 FR5: **KeysForIn returns the String keys of an object,** when neither it nor an object before it has changed since the loop began, and the iterator is at that object then. -/
theorem keys_asked {w : Walk M} {visited remaining : List (Value M)} {ahead behind : List (Seen M)} {x : Seen M} {o : Value M} {was : Bool} (h : Stands σ w o was visited remaining (x :: ahead) behind)
    (hx : x ∈ w.chain) (before : ∀ y ∈ behind, y ∈ w.chain) :
    EndsIn P H cx ag σ n%"BuiltIns.KeysForIn" [.obj x.object, .obj w.it] fun v σ' => v = .normal (.list x.allAt) ∧ Touches w.own σ σ' ∧ Stands σ' w o was visited remaining ahead (behind ++ [x]) := by
  have at_ := has.fetch (a := n%"BuiltIns.KeysForIn") (by decide)
  have h₁ := h.leave
  have t₁ : Touches w.own σ (M.removeFirst σ w.aheadAt) := .write .none (.shift w.aheadAt) (.tail _ (.tail _ (.tail _ (.head _)))) (h.kind _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have elems : M.elems σ w.aheadAt = .record x.entry :: ahead.map fun x => .record x.entry := congrArg Contents.elems h.ahead_has
  refine ⟨_, has.steps n%"BuiltIns.KeysForIn" (by decide), rfl, rfl, .eval (at_ 0) (v := .record x.entry) (σ' := σ) (fun E _ => ?_) (.act (at_ 1) (vs := [.list w.aheadAt]) (σ' := M.removeFirst σ w.aheadAt) (fun E _ => ?_) (fun E _ => ?_)
    (.gives (at_ 2) (vs := [.obj x.object]) (fun E _ => rfl) (entry_of has (h₁.chain.each x hx).is) fun v σ₂ ⟨adds, e, hv, _, _, _, entered⟩ => ?_))⟩
  · refine (eval_prim (vs := [.list w.aheadAt]) (evalArgs_one (eval_slot rfl (h.slot _) nofun) rfl)).trans ?_
    show (match M.elem σ w.aheadAt 0 with | some v => Prim.pure v σ | none => _) = _
    rw [M.laws.elem_eq, elems]; rfl
  · exact evalArgs_one (eval_slot rfl (h.slot _) nofun) rfl
  · exact first_goes E cx elems
  subst hv
  have h₂ := h₁.adds adds
  have t₂ := t₁.adds adds
  have entry := h₂.chain.each x hx
  have old := h₁.chain.each x hx
  have text : ∀ v ∈ x.names, isText v = true := fun v hv => by
    obtain ⟨⟨k, b⟩, hq, e⟩ := List.mem_map.1 hv
    cases e; obtain ⟨s, _, rfl, _⟩ := old.key hq; rfl
  have shown : ∀ v ∈ x.shown, isText v = true := fun v hv => by
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hv
    exact text v (List.mem_map.2 ⟨q, (List.mem_filter.1 hq).1, e⟩)
  have names : Walking.names (M.propKeys (M.removeFirst σ w.aheadAt) x.object) = x.names := by unfold Seen.names; rw [← old.keys]; exact (keysOf_names _ _).symm
  have shown_ : (Walking.names (M.propKeys (M.removeFirst σ w.aheadAt) x.object)).filter (isShown (M.removeFirst σ w.aheadAt) x.object) = x.shown := by unfold Seen.shown; rw [← old.keys]; exact (keysOf_shown _ _).symm
  rw [shown_, names] at entered
  obtain ⟨a, fa, _, ea⟩ := entered.all
  obtain ⟨b, fb, _, eb⟩ := entered.shown
  have ea : M.elems σ₂ a = x.names := ea
  have eb : M.elems σ₂ b = x.shown := eb
  -- the loop over the two Lists of an entry, written out
  obtain ⟨r₃, σ₃, made, adds₃, mine₃⟩ := newList_mine σ₂ [(.enum n%"All" : Value M), .enum n%"Enumerable"]
  have h₃ := h₂.adds adds₃
  have t₃ := t₂.adds adds₃
  have entry₃ := h₃.chain.each x hx
  have e_there : There σ₂ e := there_of_field (f := n%"Object") (by rw [entered.object]; exact nofun)
  have fa₃ : M.field σ₃ e n%"All" = .list a := (kept_field adds₃.keeps e_there _).trans fa
  have fb₃ : M.field σ₃ e n%"Enumerable" = .list b := (kept_field adds₃.keeps e_there _).trans fb
  have ea₃ : M.elems σ₃ a = x.names := by
    obtain ⟨r, f, k, el⟩ := entered.all
    cases fa.symm.trans f
    exact (congrArg Contents.elems (adds₃.keeps a (there_of_kind (by rw [k]; exact nofun)))).trans ea
  have eb₃ : M.elems σ₃ b = x.shown := by
    obtain ⟨r, f, k, el⟩ := entered.shown
    cases fb.symm.trans f
    exact (congrArg Contents.elems (adds₃.keeps b (there_of_kind (by rw [k]; exact nofun)))).trans eb
  refine .eval (at_ 3) (v := .rest [.enum n%"All", .enum n%"Enumerable"]) (σ' := σ₃) (fun E _ => ?_) ?_
  · show elementsOf (makeList (.ok [.enum n%"All", .enum n%"Enumerable"] σ₂)) = _
    rw [show makeList (.ok [(.enum n%"All" : Value M), .enum n%"Enumerable"] σ₂) = .ok (.list r₃) σ₃ from made]
    show Res.ok (Val.rest (M.elems σ₃ r₃)) σ₃ = _
    rw [mine₃.elems]
  -- the keys
  refine .next (at_ 4) rfl (.yes (at_ 5) (fun E _ => rfl) (.eval (at_ 6) (v := .list x.allAt) (fun E _ => eval_field rfl entry₃.all nofun) (.eval (at_ 7) (v := .list a) (fun E _ => eval_field rfl fa₃ nofun) (.jump (at_ 8)
    (lists_same has text entry₃.all_elems ea₃ rfl rfl rfl fun L₁ s₁ same₁ => ?_)))))
  -- those that are enumerable
  have c2 : local? L₁ 2 = .record x.entry := (same₁ 2 (by decide) (by decide) (by decide)).trans rfl
  have c3 : local? L₁ 3 = .record e := (same₁ 3 (by decide) (by decide) (by decide)).trans rfl
  have c1 : local? L₁ 1 = .obj w.it := (same₁ 1 (by decide) (by decide) (by decide)).trans rfl
  have c10 : local? L₁ 10 = .rest [.enum n%"Enumerable"] := (same₁ 10 (by decide) (by decide) (by decide)).trans rfl
  let L₂ := setLocal (setLocal L₁ 10 (.rest [])) 4 (.enum n%"Enumerable")
  have s₂ : L₂.size = 13 := by show (setLocal (setLocal L₁ _ _) _ _).size = _; rw [size_setLocal, size_setLocal]; exact s₁
  have d (y : Nat) (n4 : (4 : Nat) ≠ y) (n10 : (10 : Nat) ≠ y) : local? L₂ y = local? L₁ y := by show local? (setLocal (setLocal L₁ _ _) _ _) y = _; rw [local?_apart _ n4, local?_apart _ n10]
  have d4 : local? L₂ 4 = .enum n%"Enumerable" := local?_same _ (by rw [size_setLocal, s₁]; decide)
  refine .next (at_ 4) (by rw [c10]; rfl) (.no (at_ 5) (fun E _ => test_is (v := .enum n%"Enumerable") (w := .enum n%"All") (eval_var d4 nofun) rfl)
    (.eval (at_ 9) (v := .list x.shownAt) (fun E _ => eval_field (eval_var ((d 2 (by decide) (by decide)).trans c2) nofun) entry₃.shown nofun)
      (.eval (at_ 10) (v := .list b) (fun E _ => eval_field (eval_var ((local?_apart _ (by decide)).trans ((d 3 (by decide) (by decide)).trans c3)) nofun) fb₃ nofun)
        (lists_same has shown entry₃.shown_elems eb₃ (by rw [size_setLocal, size_setLocal]; exact s₂) (by rw [local?_apart _ (by decide)]; exact local?_same _ (by rw [s₂]; decide)) (local?_same _ (by rw [size_setLocal, s₂]; decide))
          fun L₃ s₃ same₃ => ?_))))
  have keep₃ (y : Nat) (n4 : (4 : Nat) ≠ y) (n5 : (5 : Nat) ≠ y) (n6 : (6 : Nat) ≠ y) (n10 : (10 : Nat) ≠ y) (n7 : y ≠ 7) (n8 : y ≠ 8) (n11 : y ≠ 11) : local? L₃ y = local? L₁ y := by
    rw [same₃ y n7 n8 n11, local?_apart _ n6, local?_apart _ n5]; exact d y n4 n10
  have g1 : local? L₃ 1 = .obj w.it := (keep₃ 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans c1
  have g2 : local? L₃ 2 = .record x.entry := (keep₃ 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans c2
  have g10 : local? L₃ 10 = .rest [] := by
    rw [same₃ 10 (by decide) (by decide) (by decide), local?_apart _ (by decide), local?_apart _ (by decide)]
    show local? (setLocal (setLocal L₁ _ _) _ _) 10 = _
    rw [local?_apart _ (by decide)]; exact local?_same _ (by rw [s₁]; decide)
  have behind_elems : M.elems σ₃ w.behindAt = behind.map fun y => .record y.entry := congrArg Contents.elems h₃.behind_has
  -- the objects before this one
  refine .past (at_ 4) (by rw [g10]; rfl) (.eval (at_ 21) (v := .rest (behind.map fun y => .record y.entry)) (fun E _ => eval_elements_of (eval_slot (eval_var g1 nofun) (h₃.slot _) nofun) behind_elems)
    (none_came_before has entry₃.shown entry₃.shown_elems shown behind (fun y hy => h₃.chain.each y (before y hy)) (by rw [size_setLocal]; exact s₃) (by rw [local?_apart _ (by decide)]; exact g2)
      (local?_same _ (by rw [s₃]; decide)) fun L₄ s₄ same₄ => ?_))
  have k1 : local? L₄ 1 = .obj w.it := by rw [same₄ 1 (by decide) (by decide) (by decide) (by decide), local?_apart _ (by decide)]; exact g1
  have k2 : local? L₄ 2 = .record x.entry := by rw [same₄ 2 (by decide) (by decide) (by decide) (by decide), local?_apart _ (by decide)]; exact g2
  have h₄ := h₃.reach x
  have t₄ : Touches w.own σ (M.push σ₃ w.behindAt (.record x.entry)) := .write t₃ (.push w.behindAt (.record x.entry)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (h₃.kind _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  refine .act (at_ 29) (vs := [.record x.entry, .list w.behindAt]) (fun E _ => args_var k2 (evalArgs_one (eval_slot (eval_var k1 nofun) (h₃.slot _) nofun) rfl)) (fun E _ => rfl) (.ret (at_ 30) (fun E _ => ?_) ⟨rfl, t₄, h₄⟩)
  show toCompletion (eval E L₄ (.field (.var 2) n%"All") _) = _
  rw [eval_field (eval_var k2 nofun) (h₄.chain.each x hx).all nofun]; rfl

end

end Facts.Walking
