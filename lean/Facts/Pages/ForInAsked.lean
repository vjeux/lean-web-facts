import Facts.Pages.ForInState

/-!
# What an iterator asks an object again

An iterator gives the keys that an object had at the start, and on a page it checks at each step that the object is still like that (`Facts.BuiltIns`): its keys, whether a key is enumerable, and what its prototype is.
Here each of these checks is passed when nobody has changed the objects, whatever properties they have (spec 025 FR5).
-/

namespace Facts.Walking

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties EcmaEngine.ShortcutCorrect.Arguments Facts.Own Facts.Setting Facts.Making
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_record eval_prim evalAll_two evalAll_cons eval_var test_is test_not evalArgs_one test_and)

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ₂ σ' τ : M.Store} {K : List (Frame M.toSorts) → Prop} {Q : Value M → M.Store → Prop}

/-! ## Values that are the same -/

theorem strIs_iff_eq (s t : M.Str) : M.strIs s t = true ↔ s = t := ⟨fun h => by
  have := (keyIs_eq_iff (M := M) (.str s) (.str t)).1 h
  cases this; rfl, fun h => h ▸ (keyIs_eq_iff (M := M) (.str s) (.str s)).2 rfl⟩

theorem isAmong_mem {v : Value M} (same : ∀ w, isSame v w = true ↔ v = w) : ∀ {vs : List (Value M)}, isAmong v vs = true ↔ v ∈ vs
  | [] => ⟨nofun, nofun⟩
  | w :: vs => by
    unfold isAmong
    cases h : isSame v w with
    | true => exact ⟨fun _ => (same w).1 h ▸ .head _, fun _ => rfl⟩
    | false =>
      refine ⟨fun h' => .tail _ ((isAmong_mem same).1 h'), fun h' => ?_⟩
      rcases List.mem_cons.1 h' with e | h'
      · rw [(same w).2 e] at h; cases h
      · exact (isAmong_mem same).2 h'

/-- A key is the same as another one only if it is that one. -/
theorem key_same (k : Key M.toSorts) (w : Value M) : isSame k.val w = true ↔ k.val = w := by
  cases k with
  | str s =>
    constructor
    · intro h
      cases w <;> first | cases h | skip
      next t =>
        have h : M.strIs s t = true := h
        cases (strIs_iff_eq s t).1 h; rfl
    · rintro rfl; exact (strIs_iff_eq s s).2 rfl
  | sym r =>
    constructor
    · intro h
      cases w <;> first | cases h | skip
      next t => rw [Nat.eq_of_beq_eq_true h]; rfl
    · rintro rfl; exact Nat.beq_refl r

/-! ## The keys of an object -/

theorem val_injective {k k' : Key M.toSorts} (h : k.val = k'.val) : k = k' := by cases k <;> cases k' <;> cases h <;> rfl

/-- Each String key of an object is the key of one of its properties. -/
theorem names_keys {o : Ref} {v : Value M} (hv : v ∈ names (M.propKeys σ o)) : ∃ s, v = .str s ∧ (M.prop σ o (.str s)).isSome = true := by
  obtain ⟨hv, text⟩ := List.mem_filter.1 hv
  obtain ⟨k, rfl, there⟩ := ownKeys_keys v hv
  cases k with
  | str s => exact ⟨s, rfl, there⟩
  | sym r => cases text

/-- And it's enumerable or not as `isShown` says. -/
theorem names_shown {o : Ref} {s : M.Str} {p : Property M.toSorts} (h : M.prop σ o (.str s) = some p) : isShown σ o (.str s) = isEnumerable p := by
  show (match M.prop σ o (.str s) with | some p => isEnumerable p | none => false) = _; rw [h]

/-- Every String key of an object is among its keys. -/
theorem names_all {o : Ref} {s : M.Str} (h : (M.prop σ o (.str s)).isSome = true) : (.str s : Value M) ∈ names (M.propKeys σ o) := by
  have mem : Key.str s ∈ M.propKeys σ o := by
    rw [M.laws.prop_isSome] at h
    obtain ⟨k, hk, e⟩ := List.any_eq_true.1 h
    rw [(keyIs_eq_iff _ _).1 e]; exact hk
  refine List.mem_filter.2 ⟨?_, rfl⟩
  have strings : ∀ ks : List (Key M.toSorts), Key.str s ∈ ks → Prim.arrayIndex? s = none → (.str s : Value M) ∈ Prim.stringKeys ks := by
    intro ks hm hi
    induction ks with
    | nil => cases hm
    | cons k ks ih =>
      cases k with
      | sym r => exact ih ((List.mem_cons.1 hm).resolve_left nofun)
      | str t =>
        unfold Prim.stringKeys
        rcases List.mem_cons.1 hm with e | hm
        · cases e; rw [hi]; exact .head _
        · split
          · exact ih hm
          · exact .tail _ (ih hm)
  have inserted : ∀ (n : Nat) (v : Value M) (ks : List (Nat × Value M)), (n, v) ∈ Prim.insertIndex n v ks ∧ ∀ q ∈ ks, q ∈ Prim.insertIndex n v ks := by
    intro n v ks
    induction ks with
    | nil => exact ⟨.head _, nofun⟩
    | cons q ks ih =>
      obtain ⟨m, j⟩ := q
      unfold Prim.insertIndex
      split
      · exact ⟨.head _, fun _ h => .tail _ h⟩
      · exact ⟨.tail _ ih.1, fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ .head _) fun hq => .tail _ (ih.2 q hq)⟩
  have kept : ∀ (ks : List (Key M.toSorts)) (acc : List (Nat × Value M)), ∀ q ∈ acc, q ∈ Prim.indexKeys ks acc := by
    intro ks
    induction ks with
    | nil => intro acc q hq; exact hq
    | cons k ks ih =>
      intro acc q hq
      cases k with
      | sym r => exact ih acc q hq
      | str t =>
        unfold Prim.indexKeys
        split
        · exact ih _ q ((inserted _ _ acc).2 q hq)
        · exact ih acc q hq
  have indices : ∀ (ks : List (Key M.toSorts)) (acc : List (Nat × Value M)) (n : Nat), Key.str s ∈ ks → Prim.arrayIndex? s = some n → (n, (.str s : Value M)) ∈ Prim.indexKeys ks acc := by
    intro ks
    induction ks with
    | nil => intro _ _ hm; cases hm
    | cons k ks ih =>
      intro acc n hm hi
      cases k with
      | sym r => exact ih acc n ((List.mem_cons.1 hm).resolve_left nofun) hi
      | str t =>
        unfold Prim.indexKeys
        rcases List.mem_cons.1 hm with e | hm
        · cases e; rw [hi]; exact kept _ _ _ (inserted _ _ acc).1
        · split
          · exact ih _ n hm hi
          · exact ih _ n hm hi
  have reversed : ∀ (ks : List (Nat × Value M)) (acc : List (Value M)), (∀ q ∈ ks, q.2 ∈ Prim.reverseKeys ks acc) ∧ ∀ v ∈ acc, v ∈ Prim.reverseKeys ks acc := by
    intro ks
    induction ks with
    | nil => intro acc; exact ⟨nofun, fun _ h => h⟩
    | cons p ks ih =>
      intro acc
      have := ih (p.2 :: acc)
      exact ⟨fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ this.2 _ (.head _)) (this.1 q), fun v hv => this.2 v (.tail _ hv)⟩
  unfold ownKeys
  cases hi : Prim.arrayIndex? s with
  | none => exact List.mem_append_left _ (List.mem_append_right _ (strings _ mem hi))
  | some n => exact List.mem_append_left _ (List.mem_append_left _ ((reversed _ _).1 _ (indices _ [] n mem hi)))

theorem strings_same {v : Value M} (h : isText v = true) (w : Value M) : isSame v w = true ↔ v = w := by
  cases v <;> first | cases h | skip
  next s => exact key_same (.str s) w

/-- A key with its flag is one of an object's when the object has such a property. -/
theorem EntryAt.key {x : Seen M} (h : EntryAt σ x) {k : Value M} {b : Bool} (hk : (k, b) ∈ x.keys) : ∃ s p, k = .str s ∧ M.prop σ x.object (.str s) = some p ∧ b = isEnumerable p := by
  rw [← h.keys] at hk
  obtain ⟨v, hv, e⟩ := List.mem_map.1 hk
  cases e
  obtain ⟨s, rfl, there⟩ := names_keys hv
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 there
  exact ⟨s, p, rfl, hp, names_shown hp⟩

/-- So a key is among the enumerable ones of the entry just when its property is enumerable. -/
theorem EntryAt.among {x : Seen M} (h : EntryAt σ x) {s : M.Str} {p : Property M.toSorts} (hp : M.prop σ x.object (.str s) = some p) : isAmong (.str s) x.shown = isEnumerable p := by
  have flag (b : Bool) (hb : ((.str s : Value M), b) ∈ x.keys) : b = isEnumerable p := by
    obtain ⟨t, q, e, hq, hb⟩ := h.key hb
    cases e; rw [hp] at hq; cases hq; exact hb
  rw [Bool.eq_iff_iff, isAmong_mem (strings_same rfl)]
  constructor
  · intro hm
    obtain ⟨⟨k, b⟩, hq, e⟩ := List.mem_map.1 hm
    obtain ⟨hq, hb⟩ := List.mem_filter.1 hq
    cases e; rw [← flag b hq]; exact hb
  · intro he
    refine List.mem_map.2 ⟨((.str s : Value M), true), List.mem_filter.2 ⟨?_, rfl⟩, rfl⟩
    rw [← h.keys]
    exact List.mem_map.2 ⟨.str s, names_all (by rw [hp]; rfl), by rw [names_shown hp, he]⟩

section
variable (has : HasWalking P)
include has

/-- **PropertyForIn: a key that the object had at the start is the key of a property that it still has,** and that is as enumerable as it was. -/
theorem property_asked {w : Walk M} {visited remaining : List (Value M)} {ahead behind : List (Seen M)} {x : Seen M} {o : Value M} {was : Bool} {s : M.Str} {p : Property M.toSorts}
    (h : Stands σ w o was visited remaining ahead (behind ++ [x])) (hx : x ∈ w.chain) (hp : M.prop σ x.object (.str s) = some p) :
    EndsIn P H cx ag σ n%"BuiltIns.PropertyForIn" [.obj x.object, .str s, .obj w.it] fun v σ' => Adds σ σ' ∧ ∃ d, v = .normal (.record d) ∧ M.field σ' d n%"Enumerable" = .bool (isEnumerable p) := by
  have at_ := has.fetch (a := n%"BuiltIns.PropertyForIn") (by decide)
  have entry := h.chain.each x hx
  refine ⟨_, has.steps n%"BuiltIns.PropertyForIn" (by decide), rfl, rfl, .internal (at_ 0) (vs := [.str s]) (fun E _ => rfl) rfl (ordinary_is has.making.writing.objects entry.is.get rfl)
    (own has.making.writing.owning (k := .str s) (there_of_kind entry.is.there)) fun v σ₁ hv => ?_⟩
  rw [hp] at hv
  obtain ⟨adds, d, rfl, hd⟩ := hv
  have h₁ := h.adds adds
  have entry₁ := h₁.chain.each x hx
  have flag : M.field σ₁ d n%"Enumerable" = .bool (isEnumerable p) := by
    rw [M.laws.fields_eq, hd.fields]; cases p <;> rfl
  have last : M.elem σ₁ w.behindAt (M.length σ₁ w.behindAt - 1) = some (.record x.entry) := by
    have elems : M.elems σ₁ w.behindAt = (behind ++ [x]).map fun x => .record x.entry := congrArg Contents.elems h₁.behind_has
    rw [M.laws.elem_eq, M.laws.length_eq, elems, List.map_append, List.length_append]
    exact List.getElem?_concat_length
  have shown : ∀ E : Env M, ∀ L : Locals M, local? L 4 = .record x.entry → local? L 1 = .str s → test E L (.contains (.field (.var 4) n%"Enumerable") (.var 1)) σ₁ = .ok (isEnumerable p) σ₁ := by
    intro E L h4 h1
    show containsOf (evalAll E L [.field (.var 4) n%"Enumerable", .var 1] σ₁) = _
    rw [evalAll_two (eval_field (eval_var h4 nofun) entry₁.shown nofun) (eval_var h1 nofun)]
    show Res.ofExcept σ₁ (Except.ok (isAmong _ (M.elems σ₁ x.shownAt))) = _
    rw [entry₁.shown_elems, entry₁.among ((kept_prop adds.keeps (there_of_kind entry.is.there) _).trans hp)]; rfl
  have done {L : Locals M} (h3 : local? L 3 = .record d) (h5 : local? L 5 = .bool (isEnumerable p)) : Ends P H cx ag anywhere σ₁ n%"BuiltIns.PropertyForIn" 8 L fun v σ' => Adds σ σ' ∧
      ∃ d, v = .normal (.record d) ∧ M.field σ' d n%"Enumerable" = .bool (isEnumerable p) := by
    refine .no (at_ 8) (fun E _ => test_not (b := true) ?_) (.ret (at_ 10) (fun E _ => ?_) ⟨adds, d, rfl, flag⟩)
    · refine (test_is (v := .bool (isEnumerable p)) (w := .bool (isEnumerable p)) (eval_field (eval_var h3 nofun) flag nofun) (eval_var h5 nofun)).trans ?_
      cases isEnumerable p <;> rfl
    · show toCompletion (readLocal (local? L 3) σ₁) = _
      rw [h3]; rfl
  refine .unwrap (at_ 1) rfl (.yes (at_ 2) (fun E _ => test_not (b := false) (test_is (v := .record d) (w := .undefined) rfl rfl)) (.eval (at_ 3) (v := .record x.entry) (fun E _ => ?_) (.branch (at_ 4) (b := isEnumerable p)
    (fun E _ => shown E _ rfl rfl) (fun e => ?_) fun e => ?_)))
  · refine (eval_prim (vs := [.list w.behindAt]) (evalArgs_one (eval_slot rfl (h₁.slot _) nofun) rfl)).trans ?_
    show (match M.elem σ₁ w.behindAt (M.length σ₁ w.behindAt - 1) with | some v => Prim.pure v σ₁ | none => _) = _
    rw [last]; rfl
  · exact .eval (at_ 5) (v := .bool true) (fun E _ => rfl) (.jump (at_ 6) (done rfl (by rw [e]; rfl)))
  · exact .eval (at_ 7) (v := .bool false) (fun E _ => rfl) (done rfl (by rw [e]; rfl))

/-- **PrototypeForIn: the prototype is the next object of the chain,** or *null* after the last one. -/
theorem prototype_asked {w : Walk M} {visited remaining : List (Value M)} {ahead before behind : List (Seen M)} {x : Seen M} {o : Value M} {was : Bool} (h : Stands σ w o was visited remaining ahead before)
    (chain : w.chain = behind ++ x :: ahead) : EndsIn P H cx ag σ n%"BuiltIns.PrototypeForIn" [.obj x.object, .obj w.it] fun v σ' => v = .normal (headOf (ahead.map Seen.object)) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"BuiltIns.PrototypeForIn") (by decide)
  have hx : x ∈ w.chain := by rw [chain]; exact List.mem_append_right _ (.head _)
  have entry := h.chain.each x hx
  have proto : M.field σ x.object n%"Prototype" = headOf (ahead.map Seen.object) := by
    have linked := h.chain.linked
    rw [chain, List.map_append, List.map_cons] at linked
    exact linked.at_
  have elems : M.elems σ w.aheadAt = ahead.map fun x => .record x.entry := congrArg Contents.elems h.ahead_has
  refine ⟨_, has.steps n%"BuiltIns.PrototypeForIn" (by decide), rfl, rfl, .internal (at_ 0) (vs := []) (fun E _ => rfl) rfl (ordinary_is has.making.writing.objects entry.is.proto rfl)
    (prototype_of has.making.writing proto (by cases ahead with | nil => exact .inl rfl | cons y _ => exact .inr ⟨y.object, rfl⟩)) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  have empty : ∀ E : Env M, ∀ L : Locals M, local? L 1 = .obj w.it → test E L (.pred .isEmpty [.field (.var 1) n%"Ahead"]) σ₁ = .ok (Nat.beq ahead.length 0) σ₁ := by
    intro E L h1
    refine test_pred (vs := [.list w.aheadAt]) (evalAll_cons (eval_slot (eval_var h1 nofun) (h.slot _) nofun) rfl) ?_
    show Except.ok (Nat.beq (M.length σ₁ w.aheadAt) 0) = _
    rw [M.laws.length_eq, elems, List.length_map]
  cases ahead with
  | nil => exact .unwrap (at_ 1) rfl (.yes (at_ 2) (fun E _ => empty E _ rfl) (.no (at_ 3) (fun E _ => test_not (b := true) (test_is (v := .null) (w := .null) rfl rfl)) (.jump (at_ 5)
      (.ret (at_ 9) (fun E _ => rfl) ⟨rfl, rfl⟩))))
  | cons y ahead =>
    have hy : y ∈ w.chain := by rw [chain]; exact List.mem_append_right _ (.tail _ (.head _))
    have next := h.chain.each y hy
    refine .unwrap (v := .obj y.object) (at_ 1) rfl (.no (at_ 2) (fun E _ => empty E _ rfl) (.eval (at_ 6) (v := .record y.entry) (fun E _ => ?_) (.no (at_ 7) (fun E _ => test_not (b := true) ?_) (.ret (at_ 9) (fun E _ => rfl) ⟨rfl, rfl⟩))))
    · refine (eval_prim (vs := [.list w.aheadAt]) (evalArgs_one (eval_slot rfl (h.slot _) nofun) rfl)).trans ?_
      show (match M.elem σ₁ w.aheadAt 0 with | some v => Prim.pure v σ₁ | none => _) = _
      rw [M.laws.elem_eq, elems]; rfl
    · refine (test_is (v := .obj y.object) (w := .obj y.object) rfl (eval_field rfl next.object nofun)).trans ?_
      show Res.ok (Nat.beq _ _) σ₁ = _
      rw [Nat.beq_refl]

end

end Facts.Walking
