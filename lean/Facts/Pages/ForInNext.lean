import Facts.Pages.ForInCompared

/-!
# One call of `next`

`%ForInIteratorPrototype%.next()` on a page (§14.7.5.10.2.1): the next key that an iterator gives, or that it's at the end. `next_gives` says that for an iterator with any keys to come, as long as nobody changes an
object that it goes through (spec 025 FR5).
-/

namespace Facts.Walking

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties EcmaEngine.ShortcutCorrect.Arguments Facts.Own Facts.Setting Facts.Making
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_record eval_prim evalAll_two evalAll_cons eval_var test_is test_not evalArgs_one test_and)

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ₂ σ' τ : M.Store} {K : List (Frame M.toSorts) → Prop} {Q : Value M → M.Store → Prop}

/-- The prototype of the objects that `next` returns, in every store that only differs at the cells `rs` of an iterator. -/
def Returns (σ : M.Store) (cx : List Ref) (rs : List Ref) (proto : Value M) : Prop :=
  ∃ c others realm is, cx = c :: others ∧ c ∉ rs ∧ realm ∉ rs ∧ is ∉ rs ∧ M.field σ c n%"Realm" = .record realm ∧ M.field σ realm n%"Intrinsics" = .record is ∧ M.field σ is n%"Object.prototype" = proto ∧ isThere proto = true

theorem Returns.since {rs : List Ref} {proto : Value M} (h : Returns σ cx rs proto) (hs : Since rs σ τ) : Returns τ cx rs proto := by
  obtain ⟨c, others, realm, is, e, n₁, n₂, n₃, h₁, h₂, h₃, ht⟩ := h
  have t₁ : There σ c := there_of_field (f := n%"Realm") (by rw [h₁]; exact nofun)
  have t₂ : There σ realm := there_of_field (f := n%"Intrinsics") (by rw [h₂]; exact nofun)
  have t₃ : There σ is := there_of_field (f := n%"Object.prototype") (by rw [h₃]; exact not_absent ht)
  exact ⟨c, others, realm, is, e, n₁, n₂, n₃, (hs.field t₁ n₁ _).trans h₁, (hs.field t₂ n₂ _).trans h₂, (hs.field t₃ n₃ _).trans h₃, ht⟩

theorem Returns.intrinsic {rs : List Ref} {proto : Value M} (h : Returns σ cx rs proto) : IsIntrinsic σ cx n%"Object.prototype" proto := by
  obtain ⟨c, others, realm, is, e, _, _, _, h₁, h₂, h₃, ht⟩ := h
  exact ⟨c, others, realm, is, e, h₁, h₂, h₃, ht⟩

/-- What a call of `next` returns for the keys to come, and how it leaves the store: only cells of the iterator have changed. -/
def Gives (σ : M.Store) (w : Walk M) (proto : Value M) : List (Value M) → Value M → M.Store → Prop
  | [], x, τ => Touches w.own σ τ ∧ ∃ o, x = .normal (.obj o) ∧ IsResult σ τ o proto ⟨.undefined, rfl⟩ ⟨.bool true, rfl⟩
  | k :: ks, x, τ => Touches w.own σ τ ∧ ToCome τ w ks ∧ ∃ o s, k = .str s ∧ x = .normal (.obj o) ∧ IsResult σ τ o proto ⟨.str s, rfl⟩ ⟨.bool false, rfl⟩

theorem Gives.after {w : Walk M} {proto : Value M} {x : Value M} : ∀ {ks : List (Value M)}, Gives σ₁ w proto ks x τ → Touches w.own σ σ₁ → Gives σ w proto ks x τ
  | [], ⟨t, o, e, is⟩, h => ⟨h.trans t, o, e, is.before fun _ => h.empty⟩
  | _ :: _, ⟨t, rest, o, s, k, e, is⟩, h => ⟨h.trans t, rest, o, s, k, e, is.before fun _ => h.empty⟩

/-- A List that gets an element keeps its fields, and everything else does, too. -/
theorem field_push {r : Ref} (there : M.kind σ r ≠ none) (v : Value M) (d : Ref) (f : Name) : M.field (M.push σ r v) d f = M.field σ d f := by
  rw [M.laws.fields_eq, M.laws.fields_eq, show M.fields (M.push σ r v) d = M.fields σ d from ?_]
  have := (Write.push r v).contents there d
  refine (congrArg Contents.fields this).trans ?_
  split <;> rfl

theorem keysIn_cons (x : Seen M) (xs : List (Seen M)) : keysIn (x :: xs) = x.keys ++ keysIn xs := List.flatMap_cons

/-- The keys of an entry are Strings. -/
theorem EntryAt.texts {x : Seen M} (h : EntryAt σ x) : ∀ v ∈ x.names, isText v = true := fun v hv => by
  obtain ⟨⟨k, b⟩, hq, e⟩ := List.mem_map.1 hv
  cases e; obtain ⟨s, _, rfl, _⟩ := h.key hq; rfl

section
variable (has : HasWalking P) {w : Walk M}
include has

/-- Each String of a List goes to [[RemainingKeys]]. -/
theorem remembered {o : Value M} {was : Bool} {visited : List (Value M)} {ahead behind : List (Seen M)} : ∀ (vs done : List (Value M)) {L : Locals M} {σ₁ : M.Store}, (∀ v ∈ vs, isText v = true) → L.size = 9 → local? L 2 = .obj w.it →
    local? L 8 = .rest vs → Touches w.own σ σ₁ → Stands σ₁ w o was visited done ahead behind →
    (∀ L' σ₂, L'.size = 9 → (∀ y, y ≠ 5 → y ≠ 8 → local? L' y = local? L y) → Touches w.own σ σ₂ → Stands σ₂ w o was visited (done ++ vs) ahead behind → Ends P H cx ag K σ₂ n%"%ForInIteratorPrototype.next%" 11 L' Q) →
    Ends P H cx ag K σ₁ n%"%ForInIteratorPrototype.next%" 8 L Q := by
  have at_ := has.fetch (a := n%"%ForInIteratorPrototype.next%") (by decide)
  intro vs
  induction vs with
  | nil =>
    intro done L σ₁ _ hs h2 h8 touches h next
    refine .such (is := isText) (at_ 8) (by decide) 0 (Nat.le_refl _) (by rw [hs]; decide) (by rw [hs]; decide) h8 (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) fun _ L' size same => next L' σ₁ (size.trans hs) same touches ?_
    rw [List.append_nil]; exact h
  | cons v vs ih =>
    intro done L σ₁ text hs h2 h8 touches h next
    have first : suchThat isText (v :: vs) = some (v, vs) := by unfold suchThat; rw [text v (.head _)]
    refine .such (is := isText) (at_ 8) (by decide) (vs.length + 1) (Nat.le_refl _) (by rw [hs]; decide) (by rw [hs]; decide) h8 (fun E _ u hu L' _ h5 _ => ?_) (fun u rest found L' size h5 h8' same => ?_)
      fun none_ => by rw [first] at none_; cases none_
    · have t := text u hu
      cases u <;> first | cases t | skip
      next s => exact test_isA (eval_var h5 nofun) rfl
    · rw [first] at found
      cases found
      have h2' : local? L' 2 = .obj w.it := (same 2 (by decide) (by decide)).trans h2
      have there : M.kind σ₁ w.remainingAt ≠ none := h.kind _ (.tail _ (.tail _ (.head _)))
      refine .act (at_ 9) (vs := [v, .list w.remainingAt]) (fun E _ => args_var h5 (evalArgs_one (eval_slot (eval_var h2' nofun) (h.slot _) nofun) rfl)) (fun E _ => rfl) (.loop (at_ 10)
        (ih (done ++ [v]) (fun u hu => text u (.tail _ hu)) (size.trans hs) h2' h8' (.write touches (.push w.remainingAt v) (.tail _ (.tail _ (.head _))) there) (h.remember v) fun L₂ σ₂ s₂ same₂ touches₂ h₂ =>
          next L₂ σ₂ s₂ (fun y n5 n8 => (same₂ y n5 n8).trans (same y n5 n8)) touches₂ ?_))
      rw [List.append_assoc] at h₂; exact h₂

/-- The iterator comes to an object, and gets its keys. -/
theorem comes {x : Seen M} {visited : List (Value M)} {ahead behind : List (Seen M)} {L : Locals M} (h : Stands σ w (.obj x.object) false visited [] (x :: ahead) behind) (chain : w.chain = behind ++ x :: ahead)
    (hs : L.size = 9) (h2 : local? L 2 = .obj w.it) (h3 : local? L 3 = .obj x.object)
    (next : ∀ L' σ', L'.size = 9 → local? L' 2 = .obj w.it → local? L' 3 = .obj x.object → Touches w.own σ σ' → Stands σ' w (.obj x.object) true visited x.names ahead (behind ++ [x]) →
      Ends P H cx ag K σ' n%"%ForInIteratorPrototype.next%" 12 L' Q) : Ends P H cx ag K σ n%"%ForInIteratorPrototype.next%" 4 L Q := by
  have at_ := has.fetch (a := n%"%ForInIteratorPrototype.next%") (by decide)
  have hx : x ∈ w.chain := by rw [chain]; exact List.mem_append_right _ (.head _)
  refine .yes (at_ 4) (fun E _ => test_is (v := .bool false) (w := .bool false) (eval_slot (eval_var h2 nofun) (h.slot _) nofun) rfl) (.gives (at_ 5) (vs := [.obj x.object, .obj w.it]) (fun E _ => args_var h3 (args_var h2 rfl))
    (keys_asked has h hx fun y hy => by rw [chain]; exact List.mem_append_left _ hy) fun v σ₁ ⟨e, touches, h₁⟩ => ?_)
  subst e
  have entry := h₁.chain.each x hx
  have b2 : local? (setLocal (setLocal L 8 (.normal (.list x.allAt))) 4 (.list x.allAt)) 2 = .obj w.it := by rw [local?_apart _ (by decide), local?_apart _ (by decide)]; exact h2
  have b3 : local? (setLocal (setLocal L 8 (.normal (.list x.allAt))) 4 (.list x.allAt)) 3 = .obj x.object := by rw [local?_apart _ (by decide), local?_apart _ (by decide)]; exact h3
  have b4 : local? (setLocal (setLocal L 8 (.normal (.list x.allAt))) 4 (.list x.allAt)) 4 = .list x.allAt := local?_same _ (by rw [size_setLocal, hs]; decide)
  refine .unwrap (at_ 6) (local?_same _ (by rw [hs]; decide)) (.eval (at_ 7) (v := .rest x.names) (fun E _ => eval_elements_of (eval_var b4 nofun) entry.all_elems) (remembered has x.names [] entry.texts
    (by simp only [size_setLocal]; exact hs) (by rw [local?_apart _ (by decide)]; exact b2) (local?_same _ (by simp only [size_setLocal, hs]; decide)) touches h₁ fun L₂ σ₂ s₂ same₂ touches₂ h₂ => ?_))
  have c2 : local? L₂ 2 = .obj w.it := by rw [same₂ 2 (by decide) (by decide), local?_apart _ (by decide)]; exact b2
  have c3 : local? L₂ 3 = .obj x.object := by rw [same₂ 3 (by decide) (by decide), local?_apart _ (by decide)]; exact b3
  refine .slot (at_ 11) (o := w.it) (v := .bool true) (fun E _ => evalAll_two (eval_var c2 nofun) rfl) (by rw [h₂.slot]; rfl)
    (next L₂ _ s₂ c2 c3 (.write touches₂ (.field w.it n%"ObjectWasVisited" (.bool true)) (.head _) (h₂.kind _ (.head _))) ?_)
  rw [List.nil_append] at h₂; exact h₂.was_visited true

omit has in
/-- Whether there is a key left of this object. -/
theorem is_left {o : Value M} {was : Bool} {visited remaining : List (Value M)} {ahead behind : List (Seen M)} (h : Stands σ w o was visited remaining ahead behind) {L : Locals M} (h2 : local? L 2 = .obj w.it) (E : Env M) :
    test E L (.not (.pred .isEmpty [.field (.var 2) n%"RemainingKeys"])) σ = .ok (!Nat.beq remaining.length 0) σ := by
  refine test_not (test_pred (vs := [.list w.remainingAt]) (evalAll_cons (eval_slot (eval_var h2 nofun) (h.slot _) nofun) rfl) ?_)
  show Except.ok (Nat.beq (M.length σ w.remainingAt) 0) = _
  rw [M.laws.length_eq, show M.elems σ w.remainingAt = remaining from congrArg Contents.elems h.remaining_has]

/-- The iterator is at an object, and has some of its keys: it gives the next one that wasn't there before and is enumerable. What it does when there is none is a hypothesis. -/
theorem goes_through {proto : Value M} {ahead : List (Seen M)} {x : Seen M} {behind : List (Seen M)} (chain : w.chain = behind ++ x :: ahead) {σ₀ : M.Store}
    (past : ∀ {visited : List (Value M)} {L : Locals M} {σ : M.Store}, Touches w.own σ₀ σ → Stands σ w (.obj x.object) true visited [] ahead (behind ++ [x]) → L.size = 9 → local? L 2 = .obj w.it → local? L 3 = .obj x.object →
      Ends P H cx ag anywhere σ n%"%ForInIteratorPrototype.next%" 24 L (Gives σ₀ w proto (coming visited (keysIn ahead)))) : ∀ (rest : List (Value M × Bool)) {visited : List (Value M)} {L : Locals M} {σ : M.Store},
    Touches w.own σ₀ σ → Stands σ w (.obj x.object) true visited (rest.map (·.1)) ahead (behind ++ [x]) → (∃ gone, x.keys = gone ++ rest) → L.size = 9 → local? L 2 = .obj w.it → local? L 3 = .obj x.object →
    Returns σ cx w.own proto → Ends P H cx ag anywhere σ n%"%ForInIteratorPrototype.next%" 12 L (Gives σ₀ w proto (coming visited (rest ++ keysIn ahead))) := by
  have at_ := has.fetch (a := n%"%ForInIteratorPrototype.next%") (by decide)
  have hx : x ∈ w.chain := by rw [chain]; exact List.mem_append_right _ (.head _)
  have m₁ : w.visitedAt ∈ w.own := .tail _ (.head _)
  have m₂ : w.remainingAt ∈ w.own := .tail _ (.tail _ (.head _))
  intro rest
  induction rest with
  | nil => intro _ L σ touches h _ hs h2 h3 _; exact .no (at_ 12) (fun E _ => is_left h h2 E) (past touches h hs h2 h3)
  | cons q rest ih =>
    obtain ⟨k, b⟩ := q
    intro visited L σ touches h ⟨gone, keys⟩ hs h2 h3 returns
    obtain ⟨s, p, rfl, hp, rfl⟩ := (h.chain.each x hx).key (k := k) (b := b) (by rw [keys]; exact List.mem_append_right _ (.head _))
    have elems : M.elems σ w.remainingAt = .str s :: rest.map (·.1) := congrArg Contents.elems h.remaining_has
    have h₁ := h.pass
    have t₁ : Touches w.own σ₀ (M.removeFirst σ w.remainingAt) := .write touches (.shift w.remainingAt) m₂ (h.kind _ m₂)
    have r₁ := returns.since (Since.write (.shift w.remainingAt) m₂ (h.kind _ m₂))
    have b2 : local? (setLocal L 6 (.str s)) 2 = .obj w.it := by rw [local?_apart _ (by decide)]; exact h2
    have b3 : local? (setLocal L 6 (.str s)) 3 = .obj x.object := by rw [local?_apart _ (by decide)]; exact h3
    have b6 : local? (setLocal L 6 (.str s)) 6 = .str s := local?_same _ (by rw [hs]; decide)
    have gone' : ∃ gone, x.keys = gone ++ rest := ⟨gone ++ [(.str s, isEnumerable p)], by rw [List.append_assoc]; exact keys⟩
    have asked (E : Env M) : test E (setLocal L 6 (.str s)) (.not (.contains (.field (.var 2) n%"VisitedKeys") (.var 6))) (M.removeFirst σ w.remainingAt) = .ok (!isAmong (.str s) visited) (M.removeFirst σ w.remainingAt) := by
      refine test_not ?_
      show containsOf (evalAll E _ [.field (.var 2) n%"VisitedKeys", .var 6] _) = _
      rw [evalAll_two (eval_slot (v := .list w.visitedAt) (eval_var b2 nofun) (h₁.slot _) nofun) (eval_var b6 nofun)]
      show Res.ofExcept _ (Except.ok (isAmong _ (M.elems (M.removeFirst σ w.remainingAt) w.visitedAt))) = _
      rw [show M.elems (M.removeFirst σ w.remainingAt) w.visitedAt = visited from congrArg Contents.elems h₁.visited_has]; rfl
    refine .yes (at_ 12) (fun E _ => is_left h h2 E) (.eval (at_ 13) (v := .str s) (σ' := σ) (fun E _ => ?_) (.act (at_ 14) (vs := [.list w.remainingAt]) (σ' := M.removeFirst σ w.remainingAt) (fun E _ => ?_)
      (fun E _ => first_goes E cx elems) (.branch (at_ 15) (b := !isAmong (.str s) visited) (fun E _ => asked E) (fun fresh => ?_) fun old => ?_)))
    · refine (eval_prim (vs := [.list w.remainingAt]) (evalArgs_one (eval_slot (eval_var h2 nofun) (h.slot _) nofun) rfl)).trans ?_
      show (match M.elem σ w.remainingAt 0 with | some v => Prim.pure v σ | none => _) = _
      rw [M.laws.elem_eq, elems]; rfl
    · exact evalArgs_one (eval_slot (eval_var b2 nofun) (h.slot _) nofun) rfl
    · -- it wasn't there yet
      have fresh : isAmong (.str s) visited = false := by cases hv : isAmong (.str s : Value M) visited <;> first | rfl | (rw [hv] at fresh; cases fresh)
      have hp₁ : M.prop (M.removeFirst σ w.remainingAt) x.object (.str s) = some p := by
        have t := (h.chain.each x hx).there x.object (.head _)
        have apart : x.object ∉ w.own := h.others _ (List.mem_flatMap.2 ⟨x, hx, .head _⟩)
        exact (congrFun ((Since.write (.shift w.remainingAt) m₂ (h.kind _ m₂)).prop t apart) _).trans hp
      refine .gives (at_ 16) (vs := [.obj x.object, .str s, .obj w.it]) (fun E _ => args_var b3 (args_var b6 (args_var b2 rfl))) (property_asked has h₁ hx hp₁) fun v σ₂ ⟨adds, d, e, flag⟩ => ?_
      subst e
      have h₂ := h₁.adds adds
      have t₂ := t₁.adds adds
      have r₂ := r₁.since (.of_keeps adds.keeps)
      let L₂ := setLocal (setLocal (setLocal L 6 (.str s)) 8 (.normal (.record d))) 7 (.record d)
      have s₂ : L₂.size = 9 := by show (setLocal (setLocal (setLocal L _ _) _ _) _ _).size = _; simp only [size_setLocal]; exact hs
      have c2 : local? L₂ 2 = .obj w.it := by show local? (setLocal (setLocal _ _ _) _ _) 2 = _; rw [local?_apart _ (by decide), local?_apart _ (by decide)]; exact b2
      have c3 : local? L₂ 3 = .obj x.object := by show local? (setLocal (setLocal _ _ _) _ _) 3 = _; rw [local?_apart _ (by decide), local?_apart _ (by decide)]; exact b3
      have c6 : local? L₂ 6 = .str s := by show local? (setLocal (setLocal _ _ _) _ _) 6 = _; rw [local?_apart _ (by decide), local?_apart _ (by decide)]; exact b6
      have c7 : local? L₂ 7 = .record d := local?_same _ (by simp only [size_setLocal, hs]; decide)
      have h₃ := h₂.visit (.str s)
      have t₃ : Touches w.own σ₀ (M.push σ₂ w.visitedAt (.str s)) := .write t₂ (.push w.visitedAt (.str s)) m₁ (h₂.kind _ m₁)
      have r₃ := r₂.since (Since.write (.push w.visitedAt (.str s)) m₁ (h₂.kind _ m₁))
      have flag₃ : M.field (M.push σ₂ w.visitedAt (.str s)) d n%"Enumerable" = .bool (isEnumerable p) := (field_push (h₂.kind _ m₁) _ _ _).trans flag
      refine .unwrap (at_ 17) (local?_same _ (by rw [size_setLocal, hs]; decide)) (.yes (at_ 18) (fun E _ => test_not (b := false) (test_is (v := .record d) (w := .undefined) (eval_var c7 nofun) rfl))
        (.act (at_ 19) (vs := [.str s, .list w.visitedAt]) (fun E _ => args_var c6 (evalArgs_one (eval_slot (eval_var c2 nofun) (h₂.slot _) nofun) rfl)) (fun E _ => rfl)
          (.branch (at_ 20) (b := isEnumerable p) (fun E _ => ?_) (fun shown => ?_) fun hidden => ?_)))
      · refine (test_is (v := .bool (isEnumerable p)) (w := .bool true) (eval_field (eval_var c7 nofun) flag₃ nofun) rfl).trans ?_
        cases isEnumerable p <;> rfl
      · refine .gives (at_ 21) (vs := [.str s, .bool false]) (fun E _ => args_var c6 rfl) (result_made has.making (v := ⟨.str s, rfl⟩) (d := ⟨.bool false, rfl⟩) r₃.intrinsic) fun v σ₄ ⟨adds₄, o, e, is⟩ => ?_
        subst e
        refine .ret (at_ 22) (v := .normal (.obj o)) (σ' := σ₄) (fun E _ => ?_) ?_
        · show toCompletion (readLocal (local? _ 8) σ₄) = _
          rw [local?_same _ (by show 8 < L₂.size; rw [s₂]; decide)]; rfl
        · rw [List.cons_append, coming_shown fresh shown]
          exact ⟨t₃.adds adds₄, .inr ⟨x, _, ahead, behind, rest, h₃.adds adds₄, chain, gone', rfl⟩, o, s, rfl, rfl, is.before fun _ => t₃.empty⟩
      · rw [List.cons_append, coming_hidden fresh hidden]
        exact .loop (at_ 23) (ih t₃ h₃ gone' s₂ c2 c3 r₃)
    · -- it was there before
      have old : isAmong (.str s) visited = true := by cases hv : isAmong (.str s : Value M) visited <;> first | rfl | (rw [hv] at old; cases old)
      rw [List.cons_append, coming_old old]
      exact .loop (at_ 23) (ih t₁ h₁ gone' (by rw [size_setLocal]; exact hs) b2 b3 r₁)

/-- The iterator has given all keys of an object: it goes on with the prototype, or is at the end. -/
theorem goes_past {proto : Value M} : ∀ (ahead : List (Seen M)) {x : Seen M} {behind : List (Seen M)} {visited : List (Value M)} {L : Locals M} {σ₀ σ : M.Store},
    w.chain = behind ++ x :: ahead → Touches w.own σ₀ σ → Stands σ w (.obj x.object) true visited [] ahead (behind ++ [x]) → L.size = 9 → local? L 2 = .obj w.it → local? L 3 = .obj x.object → Returns σ₀ cx w.own proto →
    Ends P H cx ag anywhere σ n%"%ForInIteratorPrototype.next%" 24 L (Gives σ₀ w proto (coming visited (keysIn ahead))) := by
  have at_ := has.fetch (a := n%"%ForInIteratorPrototype.next%") (by decide)
  have m₀ : w.it ∈ w.own := .head _
  intro ahead
  induction ahead with
  | nil =>
    intro x behind visited L σ₀ σ chain touches h hs h2 h3 returns
    refine .gives (at_ 24) (vs := [.obj x.object, .obj w.it]) (fun E _ => args_var h3 (args_var h2 rfl)) (prototype_asked has h chain) fun v σ₁ ⟨e, s⟩ => ?_
    subst e; replace s := s.symm; subst s
    have b2 : local? (setLocal (setLocal L 8 (.normal .null)) 3 .null) 2 = .obj w.it := by rw [local?_apart _ (by decide), local?_apart _ (by decide)]; exact h2
    have b3 : local? (setLocal (setLocal L 8 (.normal (.null : Value M))) 3 .null) 3 = .null := local?_same _ (by rw [size_setLocal, hs]; decide)
    have h₁ := h.move (o' := .null) rfl
    have t₁ : Touches w.own σ₀ (M.setField σ w.it n%"Object" .null) := .write touches (.field w.it n%"Object" .null) m₀ (h.kind _ m₀)
    have h₂ := h₁.was_visited false
    have t₂ : Touches w.own σ₀ (M.setField (M.setField σ w.it n%"Object" .null) w.it n%"ObjectWasVisited" (.bool false)) := .write t₁ (.field w.it n%"ObjectWasVisited" (.bool false)) m₀ (h₁.kind _ m₀)
    have r₂ := returns.since t₂.since
    refine .unwrap (v := .null) (at_ 25) (local?_same _ (by rw [hs]; decide)) (.slot (at_ 26) (o := w.it) (v := .null) (fun E _ => evalAll_two (eval_var b2 nofun) (eval_var b3 nofun)) (by rw [h.slot]; rfl)
      (.slot (at_ 27) (o := w.it) (v := .bool false) (fun E _ => evalAll_two (eval_var b2 nofun) rfl) (by rw [h₁.slot]; rfl) (.yes (at_ 28) (fun E _ => test_is (v := .null) (w := .null) (eval_var b3 nofun) rfl)
        (.gives (at_ 29) (vs := [.undefined, .bool true]) (fun E _ => rfl) (result_made has.making (v := ⟨.undefined, rfl⟩) (d := ⟨.bool true, rfl⟩) r₂.intrinsic) fun v σ₄ ⟨adds₄, o, e, is⟩ => ?_))))
    subst e
    refine .ret (at_ 30) (v := .normal (.obj o)) (fun E _ => ?_) ⟨t₂.adds adds₄, o, rfl, is.before fun _ => t₂.empty⟩
    show toCompletion (readLocal (local? _ 8) σ₄) = _
    rw [local?_same _ (by simp only [size_setLocal, hs]; decide)]; rfl
  | cons y ahead later =>
    intro x behind visited L σ₀ σ chain touches h hs h2 h3 returns
    refine .gives (at_ 24) (vs := [.obj x.object, .obj w.it]) (fun E _ => args_var h3 (args_var h2 rfl)) (prototype_asked has h chain) fun v σ₁ ⟨e, s⟩ => ?_
    subst e; replace s := s.symm; subst s
    have b2 : local? (setLocal (setLocal L 8 (.normal (.obj y.object))) 3 (.obj y.object)) 2 = .obj w.it := by rw [local?_apart _ (by decide), local?_apart _ (by decide)]; exact h2
    have b3 : local? (setLocal (setLocal L 8 (.normal (.obj y.object))) 3 (.obj y.object)) 3 = .obj y.object := local?_same _ (by rw [size_setLocal, hs]; decide)
    have h₁ := h.move (o' := .obj y.object) rfl
    have t₁ : Touches w.own σ₀ (M.setField σ w.it n%"Object" (.obj y.object)) := .write touches (.field w.it n%"Object" (.obj y.object)) m₀ (h.kind _ m₀)
    have h₂ := h₁.was_visited false
    have t₂ : Touches w.own σ₀ (M.setField (M.setField σ w.it n%"Object" (.obj y.object)) w.it n%"ObjectWasVisited" (.bool false)) := .write t₁ (.field w.it n%"ObjectWasVisited" (.bool false)) m₀ (h₁.kind _ m₀)
    have chain' : w.chain = (behind ++ [x]) ++ y :: ahead := by rw [chain, List.append_assoc]; rfl
    refine .unwrap (v := .obj y.object) (at_ 25) (local?_same _ (by rw [hs]; decide)) (.slot (at_ 26) (o := w.it) (v := .obj y.object) (fun E _ => evalAll_two (eval_var b2 nofun) (eval_var b3 nofun)) (by rw [h.slot]; rfl)
      (.slot (at_ 27) (o := w.it) (v := .bool false) (fun E _ => evalAll_two (eval_var b2 nofun) rfl) (by rw [h₁.slot]; rfl) (.no (at_ 28) (fun E _ => test_is (v := .obj y.object) (w := .null) (eval_var b3 nofun) rfl)
        (.loop (at_ 31) (comes has h₂ chain' (by simp only [size_setLocal]; exact hs) b2 b3 fun L₃ σ₃ s₃ c2 c3 t₃ h₃ => ?_)))))
    rw [keysIn_cons]
    have t₃ := t₂.trans t₃
    exact goes_through has chain' (σ₀ := σ₀) (fun t h s a2 a3 => later chain' t h s a2 a3 returns) y.keys t₃ h₃ ⟨[], rfl⟩ s₃ c2 c3 (returns.since t₃.since)

/-- spec 025 FR5 (§14.7.5.10.2.1): **a call of `next` gives the first of the keys to come, and the others are to come then. When there are none left, it says that it's at the end.** Only the cells of the iterator have
changed, so the objects that it goes through, and everything else, are as they were. -/
theorem next_gives {proto target : Value M} {ks : List (Value M)} (h : ToCome σ w ks) (returns : Returns σ cx w.own proto) :
    EndsIn P H cx ag σ n%"%ForInIteratorPrototype.next%" [.obj w.it, target] (Gives σ w proto ks) := by
  have at_ := has.fetch (a := n%"%ForInIteratorPrototype.next%") (by decide)
  have slots {o : Value M} {was : Bool} {visited remaining : List (Value M)} {ahead behind : List (Seen M)} (h : Stands σ w o was visited remaining ahead behind) (there : isThere o = true) (E : Env M) (hE : E.prog = P)
      (L : Locals M) (h2 : local? L 2 = .obj w.it) : test E L (.pred .hasSlotsOf [.var 2, .lit (.enum n%"For-In Iterator")]) σ = .ok true σ := by
    refine test_pred (vs := [.obj w.it, .enum n%"For-In Iterator"]) (evalAll_two (eval_var h2 nofun) rfl) ?_
    show (match E.prog.slots.find? n%"For-In Iterator" with | some fs => Except.ok (fs.all fun f => isThere (M.field σ w.it f)) | none => _) = _
    rw [hE, has.slots]
    show Except.ok ([n%"Object", n%"ObjectWasVisited", n%"VisitedKeys", n%"RemainingKeys"].all fun f => isThere (M.field σ w.it f)) = _
    simp only [List.all_cons, List.all_nil, h.slot]
    show Except.ok (isThere o && true) = _
    rw [there]; rfl
  refine ⟨_, has.steps n%"%ForInIteratorPrototype.next%" (by decide), rfl, rfl, .eval (at_ 0) (v := .obj w.it) (fun E _ => rfl) (.assert (at_ 1) (fun E _ => test_isA (v := .obj w.it) rfl rfl) ?_)⟩
  rcases h with ⟨x, visited, ahead, behind, h, chain, rfl⟩ | ⟨x, visited, ahead, behind, rest, h, chain, gone, rfl⟩
  · refine .assert (at_ 2) (fun E hE => slots h rfl E hE.prog _ rfl) (.eval (at_ 3) (v := .obj x.object) (fun E _ => eval_slot rfl (h.slot _) nofun) (comes has h chain rfl rfl rfl fun L₁ σ₁ s₁ c2 c3 t₁ h₁ => ?_))
    rw [keysIn_cons]
    exact goes_through has chain (σ₀ := σ) (fun t h s a2 a3 => goes_past has ahead chain t h s a2 a3 returns) x.keys t₁ h₁ ⟨[], rfl⟩ s₁ c2 c3 (returns.since t₁.since)
  · exact .assert (at_ 2) (fun E hE => slots h rfl E hE.prog _ rfl) (.eval (at_ 3) (v := .obj x.object) (fun E _ => eval_slot rfl (h.slot _) nofun) (.no (at_ 4) (fun E _ =>
      test_is (v := .bool true) (w := .bool false) (eval_slot rfl (h.slot _) nofun) rfl) (goes_through has chain (σ₀ := σ) (fun t h s a2 a3 => goes_past has ahead chain t h s a2 a3 returns) rest .none h gone rfl rfl rfl returns)))

end

end Facts.Walking
