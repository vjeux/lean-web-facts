import Facts.Pages.ForInKeys
import Facts.Touches

/-!
# An object as a loop finds it

`BuiltIns.EntryForIn` notes of an object its String keys, and which of them are enumerable. `Entered` is the Record that it makes, for an object with any properties (spec 025 FR5).
-/

namespace Facts.Walking

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties Facts.Own Facts.Setting Facts.Making
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_record evalAll_two evalAll_cons eval_var test_is test_not evalArgs_one test_and)

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ₂ σ' τ : M.Store} {K : List (Frame M.toSorts) → Prop} {Q : Value M → M.Store → Prop}

/-- Whether a value is a String. -/
def isText : Value M → Bool
  | .str _ => true
  | _ => false

/-- The String keys of an object, as a loop goes through them: array indices by size, then the others in the order in which they were made. -/
def names (ks : List (Key M.toSorts)) : List (Value M) := (ownKeys ks).filter isText

/-- Whether an object has an enumerable property with this key. -/
def isShown (σ : M.Store) (o : Ref) (k : Value M) : Bool := match k.key? with
  | some k => match M.prop σ o k with
    | some p => isEnumerable p
    | none => false
  | none => false

/-- An object that a loop can go through and of which no engine has more than the standard says: it has the ordinary internal methods, is no error and no TypedArray, and has no mark of a page. -/
structure IsLoopable (σ : M.Store) (o : Ref) : Prop where
  there : M.kind σ o ≠ none
  mark : M.field σ o n%"ShowsMore" = .absent
  error : M.field σ o n%"ErrorData" = .absent
  typed : M.field σ o n%"TypedArrayName" = .absent
  keys : hasOrdinary σ o n%"OwnPropertyKeys" = true
  get : hasOrdinary σ o n%"GetOwnProperty" = true
  proto : hasOrdinary σ o n%"GetPrototypeOf" = true

/-- It's no Proxy, for a Proxy has an internal method of its own that returns the prototype. -/
theorem HasWalking.no_proxy (has : HasWalking P) {o : Ref} (is : IsLoopable σ o) {E : Env M} (hE : E.prog = P) : Ecma.Machine.isA E σ (.kind .proxy) (.obj o) = false := by
  have own := ordinary_is has.making.writing.objects is.proto rfl E hE
  have ordinary := has.making.writing.objects
  have proxy := has.proxy
  show isExotic E σ n%"Proxy exotic object" (.obj o) = false
  have differs : hasMethodOf E σ n%"Proxy exotic object" n%"GetPrototypeOf" o = false := by
    have : Prim.methodOf E n%"Proxy exotic object" n%"GetPrototypeOf" = .alg n%"Proxy exotic object.[[GetPrototypeOf]]" := by
      unfold Prim.methodOf
      rw [hE]
      cases hk : P.objects.find? n%"Proxy exotic object" with
      | none => rw [hk] at proxy; cases proxy
      | some ms => rw [hk] at proxy; simp only; rw [show find? n%"GetPrototypeOf" ms = _ from proxy]
    unfold hasMethodOf
    rw [own, this]; rfl
  unfold isExotic
  rw [hE, ordinary]
  cases hk : P.objects.find? n%"Proxy exotic object" with
  | none => rfl
  | some ms =>
    rw [hk] at proxy
    have found : find? n%"GetPrototypeOf" ms = _ := proxy
    have all : ∀ (rs : List (Name × AlgId)), rs.any (fun r => Nat.beq r.1 n%"GetPrototypeOf") = true → (rs.all fun r => match find? r.1 ms with
        | some _ => hasMethodOf E σ n%"Proxy exotic object" r.1 o
        | none => hasMethodOf E σ n%"ordinary object" r.1 o) = false := by
      intro rs h
      obtain ⟨r, hr, e⟩ := List.any_eq_true.1 h
      refine List.all_eq_false.2 ⟨r, hr, ?_⟩
      rw [Nat.eq_of_beq_eq_true e, found, differs]; exact Bool.false_ne_true
    cases ho : Es2026.objects.find? n%"ordinary object" with
    | none => rfl
    | some rs =>
      have some_ : rs.any (fun r => Nat.beq r.1 n%"GetPrototypeOf") = true := by
        have : ((Es2026.objects.find? n%"ordinary object").map fun rs => rs.any fun r => Nat.beq r.1 n%"GetPrototypeOf") = some true := by decide +kernel
        rw [ho] at this; exact Option.some.inj this
      exact (congrArg (· && _) (all rs some_)).trans (Bool.false_and _)

/-- And a page knows no more enumerable properties of it than it has. -/
theorem HasWalking.shows (has : HasWalking P) {o : Ref} (is : IsLoopable σ o) {E : Env M} (hE : E.prog = P) : Ecma.Machine.hasInternalMethod E σ n%"ShowsMore" (.obj o) = false := by
  show isThere (internalMethodOf E σ o n%"ShowsMore") = false
  unfold internalMethodOf Prim.methodOf
  rw [is.mark, hE, has.making.writing.objects]
  have : (Es2026.objects.find? n%"ordinary object").bind (find? n%"ShowsMore") = none := by decide +kernel
  cases ho : Es2026.objects.find? n%"ordinary object" with
  | none => rfl
  | some ms => rw [ho] at this; simp only; rw [show find? n%"ShowsMore" ms = none from this]; rfl

/-- An object stays one when its fields do: its properties may change. -/
theorem IsLoopable.same {o : Ref} (h : IsLoopable σ o) (hk : M.kind σ' o = M.kind σ o) (hf : ∀ f, M.field σ' o f = M.field σ o f) : IsLoopable σ' o where
  there := by rw [hk]; exact h.there
  mark := (hf _).trans h.mark
  error := (hf _).trans h.error
  typed := (hf _).trans h.typed
  keys := (hasOrdinary_same (hf _)).trans h.keys
  get := (hasOrdinary_same (hf _)).trans h.get
  proto := (hasOrdinary_same (hf _)).trans h.proto

theorem IsLoopable.keeps {o : Ref} (h : IsLoopable σ o) (hk : Keeps σ σ') : IsLoopable σ' o := h.same (kept_kind hk (there_of_kind h.there)) (kept_field hk (there_of_kind h.there))

/-- The Record of an object: itself, its String keys and the enumerable ones of these, each List with elements of its own. -/
structure Entered (σ : M.Store) (e : Ref) (o : Ref) (all shown : List (Value M)) : Prop where
  object : M.field σ e n%"Object" = .obj o
  all : ∃ r, M.field σ e n%"All" = .list r ∧ M.kind σ r = some n%"List" ∧ M.elems σ r = all
  shown : ∃ r, M.field σ e n%"Enumerable" = .list r ∧ M.kind σ r = some n%"List" ∧ M.elems σ r = shown

theorem Entered.keeps {e o : Ref} {all shown : List (Value M)} (h : Entered σ e o all shown) (hk : Keeps σ σ') : Entered σ' e o all shown := by
  have there : There σ e := there_of_field (f := n%"Object") (by rw [h.object]; exact nofun)
  obtain ⟨r, f, kind, elems⟩ := h.all
  obtain ⟨r', f', kind', elems'⟩ := h.shown
  have t : There σ r := there_of_kind (by rw [kind]; exact nofun)
  have t' : There σ r' := there_of_kind (by rw [kind']; exact nofun)
  exact ⟨(kept_field hk there _).trans h.object, ⟨r, (kept_field hk there _).trans f, (kept_kind hk t).trans kind, (congrArg Contents.elems (hk r t)).trans elems⟩,
    ⟨r', (kept_field hk there _).trans f', (kept_kind hk t').trans kind', (congrArg Contents.elems (hk r' t')).trans elems'⟩⟩

section
variable (has : HasWalking P)
include has

/-- The keys of an object for somebody who asks for the enumerable ones: all of them, for an object of which engines have no more. -/
theorem enumerable_keys {o : Ref} (is : IsLoopable σ o) :
    EndsIn P H cx ag σ n%"BuiltIns.EnumerableKeys" [.obj o] fun v σ' => Adds σ σ' ∧ ∃ r, v = .normal (.list r) ∧ Mine σ σ' r (ownKeys (M.propKeys σ o)) := by
  have at_ := has.fetch (a := n%"BuiltIns.EnumerableKeys") (by decide)
  refine ⟨_, has.steps n%"BuiltIns.EnumerableKeys" (by decide), rfl, rfl, .no (at_ 0) (fun E hE => ?_) (.no (at_ 2) (fun E _ => ?_) (.internal (at_ 8) (vs := []) (fun E _ => rfl) rfl
    (ordinary_is has.making.writing.objects is.keys rfl) (keys_of has o (there_of_kind is.there)) fun v σ₁ ⟨adds, r, e, mine⟩ => ?_))⟩
  · show Res.ofExcept σ (Except.ok (Ecma.Machine.hasInternalMethod E σ n%"ShowsMore" (.obj o))) = _
    rw [has.shows is hE.prog]; rfl
  · show Res.ofExcept σ (Except.ok (isThere (M.field σ o n%"ErrorData"))) = _
    rw [is.error]; rfl
  subst e
  exact .unwrap (at_ 9) rfl (.ret (at_ 10) (fun E _ => rfl) ⟨adds, r, rfl, mine⟩)

omit has in
/-- A loop over the Strings of some values goes over these alone. -/
theorem such_text : ∀ vs : List (Value M), suchThat isText vs = match vs.filter isText with
    | [] => none
    | v :: _ => (suchThat isText vs).map fun p => (v, p.2)
  | [] => rfl
  | v :: vs => by
    unfold suchThat
    cases h : isText v with
    | true => rw [List.filter_cons_of_pos h]; rfl
    | false => rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true)]; exact such_text vs

omit has in
theorem such_filter {vs rest : List (Value M)} {v : Value M} (h : suchThat isText vs = some (v, rest)) : isText v = true ∧ vs.filter isText = v :: rest.filter isText ∧ ∀ w ∈ rest, w ∈ vs := by
  induction vs with
  | nil => cases h
  | cons w vs ih =>
    unfold suchThat at h
    cases hw : isText w with
    | true =>
      rw [hw] at h
      cases h
      exact ⟨hw, List.filter_cons_of_pos hw, fun _ h => .tail _ h⟩
    | false =>
      rw [hw] at h
      obtain ⟨h₁, h₂, h₃⟩ := ih h
      exact ⟨h₁, (List.filter_cons_of_neg (by rw [hw]; exact Bool.false_ne_true)).trans h₂, fun _ h => .tail _ (h₃ _ h)⟩

omit has in
theorem such_none {vs : List (Value M)} (h : suchThat isText vs = none) : vs.filter isText = [] := by
  induction vs with
  | nil => rfl
  | cons w vs ih =>
    unfold suchThat at h
    cases hw : isText w with
    | true => rw [hw] at h; cases h
    | false => rw [hw] at h; exact (List.filter_cons_of_neg (by rw [hw]; exact Bool.false_ne_true)).trans (ih h)

/-- The loop of EntryForIn: each String goes into the first List, and into the second one if it's the key of an enumerable property. -/
theorem entry_loop {o l s : Ref} (is : IsLoopable σ o) (ls : l ≠ s) : ∀ (n : Nat) {vs : List (Value M)} {L : Locals M} {σ₁ : M.Store} {all shown : List (Value M)}, (vs.filter isText).length ≤ n →
    (∀ v ∈ vs, ∃ k : Key M.toSorts, v = k.val ∧ (M.prop σ o k).isSome = true) → Adds σ σ₁ → Mine σ σ₁ l all → Mine σ σ₁ s shown → L.size = 8 → local? L 0 = .obj o → local? L 1 = .list l → local? L 2 = .list s →
    local? L 6 = .rest vs → (∀ L' σ₂, L'.size = 8 → local? L' 0 = .obj o → local? L' 1 = .list l → local? L' 2 = .list s → Adds σ σ₂ → Mine σ σ₂ l (all ++ vs.filter isText) →
      Mine σ σ₂ s (shown ++ (vs.filter isText).filter (isShown σ o)) → Ends P H cx ag K σ₂ n%"BuiltIns.EntryForIn" 14 L' Q) → Ends P H cx ag K σ₁ n%"BuiltIns.EntryForIn" 7 L Q := by
  have at_ := has.fetch (a := n%"BuiltIns.EntryForIn") (by decide)
  have there := there_of_kind is.there
  intro n
  induction n with
  | zero =>
    intro vs L σ₁ all shown hn keys adds mine mine' hs h0 h1 h2 h6 next
    have empty : vs.filter isText = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    refine .such (is := isText) (at_ 7) (by decide) vs.length (Nat.le_refl _) (by rw [hs]; decide) (by rw [hs]; decide) h6 (fun E _ v hv L' _ e _ => ?_) (fun v rest h => ?_) fun _ L' size same => ?_
    · obtain ⟨k, rfl, _⟩ := keys v hv
      exact test_isA (eval_var e (key_there k)) (by cases k <;> rfl)
    · rw [(such_filter h).2.1] at empty; cases empty
    · rw [empty, List.append_nil, List.filter_nil, List.append_nil] at next
      exact next L' σ₁ (size.trans hs) ((same 0 (by decide) (by decide)).trans h0) ((same 1 (by decide) (by decide)).trans h1) ((same 2 (by decide) (by decide)).trans h2) adds mine mine'
  | succ n ih =>
    intro vs L σ₁ all shown hn keys adds mine mine' hs h0 h1 h2 h6 next
    refine .such (is := isText) (at_ 7) (by decide) vs.length (Nat.le_refl _) (by rw [hs]; decide) (by rw [hs]; decide) h6 (fun E _ v hv L' _ e _ => ?_) (fun v rest h L' hs' h3 h6' same => ?_) fun h L' size same => ?_
    · obtain ⟨k, rfl, _⟩ := keys v hv
      exact test_isA (eval_var e (key_there k)) (by cases k <;> rfl)
    · obtain ⟨text, filtered, sub⟩ := such_filter h
      have mem : v ∈ vs := (List.mem_filter.1 (by rw [filtered]; exact .head _)).1
      obtain ⟨k, rfl, has_⟩ := keys v mem
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 has_
      have hs' : L'.size = 8 := hs'.trans hs
      have h0' : local? L' 0 = .obj o := (same 0 (by decide) (by decide)).trans h0
      have h1' : local? L' 1 = .list l := (same 1 (by decide) (by decide)).trans h1
      have h2' : local? L' 2 = .list s := (same 2 (by decide) (by decide)).trans h2
      have shown_ : isShown σ o k.val = isEnumerable p := by unfold isShown; rw [key_key]; simp only [hp]
      have adds₂ : Adds σ (M.push σ₁ l k.val) := .element adds mine.new mine.there _
      have is₂ := is.keeps adds₂.keeps
      have prop₂ : M.prop (M.push σ₁ l k.val) o k = some p := (kept_prop adds₂.keeps there k).trans hp
      have mine₂ := mine.push k.val
      have kept₂ : Mine σ (M.push σ₁ l k.val) s shown := by
        have at_ (r : Ref) : M.contents (M.push σ₁ l k.val) r = _ := (Write.push l k.val).contents mine.there r
        have ne : s ≠ l := ls.symm
        exact ⟨mine'.new, ((at_ s).trans (ite_eq_right ne)).trans mine'.has⟩
      refine .act (at_ 8) (vs := [k.val, .list l]) (fun E _ => args_var h3 (args_var h1' rfl)) (fun E _ => rfl) (.internal (at_ 9) (vs := [k.val]) (fun E _ => args_var h0' (args_var h3 rfl)) rfl
        (ordinary_is has.making.writing.objects is₂.get rfl) (own has.making.writing.owning (there_of_kind is₂.there)) fun x σ₃ hx => ?_)
      rw [prop₂] at hx
      obtain ⟨adds₃, d, rfl, hd⟩ := hx
      have all₃ := adds₂.trans adds₃
      have flag : M.field σ₃ d n%"Enumerable" = .bool (isEnumerable p) := by
        rw [M.laws.fields_eq, hd.fields]; cases p <;> rfl
      have at4 : local? (setLocal (setLocal L' 7 (.normal (.record d))) 4 (.record d)) 4 = .record d := local?_same _ (by rw [size_setLocal, hs']; decide)
      have keep (y : Nat) (h7 : (7 : Nat) ≠ y) (h4 : (4 : Nat) ≠ y) : local? (setLocal (setLocal L' 7 (.normal (.record d))) 4 (.record d)) y = local? L' y := by rw [local?_apart _ h4, local?_apart _ h7]
      have back (σ₄ : M.Store) (shown' : List (Value M)) (adds₄ : Adds σ σ₄) (m : Mine σ σ₄ l (all ++ [k.val])) (m' : Mine σ σ₄ s shown') (he : shown' = shown ++ [k.val].filter (isShown σ o)) :
          Ends P H cx ag K σ₄ n%"BuiltIns.EntryForIn" 7 (setLocal (setLocal L' 7 (.normal (.record d))) 4 (.record d)) Q := by
        refine ih (vs := rest) (by rw [filtered] at hn; exact Nat.le_of_succ_le_succ hn) (fun w hw => keys w (sub w hw)) adds₄ m m' (by rw [size_setLocal, size_setLocal]; exact hs') ((keep 0 (by decide) (by decide)).trans h0')
          ((keep 1 (by decide) (by decide)).trans h1') ((keep 2 (by decide) (by decide)).trans h2') ((keep 6 (by decide) (by decide)).trans h6') fun L₂ σ₅ s₂ a₀ a₁ a₂ adds₅ m₅ m₅' => next L₂ σ₅ s₂ a₀ a₁ a₂ adds₅ ?_ ?_
        · rw [filtered]; rw [List.append_assoc] at m₅; exact m₅
        · rw [filtered, show (k.val :: rest.filter isText) = [k.val] ++ rest.filter isText from rfl, List.filter_append, ← List.append_assoc, ← he]; exact m₅'
      refine .must (at_ 10) (local?_same _ (by rw [hs']; decide)) (.branch (at_ 11) (b := isEnumerable p) (fun E _ => ?_) (fun h => ?_) fun h => ?_)
      · refine (test_is (v := .bool (isEnumerable p)) (w := .bool true) (eval_field (eval_var at4 nofun) flag nofun) rfl).trans ?_
        cases isEnumerable p <;> rfl
      · have m₃ := kept₂.keeps adds₃.keeps
        refine .act (at_ 12) (vs := [k.val, .list s]) (fun E _ => args_var ((keep 3 (by decide) (by decide)).trans h3) (args_var ((keep 2 (by decide) (by decide)).trans h2') rfl)) (fun E _ => rfl) (.loop (at_ 13) ?_)
        refine back _ (shown ++ [k.val]) (.element all₃ m₃.new m₃.there _) ?_ (m₃.push _) (by rw [List.filter_cons_of_pos (by rw [shown_, h])]; rfl)
        have m₄ := mine₂.keeps adds₃.keeps
        have at_ (r : Ref) : M.contents (M.push σ₃ s k.val) r = _ := (Write.push s k.val).contents m₃.there r
        exact ⟨m₄.new, ((at_ l).trans (ite_eq_right ls)).trans m₄.has⟩
      · refine .loop (at_ 13) (back _ shown all₃ (mine₂.keeps adds₃.keeps) (kept₂.keeps adds₃.keeps) ?_)
        rw [List.filter_cons_of_neg (by rw [shown_, h]; exact Bool.false_ne_true)]; exact (List.append_nil _).symm
    · have empty := such_none h
      rw [empty, List.append_nil, List.filter_nil, List.append_nil] at next
      exact next L' σ₁ (size.trans hs) ((same 0 (by decide) (by decide)).trans h0) ((same 1 (by decide) (by decide)).trans h1) ((same 2 (by decide) (by decide)).trans h2) adds mine mine'

omit has in
/-- Every own key is the key of a property. -/
theorem ownKeys_keys {o : Ref} : ∀ v ∈ ownKeys (M.propKeys σ o), ∃ k : Key M.toSorts, v = k.val ∧ (M.prop σ o k).isSome = true := by
  have prop {k : Key M.toSorts} (h : k ∈ M.propKeys σ o) : (M.prop σ o k).isSome = true := by
    rw [M.laws.prop_isSome]; exact List.any_eq_true.2 ⟨k, h, keyIs_self k⟩
  have strings : ∀ (ks : List (Key M.toSorts)) (v : Value M), v ∈ Prim.stringKeys ks → ∃ k ∈ ks, v = k.val := by
    intro ks
    induction ks with
    | nil => intro v h; cases h
    | cons k ks ih =>
      intro v h
      cases k with
      | sym r => obtain ⟨k, hk, e⟩ := ih v h; exact ⟨k, .tail _ hk, e⟩
      | str s =>
        unfold Prim.stringKeys at h
        split at h
        · obtain ⟨k, hk, e⟩ := ih v h; exact ⟨k, .tail _ hk, e⟩
        · rcases List.mem_cons.1 h with rfl | h
          · exact ⟨.str s, .head _, rfl⟩
          · obtain ⟨k, hk, e⟩ := ih v h; exact ⟨k, .tail _ hk, e⟩
  have symbols : ∀ (ks : List (Key M.toSorts)) (v : Value M), v ∈ Prim.symbolKeys ks → ∃ k ∈ ks, v = k.val := by
    intro ks
    induction ks with
    | nil => intro v h; cases h
    | cons k ks ih =>
      intro v h
      cases k with
      | str s => obtain ⟨k, hk, e⟩ := ih v h; exact ⟨k, .tail _ hk, e⟩
      | sym r =>
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨.sym r, .head _, rfl⟩
        · obtain ⟨k, hk, e⟩ := ih v h; exact ⟨k, .tail _ hk, e⟩
  have inserted : ∀ (n : Nat) (k : Value M) (ks : List (Nat × Value M)) (p : Nat × Value M), p ∈ Prim.insertIndex n k ks → p = (n, k) ∨ p ∈ ks := by
    intro n k ks
    induction ks with
    | nil => intro p h; exact .inl (List.mem_singleton.1 h)
    | cons q ks ih =>
      obtain ⟨m, j⟩ := q
      intro p h
      unfold Prim.insertIndex at h
      split at h
      · rcases List.mem_cons.1 h with h | h
        · exact .inl h
        · exact .inr h
      · rcases List.mem_cons.1 h with h | h
        · exact .inr (h ▸ .head _)
        · exact (ih p h).imp_right (.tail _)
  have indices : ∀ (ks : List (Key M.toSorts)) (acc : List (Nat × Value M)) (p : Nat × Value M), p ∈ Prim.indexKeys ks acc → p ∈ acc ∨ ∃ k ∈ ks, p.2 = k.val := by
    intro ks
    induction ks with
    | nil => intro acc p h; exact .inl h
    | cons k ks ih =>
      intro acc p h
      cases k with
      | sym r => exact (ih acc p h).imp_right fun ⟨k, hk, e⟩ => ⟨k, .tail _ hk, e⟩
      | str s =>
        unfold Prim.indexKeys at h
        split at h
        · rcases ih _ p h with h | ⟨k, hk, e⟩
          · rcases inserted _ _ _ p h with rfl | h
            · exact .inr ⟨.str s, .head _, rfl⟩
            · exact .inl h
          · exact .inr ⟨k, .tail _ hk, e⟩
        · exact (ih acc p h).imp_right fun ⟨k, hk, e⟩ => ⟨k, .tail _ hk, e⟩
  have reversed : ∀ (ks : List (Nat × Value M)) (acc : List (Value M)) (v : Value M), v ∈ Prim.reverseKeys ks acc → v ∈ acc ∨ ∃ p ∈ ks, v = p.2 := by
    intro ks
    induction ks with
    | nil => intro acc v h; exact .inl h
    | cons p ks ih =>
      intro acc v h
      rcases ih _ v h with h | ⟨q, hq, e⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr ⟨p, .head _, rfl⟩
        · exact .inl h
      · exact .inr ⟨q, .tail _ hq, e⟩
  intro v hv
  have : ∃ k ∈ M.propKeys σ o, v = k.val := by
    rcases List.mem_append.1 hv with hv | hv
    · rcases List.mem_append.1 hv with hv | hv
      · rcases reversed _ _ v hv with h | ⟨p, hp, rfl⟩
        · cases h
        · rcases indices _ _ p hp with h | h
          · cases h
          · exact h
      · exact strings _ v hv
    · exact symbols _ v hv
  obtain ⟨k, hk, e⟩ := this
  exact ⟨k, e, prop hk⟩

/-- spec 025 FR5: **the entry of an object has its String keys, and those that are enumerable**, for any properties. -/
theorem entry_of {o : Ref} (is : IsLoopable σ o) :
    EndsIn P H cx ag σ n%"BuiltIns.EntryForIn" [.obj o] fun v σ' => Adds σ σ' ∧ ∃ e, v = .record e ∧ M.contents σ e = .none M.toSorts ∧
      (∀ l, M.field σ' e n%"All" = .list l ∨ M.field σ' e n%"Enumerable" = .list l → M.contents σ l = .none M.toSorts) ∧ M.kind σ' e ≠ none ∧ Entered σ' e o (names (M.propKeys σ o)) ((names (M.propKeys σ o)).filter (isShown σ o)) := by
  have at_ := has.fetch (a := n%"BuiltIns.EntryForIn") (by decide)
  have there := there_of_kind is.there
  obtain ⟨l, σ₁, made₁, adds₁, mine₁⟩ := newList_mine σ ([] : List (Value M))
  obtain ⟨s, σ₂, made₂, adds₂, mine₂⟩ := newList_mine σ₁ ([] : List (Value M))
  have all₂ := adds₁.trans adds₂
  have ne : l ≠ s := fun e => by have := mine₂.new; rw [← e] at this; exact mine₁.there (congrArg Contents.kind this)
  refine ⟨_, has.steps n%"BuiltIns.EntryForIn" (by decide), rfl, rfl, .no (at_ 0) (fun E hE => ?_) (.eval (at_ 2) (v := .list l) (σ' := σ₁) (fun E _ => made₁) (.eval (at_ 3) (v := .list s) (σ' := σ₂) (fun E _ => made₂)
    (.gives (at_ 4) (vs := [.obj o]) (fun E _ => rfl) (enumerable_keys has (is.keeps all₂.keeps)) fun x σ₃ ⟨adds₃, r, e, mine₃⟩ => ?_)))⟩
  · show isAOf E (.kind .proxy) (.ok (.obj o) σ) = _
    show Res.ok (Ecma.Machine.isA E σ (.kind .proxy) (.obj o)) σ = _
    rw [has.no_proxy is hE.prog]
  subst e
  have all₃ := all₂.trans adds₃
  have keys : M.propKeys σ₂ o = M.propKeys σ o := congrArg Contents.propKeys (all₂.keeps o there)
  refine .must (at_ 5) rfl (.eval (at_ 6) (v := .rest (ownKeys (M.propKeys σ o))) (fun E _ => by show Res.ok (Val.rest (M.elems σ₃ r)) σ₃ = _; rw [mine₃.elems, keys]) ?_)
  refine entry_loop has is ne _ (Nat.le_refl _) ownKeys_keys all₃ ((mine₁.keeps adds₂.keeps).keeps adds₃.keeps) ((mine₂.before adds₁).keeps adds₃.keeps) rfl rfl rfl rfl rfl
    fun L₄ σ₄ hs h0 h1 h2 all₄ mine₄ mine₅ => ?_
  rw [List.nil_append] at mine₄ mine₅
  have adds₅ : Adds σ (M.alloc σ₄ n%"Record" [(n%"Object", .obj o), (n%"All", .list l), (n%"Enumerable", .list s)]).2 := .record all₄ _ _
  have made := (M.laws.alloc_contents σ₄ n%"Record" [(n%"Object", .obj o), (n%"All", .list l), (n%"Enumerable", .list s)] _).trans (ite_eq_left rfl)
  have field (f : Name) : M.field (M.alloc σ₄ n%"Record" [(n%"Object", .obj o), (n%"All", .list l), (n%"Enumerable", .list s)]).2
      (M.alloc σ₄ n%"Record" [(n%"Object", .obj o), (n%"All", .list l), (n%"Enumerable", .list s)]).1 f = (find? f [(n%"Object", .obj o), (n%"All", .list l), (n%"Enumerable", .list s)]).getD .absent := by
    rw [M.laws.fields_eq]; exact congrArg (fun fs => (find? f fs).getD .absent) (congrArg Contents.fields made)
  have alloc : Keeps σ₄ _ := Keeps.alloc σ₄ n%"Record" [(n%"Object", (.obj o : Value M)), (n%"All", .list l), (n%"Enumerable", .list s)]
  have m₄ := mine₄.keeps alloc
  have m₅ := mine₅.keeps alloc
  exact .ret (at_ 14) (fun E _ => eval_record (vs := [.obj o, .list l, .list s]) rfl (evalAll_cons (eval_var h0 nofun) (evalAll_two (eval_var h1 nofun) (eval_var h2 nofun))))
    ⟨adds₅, _, rfl, all₄.empty (M.laws.alloc_new ..), (fun r h => h.elim (fun h => by cases (field n%"All").symm.trans h; exact m₄.new) fun h => by cases (field n%"Enumerable").symm.trans h; exact m₅.new),
      (fun e => by cases (congrArg Contents.kind made).symm.trans e), ⟨field _, ⟨l, field _, m₄.kind, m₄.elems⟩, ⟨s, field _, m₅.kind, m₅.elems⟩⟩⟩

end

end Facts.Walking
