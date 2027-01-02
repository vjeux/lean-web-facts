import Facts.Digits
import ReactDom.Children

/-!
# Two halves of a key

`Children.map` puts a key together from the name of a child, which begins with a point, and from what the page's function says, with a slash between the two. Here is which texts can be read back into
their halves, and which can't. All of this is about texts alone, and `ChildrenRight.lean` uses it.
-/

namespace ReactDom.Children

open Ecma Ecma.Machine EcmaEngine Facts.Pieces Elements

/-! ## `escape` -/

/-- What one code unit of a key becomes. -/
def escaped (u : Nat) : Units := if u = 0x3D then ("=0" : Units) else if u = 0x3A then ("=2" : Units) else [u]

theorem escape_eq (key : Units) : escape key = 0x24 :: key.flatMap escaped := rfl

theorem escaped_cases (u : Nat) : u = 0x3D ∧ escaped u = [0x3D, 0x30] ∨ u = 0x3A ∧ escaped u = [0x3D, 0x32] ∨ u ≠ 0x3D ∧ u ≠ 0x3A ∧ escaped u = [u] := by
  unfold escaped
  split
  · next e => exact .inl ⟨e, rfl⟩
  · next ne =>
    split
    · next e => exact .inr (.inl ⟨e, rfl⟩)
    · next ne' => exact .inr (.inr ⟨ne, ne', rfl⟩)

theorem flatMap_escaped_injective : ∀ {a b : Units}, a.flatMap escaped = b.flatMap escaped → a = b
  | [], [], _ => rfl
  | [], v :: b, h => by rcases escaped_cases v with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> rw [List.flatMap_cons, e] at h <;> cases h
  | u :: a, [], h => by rcases escaped_cases u with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> rw [List.flatMap_cons, e] at h <;> cases h
  | u :: a, v :: b, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    rcases escaped_cases u with ⟨hu, eu⟩ | ⟨hu, eu⟩ | ⟨hu, _, eu⟩ <;> rcases escaped_cases v with ⟨hv, ev⟩ | ⟨hv, ev⟩ | ⟨hv, _, ev⟩ <;>
      rw [eu, ev] at h <;> simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    · rw [hu, hv, flatMap_escaped_injective h.2.2]
    · exact absurd h.2.1 (by decide)
    · exact absurd h.1.symm hv
    · exact absurd h.2.1 (by decide)
    · rw [hu, hv, flatMap_escaped_injective h.2.2]
    · exact absurd h.1.symm hv
    · exact absurd h.1 hu
    · exact absurd h.1 hu
    · rw [h.1, flatMap_escaped_injective h.2]

theorem escape_injective {a b : Units} (h : escape a = escape b) : a = b := by
  rw [escape_eq, escape_eq] at h
  exact flatMap_escaped_injective (List.cons.inj h).2

/-! ## The text of an index -/

/-- The digit that a code unit is. -/
def digitOf (u : Nat) : Nat := if u < 0x57 then u - 0x30 else u - 0x57

theorem digitOf_digitUnit (d : Nat) : digitOf (Prim.digitUnit d) = d := by
  unfold Prim.digitUnit
  cases h : Nat.blt d 10 with
  | true =>
    have : d < 10 := by rwa [Nat.blt_eq] at h
    show digitOf (0x30 + d) = d
    unfold digitOf; rw [ite_eq_left (by omega)]; omega
  | false =>
    show digitOf (0x57 + d) = d
    unfold digitOf; rw [ite_eq_right (by omega)]; omega

theorem digitsOf_fold : ∀ (fuel n : Nat) (acc : List Nat), n < 2 ^ fuel → (Prim.digitsOf 36 fuel n acc).foldl (fun m d => 36 * m + d) 0 = acc.foldl (fun m d => 36 * m + d) n
  | 0, n, acc, h => by obtain rfl : n = 0 := by rw [Nat.pow_zero] at h; omega
                       rfl
  | _ + 1, 0, _, _ => rfl
  | fuel + 1, n + 1, acc, h => by
    show (Prim.digitsOf 36 fuel ((n + 1) / 36) ((n + 1) % 36 :: acc)).foldl _ 0 = _
    rw [digitsOf_fold fuel _ _ (by rw [Nat.pow_succ] at h; omega), List.foldl_cons, Nat.div_add_mod]

/-- The text of a number in radix 36 says which number it is. -/
theorem digitUnits_fold (n : Nat) : (Prim.digitUnits 36 n).foldl (fun m u => 36 * m + digitOf u) 0 = n := by
  cases n with
  | zero => rfl
  | succ n =>
    show ((Prim.digitsOf 36 (log2 (n + 1) + 1) (n + 1) []).map Prim.digitUnit).foldl _ 0 = _
    rw [List.foldl_map]
    simp only [digitOf_digitUnit]
    rw [digitsOf_fold _ _ _ (by rw [log2_eq]; exact Nat.lt_log2_self)]; rfl

theorem digitUnits_injective {i j : Nat} (h : Prim.digitUnits 36 i = Prim.digitUnits 36 j) : i = j := by rw [← digitUnits_fold i, h, digitUnits_fold]

/-- It has digits and small letters only. -/
theorem digitUnits_are (n : Nat) : ∀ u ∈ Prim.digitUnits 36 n, 0x30 ≤ u ∧ u ≤ 0x39 ∨ 0x61 ≤ u ∧ u ≤ 0x7A := by
  intro u hu
  cases n with
  | zero => rw [show Prim.digitUnits 36 0 = [0x30] from rfl, List.mem_singleton] at hu; subst hu; decide
  | succ n =>
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (show u ∈ (Prim.digitsOf 36 (log2 (n + 1) + 1) (n + 1) []).map Prim.digitUnit from hu)
    have lt := ShortcutCorrect.Keys.digitsOf_lt (radix := 36) (by decide) _ _ [] (fun _ h => absurd h List.not_mem_nil) d hd
    exact (by decide : ∀ d, d < 36 → 0x30 ≤ Prim.digitUnit d ∧ Prim.digitUnit d ≤ 0x39 ∨ 0x61 ≤ Prim.digitUnit d ∧ Prim.digitUnit d ≤ 0x7A) d lt

/-! ## One more slash -/

theorem moreSlashes_cons (u : Nat) (us : Units) : moreSlashes (u :: us) = if u = 0x2F ∧ us.head? ≠ some 0x2F then u :: 0x2F :: moreSlashes us else u :: moreSlashes us := rfl

theorem moreSlashes_head : ∀ us : Units, (moreSlashes us).head? = us.head?
  | [] => rfl
  | u :: us => by unfold moreSlashes; split <;> rfl

theorem moreSlashes_injective : ∀ {a b : Units}, moreSlashes a = moreSlashes b → a = b
  | [], [], _ => rfl
  | [], v :: b, h => by have := congrArg List.head? h; rw [moreSlashes_head, moreSlashes_head] at this; cases this
  | u :: a, [], h => by have := congrArg List.head? h; rw [moreSlashes_head, moreSlashes_head] at this; cases this
  | u :: a, v :: b, h => by
    have first := congrArg List.head? h
    rw [moreSlashes_head, moreSlashes_head] at first
    cases first
    -- where one of them has a slash more, the other one goes on with a slash
    have other {a b : Units} (ha : a.head? ≠ some 0x2F) (hb : b.head? = some 0x2F) (h : 0x2F :: moreSlashes a = moreSlashes b) : False := by
      cases b with
      | nil => cases hb
      | cons v b =>
        cases hb
        rw [moreSlashes_cons] at h
        split at h
        · have := congrArg List.head? (List.cons.inj h).2
          rw [moreSlashes_head] at this; exact ha this
        · next no =>
          have := congrArg List.head? (List.cons.inj h).2
          rw [moreSlashes_head, moreSlashes_head] at this
          exact ha (this.trans (Classical.byContradiction fun e => no ⟨rfl, e⟩))
    rw [moreSlashes_cons, moreSlashes_cons] at h
    split at h <;> split at h
    · rw [moreSlashes_injective (List.cons.inj (List.cons.inj h).2).2]
    · next ha hb => exact (other ha.2 (Classical.byContradiction fun e => hb ⟨ha.1, e⟩) (List.cons.inj h).2).elim
    · next ha hb => exact (other hb.2 (Classical.byContradiction fun e => ha ⟨hb.1, e⟩) (List.cons.inj h).2.symm).elim
    · rw [moreSlashes_injective (List.cons.inj h).2]

/-! ## A point behind a slash -/

/-- `/.`, which stands between the two halves of a key that is put together. -/
abbrev Cut (us : Units) : Prop := ("/." : Units) <:+: us

theorem cut_eq : ("/." : Units) = [0x2F, 0x2E] := rfl

theorem prefix_cut {u : Nat} {us : Units} : ("/." : Units) <+: u :: us ↔ u = 0x2F ∧ us.head? = some 0x2E := by
  constructor
  · rintro ⟨t, h⟩
    have h : 0x2F :: 0x2E :: t = u :: us := h
    cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    cases us with
    | nil => cases h
    | cons v us => cases h; exact ⟨us, rfl⟩

theorem cut_cons {u : Nat} {us : Units} : Cut (u :: us) ↔ (u = 0x2F ∧ us.head? = some 0x2E) ∨ Cut us := by rw [Cut, List.infix_cons_iff, prefix_cut]

/-- It is in a text at the place where two come together, or it is in one of them. -/
theorem cut_append {us vs : Units} (h : Cut (us ++ vs)) : 0x2F ∈ us ∨ Cut vs := by
  induction us with
  | nil => exact .inr h
  | cons u us ih =>
    rcases cut_cons.1 h with ⟨rfl, _⟩ | h
    · exact .inl List.mem_cons_self
    · exact (ih h).imp_left (List.mem_cons_of_mem _)

theorem cut_moreSlashes : ∀ {us : Units}, Cut (moreSlashes us) → Cut us
  | [], h => h
  | u :: us, h => by
    unfold moreSlashes at h
    split at h
    · next e =>
      rcases cut_cons.1 h with ⟨_, h⟩ | h
      · cases h
      · rcases cut_cons.1 h with ⟨_, h⟩ | h
        · rw [moreSlashes_head] at h; exact cut_cons.2 (.inl ⟨e.1, h⟩)
        · exact cut_cons.2 (.inr (cut_moreSlashes h))
    · rcases cut_cons.1 h with ⟨e, h⟩ | h
      · rw [moreSlashes_head] at h; exact cut_cons.2 (.inl ⟨e, h⟩)
      · exact cut_cons.2 (.inr (cut_moreSlashes h))

/-- Without a `/.` in the first half, the first one is where the two halves come together. -/
theorem first_cut : ∀ {x y a b : Units}, ¬ Cut x → ¬ Cut y → x ++ 0x2F :: 0x2E :: a = y ++ 0x2F :: 0x2E :: b → x = y
  | [], [], _, _, _, _, _ => rfl
  | [], v :: y, a, b, _, hy, h => by
    obtain ⟨rfl, h⟩ := List.cons.inj h
    refine (hy (cut_cons.2 (.inl ⟨rfl, ?_⟩))).elim
    cases y with
    | nil => cases h
    | cons w y => cases h; rfl
  | u :: x, [], a, b, hx, _, h => by
    obtain ⟨rfl, h⟩ := List.cons.inj h
    refine (hx (cut_cons.2 (.inl ⟨rfl, ?_⟩))).elim
    cases x with
    | nil => cases h
    | cons w x => cases h; rfl
  | u :: x, v :: y, a, b, hx, hy, h => by
    rw [(List.cons.inj h).1, first_cut (fun h => hx (cut_cons.2 (.inr h))) (fun h => hy (cut_cons.2 (.inr h))) (List.cons.inj h).2]

/-- Without a `/.` in the second half, the last one is where the two halves come together. -/
theorem last_cut : ∀ {x y a b : Units}, ¬ Cut a → ¬ Cut b → a.head? = some 0x2E → b.head? = some 0x2E → x ++ 0x2F :: a = y ++ 0x2F :: b → a = b
  | [], [], _, _, _, _, _, _, h => (List.cons.inj h).2
  | [], v :: y, a, b, ha, _, _, pb, h => by
    have h : a = y ++ 0x2F :: b := (List.cons.inj h).2
    exact (ha (h ▸ List.infix_append_of_infix_right (cut_cons.2 (.inl ⟨rfl, pb⟩)))).elim
  | u :: x, [], a, b, _, hb, pa, _, h => by
    have h : x ++ 0x2F :: a = b := (List.cons.inj h).2
    exact (hb (h ▸ List.infix_append_of_infix_right (cut_cons.2 (.inl ⟨rfl, pa⟩)))).elim
  | u :: x, v :: y, a, b, ha, hb, pa, pb, h => last_cut ha hb pa pb (List.cons.inj h).2

theorem cut_escaped : ∀ {k : Units}, Cut (k.flatMap escaped) → Cut k
  | [], h => h
  | u :: k, h => by
    rw [List.flatMap_cons] at h
    refine cut_cons.2 ?_
    rcases escaped_cases u with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h
    · exact .inr (cut_escaped ((cut_append h).resolve_left (by decide)))
    · exact .inr (cut_escaped ((cut_append h).resolve_left (by decide)))
    · refine (cut_cons.1 h).imp (fun ⟨e, h⟩ => ⟨e, ?_⟩) cut_escaped
      cases k with
      | nil => cases h
      | cons v k => rcases escaped_cases v with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> rw [List.flatMap_cons, e] at h <;> cases h; rfl

/-! ## Which code units there are -/

theorem plain_append {us vs : Units} (h : ∀ u ∈ us, u < 65536) (h' : ∀ u ∈ vs, u < 65536) : ∀ u ∈ us ++ vs, u < 65536 := fun u hu => (List.mem_append.1 hu).elim (h u) (h' u)

theorem moreSlashes_mem {u : Nat} : ∀ {us : Units}, u ∈ moreSlashes us → u = 0x2F ∨ u ∈ us
  | [], h => .inr h
  | v :: us, h => by
    have rest (h : u ∈ moreSlashes us) := (moreSlashes_mem h).imp_right (List.mem_cons_of_mem v)
    have first (h : u = v) : u = 0x2F ∨ u ∈ v :: us := .inr (h ▸ List.mem_cons_self)
    rw [moreSlashes_cons] at h
    split at h
    · exact (List.mem_cons.1 h).elim first fun h => (List.mem_cons.1 h).elim .inl rest
    · exact (List.mem_cons.1 h).elim first rest

theorem moreSlashes_plain {us : Units} (h : ∀ u ∈ us, u < 65536) : ∀ u ∈ moreSlashes us, u < 65536 :=
  fun u hu => (moreSlashes_mem hu).elim (fun e => by subst e; decide) (h u)

theorem escape_mem {u : Nat} {k : Units} (h : u ∈ escape k) : u ∈ ("$=02" : Units) ∨ (u ≠ 0x3A ∧ u ∈ k) := by
  rw [escape_eq] at h
  rcases List.mem_cons.1 h with rfl | h
  · exact .inl (by decide)
  · obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
    rcases escaped_cases v with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, ne, e⟩ <;> rw [e] at h
    · exact .inl ((by decide : ∀ u ∈ [0x3D, 0x30], u ∈ ("$=02" : Units)) u h)
    · exact .inl ((by decide : ∀ u ∈ [0x3D, 0x32], u ∈ ("$=02" : Units)) u h)
    · rw [List.mem_singleton.1 h]; exact .inr ⟨ne, hv⟩

theorem escape_plain {k : Units} (h : ∀ u ∈ k, u < 65536) : ∀ u ∈ escape k, u < 65536 :=
  fun u hu => (escape_mem hu).elim ((by decide : ∀ u ∈ ("$=02" : Units), u < 65536) u) fun m => h u m.2

theorem escape_colon (k : Units) : 0x3A ∉ escape k := fun h => (escape_mem h).elim (by decide) fun m => m.1 rfl

/-! ## Where the text for an element of an Array ends -/

/-- What can follow the text for an element of an Array: nothing, or what is inside of it. -/
def Follows (r : Units) : Prop := r = [] ∨ r.head? = some 0x3A

/-- Where the texts for two elements end, when what follows is the same altogether. -/
theorem split_same : ∀ {s s' r r' : Units}, 0x3A ∉ s → 0x3A ∉ s' → Follows r → Follows r' → s ++ r = s' ++ r' → s = s'
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], v :: s', r, r', _, hs', hr, _, h => by
    rw [show r = v :: (s' ++ r') from h] at hr
    rcases hr with hr | hr
    · cases hr
    · cases hr; exact absurd List.mem_cons_self hs'
  | u :: s, [], r, r', hs, _, _, hr', h => by
    rw [show r' = u :: (s ++ r) from h.symm] at hr'
    rcases hr' with hr' | hr'
    · cases hr'
    · cases hr'; exact absurd List.mem_cons_self hs
  | u :: s, v :: s', r, r', hs, hs', hr, hr', h => by
    rw [(List.cons.inj h).1, split_same (fun m => hs (List.mem_cons_of_mem _ m)) (fun m => hs' (List.mem_cons_of_mem _ m)) hr hr' (List.cons.inj h).2]

/-! ## The keys that come from one child -/

/-- What the key of an element can be that comes from a child with this name: the name itself, that behind a key of its own, or something inside of the child. -/
inductive KeyFrom (name : Units) : Units → Prop where
  | same : KeyFrom name name
  | own {k : Units} (h : k.head? ≠ some 0x2E) : KeyFrom name (moreSlashes k ++ 0x2F :: name)
  | inside {m : Units} (h : m.head? = some 0x2E) : KeyFrom name (moreSlashes name ++ 0x2F :: m)

/-- No key can come from two names, when there is no `/.` in them. -/
theorem KeyFrom.one {n n' k : Units} (hn : n.head? = some 0x2E) (hn' : n'.head? = some 0x2E) (cut : ¬ Cut n) (cut' : ¬ Cut n') (h : KeyFrom n k) (h' : KeyFrom n' k) : n = n' := by
  -- a `/.` is where the two halves come together
  have seam (x : Units) {m : Units} (hm : m.head? = some 0x2E) : Cut (x ++ 0x2F :: m) := List.infix_append_of_infix_right (cut_cons.2 (.inl ⟨rfl, hm⟩))
  have begins {m : Units} (hm : m.head? = some 0x2E) : ∃ r, m = 0x2E :: r := by
    cases m with
    | nil => cases hm
    | cons u m => cases hm; exact ⟨m, rfl⟩
  -- an own key doesn't begin with a point, and a name does
  have other {k n m x : Units} (hk : k.head? ≠ some 0x2E) (hn : n.head? = some 0x2E) (e : moreSlashes k ++ 0x2F :: m = moreSlashes n ++ 0x2F :: x) : False := by
    have first := congrArg List.head? e
    have hn := (moreSlashes_head n).trans hn
    obtain ⟨r, er⟩ := begins hn
    rw [er] at first
    cases ek : moreSlashes k with
    | nil => rw [ek] at first; cases first
    | cons u us =>
      rw [ek] at first
      exact hk (by rw [← moreSlashes_head, ek]; exact first)
  cases h with
  | same => cases h' with
    | same => rfl
    | own => exact absurd (seam _ hn') cut
    | inside hm => exact absurd (seam _ hm) cut
  | @own k hk =>
    generalize e : moreSlashes k ++ 0x2F :: n = x at h'
    cases h' with
    | same => exact absurd (e ▸ seam _ hn) cut'
    | own => exact last_cut cut cut' hn hn' e
    | inside hm => exact (other hk hn' e).elim
  | @inside m hm =>
    generalize e : moreSlashes n ++ 0x2F :: m = x at h'
    cases h' with
    | same => exact absurd (e ▸ seam _ hm) cut'
    | own hk => exact (other hk hn e.symm).elim
    | @inside m' hm' =>
      obtain ⟨r, rfl⟩ := begins hm
      obtain ⟨r', rfl⟩ := begins hm'
      exact moreSlashes_injective (first_cut (fun h => cut (cut_moreSlashes h)) (fun h => cut' (cut_moreSlashes h)) e)

end ReactDom.Children
