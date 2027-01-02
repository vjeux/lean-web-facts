import ReactDom.ElementsRight
import ReactDom.Keys

/-!
# What `Children.map` and `Children.toArray` give

About the functions in `Children.lean` (issue #38), and there is no JavaScript in it:

- `map_right` says which calls of the page's function are made, and what comes back, `map_flat` what can be in the list, and `map_ends` when there is one. `toArray_right`, `toArray_ends`,
  `count_right` and `count_ends` say this of two others.
- `map_keys` says that each element in the list has a key, and that these are different from each other. React puts them together so that they are, when it's so in each Array of children and in each
  one that the function returns. But that isn't enough, and the theorem needs two conditions more. `map_keys_one` and `toArray_keys` don't need them.

What a theorem wants of the page's function is about the calls of this one run, and about no other ones: `calls` says which these are, and `calls_each` shows something of all of them.

`lean/Example/ReactChildren.lean` has children for which React makes the same key twice, for each of the conditions.
-/

namespace ReactDom.Children

open Ecma Ecma.Machine EcmaEngine Facts.Pieces Elements

/-! ## What is said of children -/

mutual
/-- The children that count, in their order, as React's documentation has it: "Empty nodes (null, undefined, and Booleans), strings, numbers, and React elements count as individual nodes. Arrays don't
count as individual nodes, but their children do." For the page an empty node is *null*. A function and a Symbol don't count. -/
def counting : Data → List Data
  | .val .undefined | .val .null | .val (.bool _) => [.val .null]
  | .val (.sym _) | .val (.obj _) | .content _ => []
  | .val v => [.val v]
  | .object ps => [.object ps]
  | .list ds => countingIn ds
def countingIn : List Data → List Data
  | [] => []
  | d :: ds => counting d ++ countingIn ds
end

/-- The calls of the page's function: one for each child that counts, in their order, with the numbers 0, 1, 2, … Each finds the page as the one before has left it. -/
def calls {W : Type} (func : (child : Data) → (index : Nat) → StateT W Option Data) (children : Data) : StateT W Option (List Data) :=
  (counting children).zipIdx.mapM fun (child, index) => func child index

/-- *null* or *undefined* -/
def isNothing : Data → Bool
  | .val .undefined | .val .null => true
  | _ => false

/-- What something that the function returns is in the list that comes back: nothing for *null* and *undefined*, the children of an Array but for *null*, and else itself. -/
def nodesIn : Data → List Data
  | .val .undefined | .val .null => []
  | .list ds => (countingIn ds).filter (!isNothing ·)
  | d => [d]

section
variable (L : Loaded) (portal : Ref)

/-- What stays when an element gets another key: its type and its properties. Everything else is as it is. An element that React's functions have made has nothing else than these and its key, since
its `ref` is that of its properties. One that a page has made by hand can have another `ref`, and more, and it loses both. -/
def unkeyed : Data → Data
  | .object ps => if isMarked L.element ps then .list [get ps (Elements.named u%"type"), get ps (Elements.named u%"props")] else .object ps
  | d => d

mutual
/-- Whether `Children.lean` says something of this as a child: of an element with a text or no key, and with an object as its `props` that is no Array and no function, of a portal with a text or no
key, of a function, of everything that is no object, and of an Array of all these. -/
def isNode : Data → Bool
  | .val (.obj r) => L.isFunction r
  | .val _ => true
  | .object ps => (keyIn L (.object ps)).isSome && if isMarked L.element ps then get ps (Elements.named u%"props") matches .object _ else isMarked portal ps
  | .list ds => areNodes ds
  | .content _ => false
def areNodes : List Data → Bool
  | [] => true
  | d :: ds => isNode d && areNodes ds
end

/-- The keys that the elements and portals in an Array have. -/
def keysOf (ds : List Data) : List Units := ds.filterMap fun d => (keyIn L d).join

/-- The keys that the elements in an Array have. -/
def elementKeys (ds : List Data) : List Units := ds.filterMap fun d => if isValidElement L d = some true then (keyIn L d).join else none

/-- Each element in an Array has a text as its key, and no two of them have the same one. -/
def KeysDiffer (ds : List Data) : Prop := (∀ d ∈ ds, isValidElement L d = some true → ∃ k, keyIn L d = some (some k)) ∧ (elementKeys L ds).Nodup

mutual
/-- Whether no two children have the same key, in each Array by itself. -/
def isDistinct : Data → Bool
  | .list ds => decide (keysOf L ds).Nodup && areDistinct ds
  | _ => true
def areDistinct : List Data → Bool
  | [] => true
  | d :: ds => isDistinct d && areDistinct ds
end

/-- What the function can return for a child without making a key twice: in an Array no two children have the same key, and an element alone has no key that begins with a point, unless the child has
the same one. -/
def Returnable (child returned : Data) : Prop :=
  isDistinct L returned = true ∧ ∀ k, isValidElement L returned = some true → keyIn L returned = some (some k) → k.head? = some 0x2E → keyIn L child = some (some k)

/-- What the function has returned for a child is no Array, and an element has no key but that of the child. -/
def KeepsKey (child returned : Data) : Prop := (∀ ds, returned ≠ .list ds) ∧ ∀ k, isValidElement L returned = some true → keyIn L returned = some (some k) → keyIn L child = some (some k)
end

section
variable {L : Loaded} {portal : Ref}

/-! ## Which children there are -/

theorem nodup_one {α : Type} (a : α) : [a].Nodup := List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩

theorem keysOf_cons (d : Data) (ds : List Data) : keysOf L (d :: ds) = (keyIn L d).join.toList ++ keysOf L ds := by
  unfold keysOf
  rw [List.filterMap_cons]
  cases (keyIn L d).join <;> rfl

theorem childrenOf_list (n : Units) (ds : List Data) : childrenOf L portal n (.list ds) = childrenIn L portal (if n = [] then "." else n ++ (":" : Units)) 0 ds := rfl

theorem childrenIn_cons {p : Units} {i : Nat} {d : Data} {ds : List Data} {cs : List (Data × Units)} (h : childrenIn L portal p i (d :: ds) = some cs) :
    ∃ s a b, getElementKey L d i = some s ∧ childrenOf L portal (p ++ s) d = some a ∧ childrenIn L portal p (i + 1) ds = some b ∧ cs = a ++ b := by
  simp only [childrenIn, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨s, hs, a, ha, b, hb, h⟩ := h
  exact ⟨s, a, b, hs, ha, hb, h.symm⟩

/-- What a value is that is no Array: nothing is said of it, or it doesn't count, or it's one child. -/
theorem childrenOf_one (n : Units) {d : Data} (no : ∀ ds, d ≠ .list ds) : childrenOf L portal n d = none ∨ (childrenOf L portal n d = some [] ∧ counting d = []) ∨
    ∃ c, childrenOf L portal n d = found L n c ∧ counting d = [c] ∧ keyIn L c = keyIn L d ∧ (∀ ds, c ≠ .list ds) ∧ c ≠ .val .undefined ∧ ∀ b, c ≠ .val (.bool b) := by
  cases d with
  | list ds => exact absurd rfl (no ds)
  | content ds => exact .inl rfl
  | object ps =>
    unfold childrenOf
    split
    · exact .inr (.inr ⟨_, rfl, rfl, rfl, nofun, nofun, nofun⟩)
    · exact .inl rfl
  | val v => cases v with
    | undefined | null | bool b => exact .inr (.inr ⟨_, rfl, rfl, rfl, nofun, nofun, nofun⟩)
    | sym r => exact .inr (.inl ⟨rfl, rfl⟩)
    | obj r =>
      unfold childrenOf
      split
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inl rfl
    | _ => exact .inr (.inr ⟨_, rfl, rfl, rfl, nofun, nofun, nofun⟩)

theorem found_named {n : Units} (hn : n ≠ []) (c : Data) : found L n c = some [(c, n)] := ite_eq_right hn

mutual
/-- The children that React finds are those that count, in their order. -/
theorem childrenOf_counting {n : Units} : ∀ {d : Data} {cs : List (Data × Units)}, childrenOf L portal n d = some cs → cs.map (·.1) = counting d
  | .list ds, cs, h => childrenIn_counting (ds := ds) h
  | .val v, cs, h => one (fun _ => nofun) h
  | .object ps, cs, h => one (fun _ => nofun) h
  | .content ds, cs, h => by cases h
where
  one {d : Data} {cs : List (Data × Units)} (no : ∀ ds, d ≠ .list ds) (h : childrenOf L portal n d = some cs) : cs.map (·.1) = counting d := by
    rcases childrenOf_one (L := L) (portal := portal) n no with e | ⟨e, c⟩ | ⟨c, e, hc, _⟩ <;> rw [e] at h
    · cases h
    · cases h; rw [c]; rfl
    · rw [hc]
      unfold found at h
      split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
      · cases h; rfl
theorem childrenIn_counting {p : Units} : ∀ {i : Nat} {ds : List Data} {cs : List (Data × Units)}, childrenIn L portal p i ds = some cs → cs.map (·.1) = countingIn ds
  | _, [], cs, h => by cases h; rfl
  | i, d :: ds, cs, h => by
    obtain ⟨s, a, b, _, ha, hb, rfl⟩ := childrenIn_cons h
    rw [List.map_append, childrenOf_counting ha, childrenIn_counting hb]; rfl
end

/-- One child that counts as it is. So it's no Array, and no *undefined* and no Boolean, which count as *null*. -/
def IsOne (c : Data) : Prop := (∀ ds, c ≠ .list ds) ∧ counting c = [c]

mutual
theorem counting_are : ∀ (d : Data), ∀ c ∈ counting d, IsOne c
  | .val v => fun c hc => by cases v <;> first | (rw [List.mem_singleton.1 hc]; exact ⟨nofun, rfl⟩) | exact absurd hc List.not_mem_nil
  | .object ps => fun c hc => by rw [List.mem_singleton.1 hc]; exact ⟨nofun, rfl⟩
  | .content ds => fun c hc => absurd hc List.not_mem_nil
  | .list ds => countingIn_are ds
theorem countingIn_are : ∀ (ds : List Data), ∀ c ∈ countingIn ds, IsOne c
  | [] => List.forall_mem_nil _
  | d :: ds => fun c hc => (List.mem_append.1 hc).elim (counting_are d c) (countingIn_are ds c)
end

/-- In an Array of these each has its place as its number. -/
theorem counting_ones : ∀ {ds : List Data}, (∀ d ∈ ds, IsOne d) → counting (.list ds) = ds
  | [], _ => rfl
  | d :: ds, one => by
    show counting d ++ counting (.list ds) = _
    rw [(one d List.mem_cons_self).2, counting_ones fun d hd => one d (List.mem_cons_of_mem _ hd)]; rfl

/-- Another key makes no difference to how something counts. -/
theorem IsOne.unkeyed {c d : Data} (one : IsOne c) (no : ∀ ds, d ≠ .list ds) (same : unkeyed L c = Children.unkeyed L d) : IsOne d := by
  refine ⟨no, ?_⟩
  cases d with
  | object ps => rfl
  | list ds => exact absurd rfl (no ds)
  | _ => cases c with
    | object ps =>
      rw [show Children.unkeyed L (.object ps) = if isMarked L.element ps then .list _ else .object ps from rfl] at same
      split at same <;> cases same
    | _ => cases same <;> exact one.2

/-! ## How a name is made -/

/-- A text that stands in front of a name: it begins with a point, and there is no slash in it. -/
def Front (p : Units) : Prop := p.head? = some 0x2E ∧ ∀ u ∈ p, u ≠ 0x2F ∧ u < 65536

theorem Front.append {p s : Units} (h : Front p) (hs : ∀ u ∈ s, u ≠ 0x2F ∧ u < 65536) : Front (p ++ s) := by
  refine ⟨?_, fun u hu => (List.mem_append.1 hu).elim (h.2 u) (hs u)⟩
  cases p with
  | nil => cases h.1
  | cons v p => exact h.1

theorem Front.ne_nil {p : Units} (h : Front p) : p ≠ [] := fun e => by subst e; cases h.1

theorem front_point : Front ("." : Units) := ⟨rfl, by decide⟩

/-- The name of a child: there is a slash in it only when its key has one. -/
def Named (L : Loaded) (c : Data × Units) : Prop := ∃ p, Front p ∧ (c.2 = p ∨ ∃ k, keyIn L c.1 = some (some k) ∧ c.2 = p ++ escape k)

theorem digits_plain (i : Nat) : ∀ u ∈ Prim.digitUnits 36 i, u ≠ 0x2F ∧ u < 65536 := fun u hu => by have := digitUnits_are i u hu; omega

theorem getElementKey_cases {d : Data} {i : Nat} {s : Units} (h : getElementKey L d i = some s) :
    (keyIn L d = some none ∧ s = Prim.digitUnits 36 i) ∨ ∃ k, keyIn L d = some (some k) ∧ s = escape k := by
  obtain ⟨k, hk, e⟩ := Option.map_eq_some_iff.1 h
  cases k with
  | none => exact .inl ⟨hk, e.symm⟩
  | some k => exact .inr ⟨k, hk, e.symm⟩

mutual
theorem childrenOf_named {p s : Units} {i : Nat} (hp : Front p) : ∀ {d : Data} {cs : List (Data × Units)}, getElementKey L d i = some s → childrenOf L portal (p ++ s) d = some cs → ∀ c ∈ cs, Named L c
  | .list ds, cs, hs, h => by
    have hs : Prim.digitUnits 36 i = s := Option.some.inj hs
    have front : Front (p ++ s) := hp.append (hs ▸ digits_plain i)
    rw [childrenOf_list, ite_eq_right front.ne_nil] at h
    exact childrenIn_named (front.append (by decide)) h
  | .val v, cs, hs, h => one (d := .val v) hp (fun _ => nofun) hs h
  | .object ps, cs, hs, h => one (d := .object ps) hp (fun _ => nofun) hs h
  | .content ds, cs, hs, h => by cases h
where
  one {p s : Units} {i : Nat} (hp : Front p) {d : Data} {cs : List (Data × Units)} (no : ∀ ds, d ≠ .list ds) (hs : getElementKey L d i = some s) (h : childrenOf L portal (p ++ s) d = some cs) :
      ∀ c ∈ cs, Named L c := by
    have ne : p ++ s ≠ [] := fun e => hp.ne_nil (List.append_eq_nil_iff.1 e).1
    rcases childrenOf_one (L := L) (portal := portal) (p ++ s) no with e | ⟨e, _⟩ | ⟨c, e, _, key, _⟩ <;> rw [e] at h
    · cases h
    · cases h; exact List.forall_mem_nil _
    · rw [found_named ne] at h
      cases h
      intro c' hc
      rw [List.mem_singleton.1 hc]
      rcases getElementKey_cases hs with ⟨_, rfl⟩ | ⟨k, hk, rfl⟩
      · exact ⟨_, hp.append (digits_plain i), .inl rfl⟩
      · exact ⟨_, hp, .inr ⟨k, key.trans hk, rfl⟩⟩
theorem childrenIn_named {p : Units} (hp : Front p) : ∀ {i : Nat} {ds : List Data} {cs : List (Data × Units)}, childrenIn L portal p i ds = some cs → ∀ c ∈ cs, Named L c
  | _, [], cs, h => by cases h; exact List.forall_mem_nil _
  | i, d :: ds, cs, h => by
    obtain ⟨s, a, b, hs, ha, hb, rfl⟩ := childrenIn_cons h
    exact fun c hc => (List.mem_append.1 hc).elim (childrenOf_named hp hs ha c) (childrenIn_named hp hb c)
end

/-- A key is a String, so its code units have 16 bits. -/
theorem keyIn_plain {d : Data} {k : Units} (h : keyIn L d = some (some k)) : ∀ u ∈ k, u < 65536 := by
  unfold keyIn at h
  split at h
  · split at h
    · cases h
    · rename_i v _ _; cases v <;> cases h; exact Text.units_lt _
    · cases h
  · split at h <;> cases h
  · cases h

/-- The name of a child begins with a point, and its code units have 16 bits. There is a `/.` in it only when its key has one. -/
theorem Named.is {c : Data × Units} (h : Named L c) : c.2.head? = some 0x2E ∧ (∀ u ∈ c.2, u < 65536) ∧ (Cut c.2 → ∃ k, keyIn L c.1 = some (some k) ∧ Cut k) := by
  obtain ⟨p, hp, e | ⟨k, hk, e⟩⟩ := h <;> rw [e]
  · refine ⟨hp.1, fun u hu => (hp.2 u hu).2, fun cut => ?_⟩
    obtain ⟨a, b, e⟩ := cut
    exact absurd rfl (hp.2 0x2F (by rw [← e]; simp [cut_eq])).1
  · refine ⟨?_, plain_append (fun u hu => (hp.2 u hu).2) (escape_plain (keyIn_plain hk)), fun cut => ⟨k, hk, ?_⟩⟩
    · cases p with
      | nil => cases hp.1
      | cons u p => exact hp.1
    · rcases cut_append cut with h | h
      · exact absurd rfl (hp.2 _ h).1
      · rw [escape_eq] at h
        rcases cut_cons.1 h with ⟨e, _⟩ | h
        · cases e
        · exact cut_escaped h

theorem childrenOf_is {d : Data} {cs : List (Data × Units)} (h : childrenOf L portal [] d = some cs) : ∀ c ∈ cs, Named L c := by
  have one {c : Data} {cs : List (Data × Units)} (h : found L [] c = some cs) : ∀ c ∈ cs, Named L c := by
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 (show (getElementKey L c 0).map (fun key => [(c, ("." : Units) ++ key)]) = some cs from h)
    intro c' hc
    rw [List.mem_singleton.1 hc]
    rcases getElementKey_cases hs with ⟨_, rfl⟩ | ⟨k, hk, rfl⟩
    · exact ⟨_, front_point.append (digits_plain 0), .inl rfl⟩
    · exact ⟨_, front_point, .inr ⟨k, hk, rfl⟩⟩
  have alone {d : Data} (no : ∀ ds, d ≠ .list ds) (h : childrenOf L portal [] d = some cs) : ∀ c ∈ cs, Named L c := by
    rcases childrenOf_one (L := L) (portal := portal) [] no with e | ⟨e, _⟩ | ⟨c, e, _⟩ <;> rw [e] at h
    · cases h
    · cases h; exact List.forall_mem_nil _
    · exact one h
  cases d with
  | list ds => exact childrenIn_named front_point h
  | content ds => cases h
  | val v => exact alone (d := .val v) (fun _ => nofun) h
  | object ps => exact alone (d := .object ps) (fun _ => nofun) h

/-! ## Names are different -/

mutual
theorem childrenOf_begins {n : Units} (hn : n ≠ []) : ∀ {d : Data} {cs : List (Data × Units)}, childrenOf L portal n d = some cs → ∀ c ∈ cs, ∃ r, c.2 = n ++ r ∧ Follows r
  | .list ds, cs, h => fun c hc => by
    rw [childrenOf_list, ite_eq_right hn] at h
    obtain ⟨_, _, s, r, _, _, e, _⟩ := childrenIn_begins (fun e => hn (List.append_eq_nil_iff.1 e).1) h c hc
    exact ⟨0x3A :: (s ++ r), by rw [e]; simp only [List.append_assoc]; rfl, .inr rfl⟩
  | .val v, cs, h => one (d := .val v) (fun _ => nofun) h
  | .object ps, cs, h => one (d := .object ps) (fun _ => nofun) h
  | .content ds, cs, h => by cases h
where
  one {d : Data} {cs : List (Data × Units)} (no : ∀ ds, d ≠ .list ds) (h : childrenOf L portal n d = some cs) : ∀ c ∈ cs, ∃ r, c.2 = n ++ r ∧ Follows r := by
    rcases childrenOf_one (L := L) (portal := portal) n no with e | ⟨e, _⟩ | ⟨c, e, _⟩ <;> rw [e] at h
    · cases h
    · cases h; exact List.forall_mem_nil _
    · rw [found_named hn] at h
      cases h
      intro c' hc
      rw [List.mem_singleton.1 hc]
      exact ⟨[], (List.append_nil _).symm, .inl rfl⟩
theorem childrenIn_begins {p : Units} (hp : p ≠ []) : ∀ {i : Nat} {ds : List Data} {cs : List (Data × Units)}, childrenIn L portal p i ds = some cs → ∀ c ∈ cs,
    ∃ j d s r, ds[j]? = some d ∧ getElementKey L d (i + j) = some s ∧ c.2 = p ++ s ++ r ∧ Follows r
  | _, [], cs, h => by cases h; exact List.forall_mem_nil _
  | i, d :: ds, cs, h => by
    obtain ⟨s, a, b, hs, ha, hb, rfl⟩ := childrenIn_cons h
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨r, e, f⟩ := childrenOf_begins (fun e => hp (List.append_eq_nil_iff.1 e).1) ha c hc
      exact ⟨0, d, s, r, rfl, hs, e, f⟩
    · obtain ⟨j, d', s', r, hd, hs', e, f⟩ := childrenIn_begins hp hb c hc
      exact ⟨j + 1, d', s', r, hd, by rw [← hs']; congr 1; omega, e, f⟩
end

theorem getElementKey_colon {d : Data} {i : Nat} {s : Units} (h : getElementKey L d i = some s) : 0x3A ∉ s := by
  rcases getElementKey_cases h with ⟨_, rfl⟩ | ⟨k, _, rfl⟩
  · exact fun h => by have := digitUnits_are i _ h; omega
  · exact escape_colon k

/-- Two elements of an Array can only have the same text when they have the same key. -/
theorem getElementKey_same {d d' : Data} {i j : Nat} {s : Units} (h : getElementKey L d i = some s) (h' : getElementKey L d' j = some s) (ne : i ≠ j) :
    ∃ k, keyIn L d = some (some k) ∧ keyIn L d' = some (some k) := by
  have dollar (k : Units) (i : Nat) : Prim.digitUnits 36 i ≠ escape k := fun e => by
    have := digitUnits_are i 0x24 (by rw [e]; exact List.mem_cons_self); omega
  rcases getElementKey_cases h with ⟨_, rfl⟩ | ⟨k, hk, rfl⟩ <;> rcases getElementKey_cases h' with ⟨_, e⟩ | ⟨k', hk', e⟩
  · exact absurd (digitUnits_injective e) ne
  · exact absurd e (dollar k' i)
  · exact absurd e.symm (dollar k j)
  · rw [escape_injective e] at hk; exact ⟨k', hk, hk'⟩

theorem mem_keysOf {ds : List Data} {j : Nat} {d : Data} {k : Units} (hd : ds[j]? = some d) (hk : keyIn L d = some (some k)) : k ∈ keysOf L ds :=
  List.mem_filterMap.2 ⟨d, List.mem_of_getElem? hd, by rw [hk]; rfl⟩

mutual
/-- No two children have the same name, when no two have the same key in one Array. -/
theorem childrenOf_names {n : Units} (hn : n ≠ []) : ∀ {d : Data} {cs : List (Data × Units)}, isDistinct L d = true → childrenOf L portal n d = some cs → (cs.map (·.2)).Nodup
  | .list ds, cs, hd, h => by
    rw [childrenOf_list, ite_eq_right hn] at h
    obtain ⟨keys, each⟩ := Bool.and_eq_true_iff.1 hd
    exact childrenIn_names (fun e => hn (List.append_eq_nil_iff.1 e).1) (of_decide_eq_true keys) each h
  | .val v, cs, _, h => one (d := .val v) (fun _ => nofun) h
  | .object ps, cs, _, h => one (d := .object ps) (fun _ => nofun) h
  | .content ds, cs, _, h => by cases h
where
  one {n : Units} {d : Data} {cs : List (Data × Units)} (no : ∀ ds, d ≠ .list ds) (h : childrenOf L portal n d = some cs) : (cs.map (·.2)).Nodup := by
    rcases childrenOf_one (L := L) (portal := portal) n no with e | ⟨e, _⟩ | ⟨c, e, _⟩ <;> rw [e] at h
    · cases h
    · cases h; exact List.nodup_nil
    · unfold found at h
      split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact nodup_one _
      · cases h; exact nodup_one _
theorem childrenIn_names {p : Units} (hp : p ≠ []) : ∀ {i : Nat} {ds : List Data} {cs : List (Data × Units)}, (keysOf L ds).Nodup → areDistinct L ds = true → childrenIn L portal p i ds = some cs →
    (cs.map (·.2)).Nodup
  | _, [], cs, _, _, h => by cases h; exact List.nodup_nil
  | i, d :: ds, cs, keys, each, h => by
    obtain ⟨s, a, b, hs, ha, hb, rfl⟩ := childrenIn_cons h
    have ne : p ++ s ≠ [] := fun e => hp (List.append_eq_nil_iff.1 e).1
    rw [keysOf_cons, List.nodup_append] at keys
    rw [List.map_append, List.nodup_append]
    obtain ⟨first, each⟩ := Bool.and_eq_true_iff.1 each
    refine ⟨childrenOf_names ne first ha, childrenIn_names hp keys.2.1 each hb, fun x hx y hy e => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hy
    obtain ⟨r, er, f⟩ := childrenOf_begins ne ha c hc
    obtain ⟨j, d', s', r', hd', hs', er', f'⟩ := childrenIn_begins hp hb c' hc'
    rw [er, er', List.append_assoc, List.append_assoc] at e
    have same := split_same (getElementKey_colon hs) (getElementKey_colon hs') f f' (List.append_cancel_left e)
    obtain ⟨k, hk, hk'⟩ := getElementKey_same hs (same ▸ hs') (by omega)
    exact keys.2.2 k (by rw [hk]; exact List.mem_cons_self) k (mem_keysOf hd' hk') rfl
end

/-- The same from the beginning, where there is no text yet. -/
theorem names_differ {d : Data} {cs : List (Data × Units)} (hd : isDistinct L d = true) (h : childrenOf L portal [] d = some cs) : (cs.map (·.2)).Nodup := by
  cases d with
  | list ds =>
    obtain ⟨keys, each⟩ := Bool.and_eq_true_iff.1 hd
    exact childrenIn_names (p := ".") (by decide) (of_decide_eq_true keys) each h
  | val v => exact childrenOf_names.one (d := .val v) (fun _ => nofun) h
  | object ps => exact childrenOf_names.one (d := .object ps) (fun _ => nofun) h
  | content ds => cases h

/-! ## What goes into the Array -/

/-- What stands in front of a name for an element with this key. -/
def own (L : Loaded) (child : Data) : Option Units → Units
  | some key => if keyIn L child = some (some key) then [] else moreSlashes key ++ ("/" : Units)
  | none => []

theorem push_eq {front : Units} {child mapped : Data} {name : Units} (h : isNothing mapped = false) : push L front child name mapped = (isValidElement L mapped).bind fun is =>
    if !is then some [mapped] else (keyIn L mapped).bind fun key => (cloneAndReplaceKey L mapped (front ++ own L child key ++ name)).bind fun d => some [d] := by
  have all : push L front child name mapped = (isValidElement L mapped).bind fun is =>
      if !is then some [mapped] else (keyIn L mapped).bind fun key => (cloneAndReplaceKey L mapped (front ++ (match key with
        | some key => if keyIn L child = some (some key) then [] else moreSlashes key ++ ("/" : Units)
        | none => []) ++ name)).bind fun d => some [d] := by
    cases mapped with
    | val v => cases v with
      | undefined | null => cases h
      | _ => rfl
    | _ => rfl
  rw [all]; rfl

theorem push_some {front : Units} {child mapped : Data} {name : Units} {out : List Data} (h : push L front child name mapped = some out) :
    (isNothing mapped = true ∧ out = []) ∨ (isNothing mapped = false ∧ isValidElement L mapped = some false ∧ out = [mapped]) ∨
      ∃ ps props key, mapped = .object ps ∧ isMarked L.element ps = true ∧ keyIn L mapped = some key ∧ get ps (Elements.named u%"props") = .object props ∧
        out = [elementOf L (get ps (Elements.named u%"type")) (.val (.str (.ofUnits (front ++ own L child key ++ name)))) props] := by
  cases nothing : isNothing mapped with
  | true =>
    refine .inl ⟨rfl, ?_⟩
    cases mapped with
    | val v => cases v <;> first | (cases h; rfl) | cases nothing
    | _ => cases nothing
  | false =>
    rw [push_eq nothing] at h
    obtain ⟨is, his, h⟩ := Option.bind_eq_some_iff.1 h
    cases is with
    | false => cases h; exact .inr (.inl ⟨rfl, his, rfl⟩)
    | true =>
      obtain ⟨key, hk, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      cases mapped with
      | object ps =>
        unfold cloneAndReplaceKey at hd
        simp only at hd
        split at hd
        · next props e => cases hd; exact .inr (.inr ⟨ps, props, key, rfl, Option.some.inj his, hk, e, rfl⟩)
        · cases hd
      | _ => cases hd

/-- Each of some things has given one of these lists. -/
inductive Each {α : Type} (P : α → List Data → Prop) : List α → List (List Data) → Prop where
  | nil : Each P [] []
  | cons {a : α} {out : List Data} {as : List α} {outs : List (List Data)} : P a out → Each P as outs → Each P (a :: as) (out :: outs)

theorem Each.of_mapM {α : Type} {f : α → Option (List Data)} {Q : α → Prop} : ∀ {as : List α} {outs : List (List Data)}, (∀ a ∈ as, Q a) → as.mapM f = some outs →
    Each (fun a out => Q a ∧ f a = some out) as outs
  | [], outs, _, h => by cases h; exact .nil
  | a :: as, outs, q, h => by
    rw [List.mapM_cons] at h
    obtain ⟨out, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨outs', hs, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact .cons ⟨q a List.mem_cons_self, ha⟩ (.of_mapM (fun b hb => q b (List.mem_cons_of_mem _ hb)) hs)

theorem given_list (child : Data) (name : Units) (ds : List Data) : given L portal child name (.list ds) = (childrenOf L portal [] (.list ds)).bind fun cs =>
    (cs.mapM fun (x : Data × Units) => push L (moreSlashes name ++ ("/" : Units)) x.1 x.2 x.1).bind fun inside => some inside.flatten := rfl

/-- What is in the list that comes back. A Boolean is there only as `mapped`, and an element has a text as its key. -/
def IsIn (L : Loaded) (mapped d : Data) : Prop := (∀ ds, d ≠ .list ds) ∧ isNothing d = false ∧ (∀ b, d = .val (.bool b) → d = mapped) ∧
  (isValidElement L d = some true → ∃ type key props, IsElement L type (.val (.str key)) props d)

/-- What comes into the list for something that is no Array. -/
theorem push_nodes {front : Units} {child mapped : Data} {name : Units} {out : List Data} (no : ∀ ds, mapped ≠ .list ds) (h : push L front child name mapped = some out) :
    (isNothing mapped = true ∧ out = []) ∨ ∃ d, isNothing mapped = false ∧ out = [d] ∧ unkeyed L d = unkeyed L mapped ∧ IsIn L mapped d := by
  rcases push_some h with h | ⟨some_, other, rfl⟩ | ⟨ps, props, key, rfl, mark, _, hp, rfl⟩
  · exact .inl h
  · exact .inr ⟨mapped, some_, rfl, rfl, no, some_, fun _ _ => rfl, fun h => by rw [other] at h; cases h⟩
  · refine .inr ⟨_, rfl, rfl, ?_, nofun, rfl, nofun, fun _ => ⟨_, _, _, isElement ..⟩⟩
    have valid := (isElement L (get ps (Elements.named u%"type")) (.val (.str (.ofUnits (front ++ own L child key ++ name)))) props).isValid
    have valid := Option.some.inj valid
    unfold elementOf unkeyed
    simp only
    rw [ite_eq_left mark, hp]
    exact ite_eq_left valid

theorem inside_nodes {mapped : Data} {front : Units} {cs : List (Data × Units)} {outs : List (List Data)} (each : Each (fun c out => IsOne c.1 ∧ push L front c.1 c.2 c.1 = some out) cs outs) :
    outs.flatten.map (unkeyed L) = ((cs.map fun c => c.1).filter (!isNothing ·)).map (unkeyed L) ∧ ∀ d ∈ outs.flatten, IsIn L mapped d := by
  induction each with
  | nil => exact ⟨rfl, List.forall_mem_nil _⟩
  | @cons c out cs outs h _ ih =>
    obtain ⟨⟨no, one⟩, h⟩ := h
    rw [List.flatten_cons, List.map_append, ih.1, List.map_cons, List.filter_cons]
    rcases push_nodes no h with ⟨nothing, rfl⟩ | ⟨d, some_, rfl, same, is⟩
    · rw [nothing]; exact ⟨rfl, ih.2⟩
    · rw [some_]
      refine ⟨by rw [List.map_singleton, same]; rfl, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · rw [List.mem_singleton.1 hx]
        exact ⟨is.1, is.2.1, fun b e => (by rw [(is.2.2.1 b e).symm.trans e] at one; cases one), is.2.2.2⟩
      · exact ih.2 x hx

/-- What the list gets for one child. -/
theorem given_nodes {child mapped : Data} {name : Units} {out : List Data} (h : given L portal child name mapped = some out) :
    out.map (unkeyed L) = (nodesIn mapped).map (unkeyed L) ∧ ∀ d ∈ out, IsIn L mapped d := by
  have alone {mapped : Data} (no : ∀ ds, mapped ≠ .list ds) (h : push L [] child name mapped = some out) : out.map (unkeyed L) = (nodesIn mapped).map (unkeyed L) ∧ ∀ d ∈ out, IsIn L mapped d := by
    rcases push_nodes no h with ⟨nothing, rfl⟩ | ⟨d, some_, rfl, same, is⟩
    · refine ⟨?_, List.forall_mem_nil _⟩
      cases mapped with
      | val v => cases v <;> first | rfl | cases nothing
      | _ => cases nothing
    · have one : nodesIn mapped = [mapped] := by
        cases mapped with
        | val v => cases v <;> first | rfl | cases some_
        | list ds => exact absurd rfl (no ds)
        | _ => rfl
      rw [one, List.map_singleton, List.map_singleton, same]
      exact ⟨rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact is⟩
  cases mapped with
  | list ds =>
    rw [given_list] at h
    obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨outs, ho, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [show nodesIn (.list ds) = (counting (.list ds)).filter (!isNothing ·) from rfl, ← childrenOf_counting hcs]
    exact inside_nodes (.of_mapM (Q := fun c => IsOne c.1) (fun c hc => counting_are (.list ds) c.1 (by rw [← childrenOf_counting hcs]; exact List.mem_map_of_mem hc)) ho)
  | val v => exact alone (mapped := .val v) (fun _ => nofun) h
  | object ps => exact alone (mapped := .object ps) (fun _ => nofun) h
  | content ds => exact alone (mapped := .content ds) (fun _ => nofun) h

/-! ## The keys that go into it -/

theorem elementKeys_append (as bs : List Data) : elementKeys L (as ++ bs) = elementKeys L as ++ elementKeys L bs := List.filterMap_append

theorem elementKeys_other {d : Data} (h : isValidElement L d = some false) : elementKeys L [d] = [] := by
  unfold elementKeys; rw [List.filterMap_cons, ite_eq_right (by rw [h]; decide)]; rfl

theorem elementKeys_element {type : Data} {key : Units} {props : List (Text × Data)} (valid : ∀ u ∈ key, u < 65536) :
    elementKeys L [elementOf L type (.val (.str (.ofUnits key))) props] = [key] := by
  have mark : isValidElement L (elementOf L type (.val (.str (.ofUnits key))) props) = some true := by
    show some (L.element == L.element) = some true
    rw [BEq.rfl]
  have has : keyIn L (elementOf L type (.val (.str (.ofUnits key))) props) = some (some (Text.ofUnits key).units) := rfl
  unfold elementKeys
  rw [List.filterMap_cons, ite_eq_left mark, has, Text.units_ofUnits key valid]; rfl

/-- When two things never give the same key, the keys of all that they give are different. -/
theorem Each.keys {α : Type} {P : α → List Data → Prop} {K : α → Units → Prop} (each : ∀ a out, P a out → (elementKeys L out).Nodup ∧ ∀ k ∈ elementKeys L out, K a k) :
    ∀ {as : List α} {outs : List (List Data)}, Each P as outs → as.Pairwise (fun a b => ∀ k, K a k → ¬ K b k) → (elementKeys L outs.flatten).Nodup ∧ ∀ k ∈ elementKeys L outs.flatten, ∃ a ∈ as, K a k
  | _, _, .nil, _ => ⟨List.nodup_nil, List.forall_mem_nil _⟩
  | _, _, .cons (a := a) (out := out) (as := as) (outs := outs) ha rest, h => by
    obtain ⟨apart, h⟩ := List.pairwise_cons.1 h
    obtain ⟨n₁, k₁⟩ := each a out ha
    obtain ⟨n₂, k₂⟩ := Each.keys each rest h
    rw [List.flatten_cons, elementKeys_append]
    refine ⟨List.nodup_append.2 ⟨n₁, n₂, fun x hx y hy e => ?_⟩, fun k hk => ?_⟩
    · obtain ⟨b, hb, hk⟩ := k₂ y hy
      exact apart b hb x (k₁ x hx) (e ▸ hk)
    · rcases List.mem_append.1 hk with hk | hk
      · exact ⟨a, List.mem_cons_self, k₁ k hk⟩
      · obtain ⟨b, hb, hk⟩ := k₂ k hk; exact ⟨b, List.mem_cons_of_mem _ hb, hk⟩

/-- What one child gives: each key once, and all of them from its name. -/
theorem given_keys {c : Data × Units} {d : Data} {out : List Data} (named : Named L c) (ok : Returnable L c.1 d) (h : given L portal c.1 c.2 d = some out) :
    (elementKeys L out).Nodup ∧ ∀ k ∈ elementKeys L out, KeyFrom c.2 k := by
  obtain ⟨point, plain, _⟩ := named.is
  have alone {d : Data} (ok : Returnable L c.1 d) (h : push L [] c.1 c.2 d = some out) : (elementKeys L out).Nodup ∧ ∀ k ∈ elementKeys L out, KeyFrom c.2 k := by
    rcases push_some h with ⟨_, rfl⟩ | ⟨_, no, rfl⟩ | ⟨ps, props, key, rfl, mark, hk, _, rfl⟩
    · exact ⟨List.nodup_nil, List.forall_mem_nil _⟩
    · rw [elementKeys_other no]; exact ⟨List.nodup_nil, List.forall_mem_nil _⟩
    · have from_ : KeyFrom c.2 ([] ++ own L c.1 key ++ c.2) ∧ ∀ u ∈ own L c.1 key, u < 65536 := by
        cases key with
        | none => exact ⟨.same, List.forall_mem_nil _⟩
        | some key =>
          unfold own
          simp only
          split
          · exact ⟨.same, List.forall_mem_nil _⟩
          · next ne =>
            refine ⟨?_, plain_append (moreSlashes_plain (keyIn_plain hk)) (by decide)⟩
            rw [List.nil_append, List.append_assoc]
            exact .own fun e => ne (ok.2 key (congrArg some mark) hk e)
      rw [elementKeys_element (plain_append (plain_append (List.forall_mem_nil _) from_.2) plain)]
      exact ⟨nodup_one _, fun k hk => by rw [List.mem_singleton.1 hk]; exact from_.1⟩
  cases d with
  | list ds =>
    rw [given_list] at h
    obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨outs, ho, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have names := names_differ ok.1 hcs
    have is := childrenOf_is hcs
    have front (x : Data × Units) : moreSlashes c.2 ++ ("/" : Units) ++ x.2 = moreSlashes c.2 ++ 0x2F :: x.2 := List.append_assoc ..
    obtain ⟨nodup, from_⟩ := Each.keys (L := L) (K := fun x k => Named L x ∧ k = moreSlashes c.2 ++ 0x2F :: x.2) (fun x out ⟨named, hx⟩ => by
      rcases push_some hx with ⟨_, rfl⟩ | ⟨_, no, rfl⟩ | ⟨ps, props, key, e, mark, hk, _, rfl⟩
      · exact ⟨List.nodup_nil, List.forall_mem_nil _⟩
      · rw [elementKeys_other no]; exact ⟨List.nodup_nil, List.forall_mem_nil _⟩
      · have none_ : own L x.1 key = [] := by
          cases key with
          | none => rfl
          | some key => exact ite_eq_left hk
        rw [none_, List.append_nil, elementKeys_element (plain_append (plain_append (moreSlashes_plain plain) (by decide)) named.is.2.1)]
        exact ⟨nodup_one _, fun k hk => ⟨named, by rw [List.mem_singleton.1 hk]; exact front x⟩⟩) (.of_mapM is ho)
      ((List.pairwise_map.1 names).imp fun ne k hk hk' => ne (by have := List.append_cancel_left (hk.2.symm.trans hk'.2); exact (List.cons.inj this).2))
    refine ⟨nodup, fun k hk => ?_⟩
    obtain ⟨x, _, named, rfl⟩ := from_ k hk
    exact .inside named.is.1
  | _ => exact alone ok h

end

section
variable {L : Loaded} {portal : Ref} {W : Type} {func : (child : Data) → (index : Nat) → StateT W Option Data}

/-! ## One call after the other -/

theorem bind_some {α β σ : Type} {x : StateT σ Option α} {f : α → StateT σ Option β} {s : σ} {r : β × σ} (h : (x >>= f) s = some r) : ∃ a s', x s = some (a, s') ∧ f a s' = some r := by
  obtain ⟨⟨a, s'⟩, hx, hf⟩ := Option.bind_eq_some_iff.1 (show (x s).bind (fun p => f p.1 p.2) = some r from h)
  exact ⟨a, s', hx, hf⟩

/-- A run over a list, when it's known what the first step does. -/
theorem mapM_first {α β σ : Type} {f : α → StateT σ Option β} {a : α} {as : List α} {s s' : σ} {b : β} (h : f a s = some (b, s')) :
    (a :: as).mapM f s = (as.mapM f s').map fun p => (b :: p.1, p.2) := by
  rw [List.mapM_cons]
  show (f a s).bind _ = _
  rw [h]
  show (as.mapM f s').bind _ = _
  cases as.mapM f s' <;> rfl

/-- One call for each child, and what the list gets from it. -/
theorem runs : ∀ {cs : List (Data × Units)} {n : Nat} {w w' : W} {outs : List (List Data)},
    ((cs.zipIdx n).mapM fun ((child, childKey), index) => (do given L portal child childKey (← func child index) : StateT W Option (List Data))) w = some (outs, w') →
      ∃ returned : List Data, (((cs.map fun (c : Data × Units) => c.1).zipIdx n).mapM fun (child, index) => func child index) w = some (returned, w') ∧ returned.length = cs.length ∧
        Each (fun p out => given L portal p.1.1 p.1.2 p.2 = some out) (cs.zip returned) outs
  | [], n, w, w', outs, h => by cases h; exact ⟨[], rfl, rfl, .nil⟩
  | c :: cs, n, w, w', outs, h => by
    rw [List.zipIdx_cons, List.mapM_cons] at h
    obtain ⟨out, w₁, h₁, h⟩ := bind_some h
    obtain ⟨outs', w₂, h₂, h⟩ := bind_some h
    cases h
    obtain ⟨d, w₃, hd, hg⟩ := bind_some h₁
    obtain ⟨out', hg', e⟩ := Option.bind_eq_some_iff.1 (show (given L portal c.1 c.2 d).bind (fun out => some (out, w₃)) = some (out, w₁) from hg)
    cases e
    obtain ⟨returned, ran, size, each⟩ := runs h₂
    refine ⟨d :: returned, ?_, by rw [List.length_cons, size]; rfl, .cons hg' each⟩
    rw [List.map_cons, List.zipIdx_cons, mapM_first (a := (c.1, n)) (b := d) (s' := w₁) hd, ran]; rfl

/-- `Children.map` for anything but *null* and *undefined*, with what the page has as an argument. -/
theorem map_eq {children : Data} {w : W} (some_ : isNothing children = false) : mapChildren L portal children func w = (childrenOf L portal [] children).bind fun cs =>
    ((cs.zipIdx.mapM fun ((child, childKey), index) => (do given L portal child childKey (← func child index) : StateT W Option (List Data))) w).bind fun p => some (.list p.1.flatten, p.2) := by
  have steps : mapChildren L portal children func = (do
      let all ← (← childrenOf L portal [] children).zipIdx.mapM fun ((child, childKey), index) => do given L portal child childKey (← func child index)
      return .list all.flatten) := by
    cases children with
    | val v => cases v <;> first | rfl | cases some_
    | _ => rfl
  rw [steps]
  cases childrenOf L portal [] children <;> rfl

/-- Its steps, when something comes back. -/
theorem map_runs {children result : Data} {w w' : W} (some_ : isNothing children = false) (h : mapChildren L portal children func w = some (result, w')) :
    ∃ (cs : List (Data × Units)) (returned : List Data) (outs : List (List Data)), childrenOf L portal [] children = some cs ∧ result = .list outs.flatten ∧
      calls func children w = some (returned, w') ∧ returned.length = cs.length ∧ Each (fun p out => given L portal p.1.1 p.1.2 p.2 = some out) (cs.zip returned) outs := by
  rw [map_eq some_] at h
  obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨outs, w₁⟩, ho, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  obtain ⟨returned, ran, size, each⟩ := runs ho
  exact ⟨cs, returned, outs, hcs, rfl, by unfold calls; rw [← childrenOf_counting hcs]; exact ran, size, each⟩

/-- A list comes back only for something else than *null* and *undefined*. -/
theorem not_nothing {children : Data} {list : List Data} {w w' : W} (h : mapChildren L portal children func w = some (.list list, w')) : isNothing children = false := by
  cases children with
  | val v => cases v <;> first | rfl | cases h
  | _ => rfl

theorem map_snd_zip {α β : Type} {as : List α} {bs : List β} (h : bs.length = as.length) : (as.zip bs).map (·.2) = bs := List.map_snd_zip (by omega)

theorem Each.mem {α : Type} {P : α → List Data → Prop} {Q : α → Prop} : ∀ {as : List α} {outs : List (List Data)}, (∀ a ∈ as, Q a) → Each P as outs → Each (fun a out => Q a ∧ P a out) as outs
  | _, _, _, .nil => .nil
  | _, _, h, .cons ha rest => .cons ⟨h _ List.mem_cons_self, ha⟩ (rest.mem fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- When no key can come from two of the names, all keys in the list are different. -/
theorem keys_differ {children : Data} {cs : List (Data × Units)} {returned : List Data} {outs : List (List Data)} {P : Data → Data → Prop} {K : Data × Units → Units → Prop}
    (distinct : isDistinct L children = true) (hcs : childrenOf L portal [] children = some cs) (size : returned.length = cs.length)
    (each : Each (fun p out => given L portal p.1.1 p.1.2 p.2 = some out) (cs.zip returned) outs) (gives : ∀ p ∈ (counting children).zip returned, P p.1 p.2)
    (keys : ∀ c ∈ cs, ∀ d out, P c.1 d → given L portal c.1 c.2 d = some out → (elementKeys L out).Nodup ∧ ∀ k ∈ elementKeys L out, K c k)
    (one : ∀ c ∈ cs, ∀ c' ∈ cs, ∀ k, K c k → K c' k → c.2 = c'.2) : (elementKeys L outs.flatten).Nodup := by
  have fst : (cs.zip returned).map (fun p => p.1) = cs := List.map_fst_zip (by omega)
  have names : ((cs.zip returned).map fun p => p.1.2).Nodup := by
    rw [show (cs.zip returned).map (fun p => p.1.2) = ((cs.zip returned).map fun p => p.1).map (·.2) by rw [List.map_map]; rfl, fst]
    exact names_differ distinct hcs
  have mem (p : (Data × Units) × Data) (hp : p ∈ cs.zip returned) : p.1 ∈ cs ∧ P p.1.1 p.2 := by
    refine ⟨by rw [← fst]; exact List.mem_map_of_mem hp, gives (p.1.1, p.2) ?_⟩
    rw [← childrenOf_counting hcs, List.zip_map_left]
    exact List.mem_map_of_mem (f := Prod.map (fun c : Data × Units => c.1) id) hp
  exact (Each.keys (K := fun p k => p.1 ∈ cs ∧ K p.1 k) (fun p out ⟨⟨hc, hp⟩, h⟩ => (keys p.1 hc p.2 out hp h).imp_right fun k x hx => ⟨hc, k x hx⟩) (each.mem mem)
    ((List.pairwise_map.1 names).imp fun ne k h h' => ne (one _ h.1 _ h'.1 k h.2 h'.2))).1

/-! ## When a list comes back -/

theorem keyIn_ends {d : Data} (h : isNode L portal d = true) : ∃ k, keyIn L d = some k := by
  cases d with
  | object ps => exact Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 h).1
  | list ds => exact ⟨none, rfl⟩
  | content ds => cases h
  | val v => cases v with
    | obj r => exact ⟨none, ite_eq_left h⟩
    | _ => exact ⟨none, rfl⟩

theorem getElementKey_ends {d : Data} (h : isNode L portal d = true) (i : Nat) : ∃ s, getElementKey L d i = some s := by
  obtain ⟨k, hk⟩ := keyIn_ends h
  unfold getElementKey
  rw [hk]; exact ⟨_, rfl⟩

mutual
theorem childrenOf_ends {n : Units} : ∀ {d : Data}, isNode L portal d = true → ∃ cs, childrenOf L portal n d = some cs
  | .list ds, h => by rw [childrenOf_list]; exact childrenIn_ends h
  | .content ds, h => by cases h
  | .object ps, h => by
    obtain ⟨cs, hcs⟩ := one h
    refine ⟨cs, (ite_eq_left ?_).trans hcs⟩
    have marked := (Bool.and_eq_true_iff.1 h).2
    cases m : isMarked L.element ps with
    | true => rfl
    | false => rw [m] at marked; exact marked
  | .val v, h => by
    cases v with
    | undefined | null | bool b => exact one (c := .val .null) rfl
    | sym r => exact ⟨[], rfl⟩
    | obj r => exact ⟨[], ite_eq_left h⟩
    | _ => exact one h
where
  one {n : Units} {c : Data} (h : isNode L portal c = true) : ∃ cs, found L n c = some cs := by
    obtain ⟨s, hs⟩ := getElementKey_ends h 0
    unfold found
    split
    · rw [hs]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
theorem childrenIn_ends {p : Units} : ∀ {i : Nat} {ds : List Data}, areNodes L portal ds = true → ∃ cs, childrenIn L portal p i ds = some cs
  | _, [], _ => ⟨[], rfl⟩
  | i, d :: ds, h => by
    obtain ⟨hd, hs⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨s, key⟩ := getElementKey_ends hd i
    obtain ⟨a, ha⟩ := childrenOf_ends (n := p ++ s) hd
    obtain ⟨b, hb⟩ := childrenIn_ends (p := p) (i := i + 1) hs
    exact ⟨a ++ b, by simp only [childrenIn, key, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩
end

mutual
theorem counting_nodes : ∀ {d : Data}, isNode L portal d = true → ∀ c ∈ counting d, isNode L portal c = true
  | .val v, h => fun c hc => by cases v <;> first | (rw [List.mem_singleton.1 hc]; rfl) | exact absurd hc List.not_mem_nil
  | .object ps, h => fun c hc => by rw [List.mem_singleton.1 hc]; exact h
  | .content ds, h => by cases h
  | .list ds, h => countingIn_nodes h
theorem countingIn_nodes : ∀ {ds : List Data}, areNodes L portal ds = true → ∀ c ∈ countingIn ds, isNode L portal c = true
  | [], _ => List.forall_mem_nil _
  | _ :: _, h => fun c hc => (List.mem_append.1 hc).elim (counting_nodes (Bool.and_eq_true_iff.1 h).1 c) (countingIn_nodes (Bool.and_eq_true_iff.1 h).2 c)
end

theorem push_ends {front : Units} {child mapped : Data} {name : Units} (no : ∀ ds, mapped ≠ .list ds) (h : isNode L portal mapped = true) : ∃ out, push L front child name mapped = some out := by
  cases some_ : isNothing mapped with
  | true => cases mapped with
    | val v => cases v <;> first | exact ⟨_, rfl⟩ | cases some_
    | _ => cases some_
  | false =>
    rw [push_eq some_]
    cases mapped with
    | list ds => exact absurd rfl (no ds)
    | content ds => cases h
    | val v => cases v with
      | obj r => exact ⟨[.val (.obj r)], by rw [show isValidElement L (.val (.obj r)) = some false from ite_eq_left h]; rfl⟩
      | _ => exact ⟨_, rfl⟩
    | object ps =>
      obtain ⟨k, hk⟩ := keyIn_ends h
      have props := (Bool.and_eq_true_iff.1 h).2
      rw [hk]
      show ∃ out, (if !isMarked L.element ps then _ else _) = some out
      cases m : isMarked L.element ps with
      | false => exact ⟨_, rfl⟩
      | true =>
        rw [m, ite_eq_left rfl] at props
        cases e : get ps (Elements.named u%"props") with
        | object ps' => exact ⟨_, by unfold cloneAndReplaceKey; simp only [e]; rfl⟩
        | _ => rw [e] at props; cases props

theorem mapM_ends {α β : Type} {f : α → Option β} : ∀ {as : List α}, (∀ a ∈ as, ∃ b, f a = some b) → ∃ bs, as.mapM f = some bs
  | [], _ => ⟨[], rfl⟩
  | a :: as, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hs⟩ := mapM_ends fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: bs, by rw [List.mapM_cons, hb]; show (as.mapM f).bind _ = _; rw [hs]; rfl⟩

theorem given_ends {child mapped : Data} {name : Units} (h : isNode L portal mapped = true) : ∃ out, given L portal child name mapped = some out := by
  cases mapped with
  | list ds =>
    obtain ⟨cs, hcs⟩ := childrenOf_ends (n := []) h
    have each (c : Data × Units) (hc : c ∈ cs) : c.1 ∈ counting (.list ds) := by rw [← childrenOf_counting hcs]; exact List.mem_map_of_mem hc
    obtain ⟨outs, ho⟩ := mapM_ends (f := fun (x : Data × Units) => push L (moreSlashes name ++ ("/" : Units)) x.1 x.2 x.1) fun c hc =>
      push_ends (portal := portal) (counting_are _ _ (each c hc)).1 (counting_nodes h _ (each c hc))
    exact ⟨outs.flatten, by rw [given_list, hcs, Option.bind_some, ho]; rfl⟩
  | val v => exact push_ends (portal := portal) (mapped := .val v) (fun _ => nofun) h
  | object ps => exact push_ends (portal := portal) (mapped := .object ps) (fun _ => nofun) h
  | content ds => cases h

/-! ## What the calls return -/

/-- What is so of each child with its own number, whatever the page has then, is so of what these calls have returned. -/
theorem calls_each {children : Data} {returned : List Data} {w w' : W} {P : (child returned : Data) → Prop} (ran : calls func children w = some (returned, w'))
    (each : ∀ index child, (counting children)[index]? = some child → ∀ w d w', func child index w = some (d, w') → P child d) : ∀ p ∈ (counting children).zip returned, P p.1 p.2 := by
  have all : ∀ (cs : List Data) (n : Nat) (w : W) (returned : List Data), (∀ i child, cs[i]? = some child → ∀ w d w', func child (n + i) w = some (d, w') → P child d) →
      ((cs.zipIdx n).mapM fun (child, index) => func child index) w = some (returned, w') → ∀ p ∈ cs.zip returned, P p.1 p.2 := by
    intro cs
    induction cs with
    | nil => exact fun _ _ _ _ _ => List.forall_mem_nil _
    | cons c cs ih =>
      intro n w returned each ran
      rw [List.zipIdx_cons, List.mapM_cons] at ran
      obtain ⟨d, w₁, call, ran⟩ := bind_some ran
      obtain ⟨ds, w₂, rest, ran⟩ := bind_some ran
      cases ran
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact each 0 c rfl _ _ _ call
      · exact ih (n + 1) w₁ ds (fun i child hi w d w' call => each (i + 1) child hi w d w' (by rw [show n + (i + 1) = n + 1 + i by omega]; exact call)) rest p hp
  exact all _ 0 w returned (fun i child hi w d w' call => each i child hi w d w' (by rw [Nat.zero_add] at call; exact call)) ran

/-- A function that changes nothing and throws no error. -/
theorem calls_pure {children : Data} {w : W} (f : (child : Data) → (index : Nat) → Data) :
    calls (fun child index => (pure (f child index) : StateT W Option Data)) children w = some ((counting children).zipIdx.map fun p => f p.1 p.2, w) := by
  unfold calls
  exact congrFun (List.mapM_pure (m := StateT W Option) (l := (counting children).zipIdx) (f := fun p => f p.1 p.2)) w

/-! ## The theorems -/

/-- spec 031 FR7: `Children.map` gives *null* and *undefined* back, and calls nothing. -/
theorem map_nothing {children : Data} (nothing : isNothing children = true) : mapChildren L portal children func = pure children := by
  cases children with
  | val v => cases v <;> first | rfl | cases nothing
  | _ => cases nothing

/-- spec 031 FR7: **what `Children.map` does** with anything but *null* and *undefined*, when no error is thrown. The function of the page is called once for each child that counts, in their order,
with the numbers 0, 1, 2, … (`calls`), and nothing else changes what the page has. One list comes back with what these calls have returned. Of an element this says that its type and its properties are
the same as before, and it says nothing of its key (`unkeyed`). -/
theorem map_right {children result : Data} {w w' : W} (some_ : isNothing children = false) (h : mapChildren L portal children func w = some (result, w')) :
    ∃ returned list, calls func children w = some (returned, w') ∧ result = .list list ∧ list.map (unkeyed L) = (returned.flatMap nodesIn).map (unkeyed L) := by
  obtain ⟨cs, returned, outs, _, rfl, ran, size, each⟩ := map_runs some_ h
  refine ⟨returned, _, ran, rfl, ?_⟩
  rw [← map_snd_zip size]
  clear ran size h
  generalize cs.zip returned = all at each
  induction each with
  | nil => rfl
  | cons h _ ih => rw [List.flatten_cons, List.map_append, (given_nodes h).1, ih, List.map_cons, List.flatMap_cons, List.map_append]

/-- spec 031 FR7: **what is in this list**, when the calls have returned these. There is no Array, no *null* and no *undefined*, and a Boolean only when one of the calls has returned it alone. Each
element is one as React makes it, with a text as its key. React makes a new object of it, with the very `props` that it had. Data don't say that (DEC-5), but `react-dom-check elements` compares it. -/
theorem map_flat {children : Data} {list returned : List Data} {w w' : W} (h : mapChildren L portal children func w = some (.list list, w')) (ran : calls func children w = some (returned, w')) :
    ∀ d ∈ list, (∀ ds, d ≠ .list ds) ∧ isNothing d = false ∧ (∀ b, d = .val (.bool b) → d ∈ returned) ∧
      (isValidElement L d = some true → ∃ type key props, IsElement L type (.val (.str key)) props d) := by
  obtain ⟨cs, _, outs, _, e, same, _, each⟩ := map_runs (not_nothing h) h
  cases e
  cases same.symm.trans ran
  replace each := each.mem (Q := fun p => p.2 ∈ returned) fun p hp => (List.of_mem_zip hp).2
  clear h ran same
  generalize cs.zip returned = all at each
  induction each with
  | nil => exact List.forall_mem_nil _
  | cons h _ ih =>
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨no, some_, bool, element⟩ := (given_nodes h.2).2 d hd
      exact ⟨no, some_, fun b e => bool b e ▸ h.1, element⟩
    · exact ih d hd

/-- spec 031 FR7: **and there is a list**, when the calls come back, and something is said of the children and of all that was returned (`isNode`). Without this, the theorems here would also be true
of a function that never gives anything. -/
theorem map_ends {children : Data} {returned : List Data} {w w' : W} (some_ : isNothing children = false) (node : isNode L portal children = true)
    (ran : calls func children w = some (returned, w')) (nodes : ∀ d ∈ returned, isNode L portal d = true) : ∃ list, mapChildren L portal children func w = some (.list list, w') := by
  obtain ⟨cs, hcs⟩ := childrenOf_ends (n := []) node
  rw [map_eq some_, hcs]
  unfold calls at ran
  rw [← childrenOf_counting hcs] at ran
  have all : ∀ (cs : List (Data × Units)) (n : Nat) (w : W) (returned : List Data), (∀ d ∈ returned, isNode L portal d = true) →
      (((cs.map fun (c : Data × Units) => c.1).zipIdx n).mapM fun (child, index) => func child index) w = some (returned, w') →
        ∃ outs, ((cs.zipIdx n).mapM fun ((child, childKey), index) => (do given L portal child childKey (← func child index) : StateT W Option (List Data))) w = some (outs, w') := by
    intro cs
    induction cs with
    | nil => exact fun _ w _ _ ran => by cases ran; exact ⟨[], rfl⟩
    | cons c cs ih =>
      intro n w returned nodes ran
      rw [List.map_cons, List.zipIdx_cons, List.mapM_cons] at ran
      obtain ⟨d, w₁, call, ran⟩ := bind_some ran
      obtain ⟨ds, w₂, rest, ran⟩ := bind_some ran
      cases ran
      obtain ⟨out, ho⟩ := given_ends (child := c.1) (name := c.2) (nodes d List.mem_cons_self)
      obtain ⟨outs, rest⟩ := ih (n + 1) w₁ ds (fun d hd => nodes d (List.mem_cons_of_mem _ hd)) rest
      refine ⟨out :: outs, ?_⟩
      rw [List.zipIdx_cons, mapM_first (b := out) (s' := w₁), rest]
      · rfl
      · show (func c.1 n w).bind (fun p => (given L portal c.1 c.2 p.1).bind fun out => some (out, p.2)) = _
        rw [show func c.1 n w = some (d, w₁) from call]
        show (given L portal c.1 c.2 d).bind _ = _
        rw [ho]; rfl
  obtain ⟨outs, h⟩ := all cs 0 w returned nodes ran
  exact ⟨outs.flatten, by rw [Option.bind_some, h]; rfl⟩

theorem calls_self {children : Data} {w : W} : calls (fun child _ => (pure child : StateT W Option Data)) children w = some (counting children, w) := by
  have := calls_pure (children := children) (w := w) fun child _ => child
  rwa [List.zipIdx_map_fst] at this

/-- spec 031 FR7: **what `Children.toArray` gives**: the children that count, without *null*, and so without a Boolean. Each of them is one child again. An element has the same type and properties as
before, and a text as its key. -/
theorem toArray_right {children result : Data} (h : toArray L portal children = some result) :
    ∃ list, result = .list list ∧ list.map (unkeyed L) = ((counting children).filter (!isNothing ·)).map (unkeyed L) ∧
      ∀ d ∈ list, IsOne d ∧ isNothing d = false ∧ (isValidElement L d = some true → ∃ type key props, IsElement L type (.val (.str key)) props d) := by
  obtain ⟨⟨r, u⟩, hm, h⟩ := Option.map_eq_some_iff.1 h
  cases some_ : isNothing children with
  | true =>
    cases children with
    | val v => cases v <;> first | (cases hm; cases h; exact ⟨[], rfl, rfl, List.forall_mem_nil _⟩) | cases some_
    | _ => cases some_
  | false =>
    obtain ⟨returned, list, ran, rfl, same⟩ := map_right some_ hm
    cases h
    cases calls_self.symm.trans ran
    have same : list.map (unkeyed L) = ((counting children).filter (!isNothing ·)).map (unkeyed L) := by
      rw [same]
      refine congrArg _ ?_
      have one := counting_are children
      generalize counting children = cs at one
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        rw [List.flatMap_cons, List.filter_cons, ih fun x hx => one x (List.mem_cons_of_mem _ hx)]
        have no := (one c List.mem_cons_self).1
        cases c with
        | val v => cases v <;> rfl
        | list ds => exact absurd rfl (no ds)
        | _ => rfl
    refine ⟨list, rfl, same, fun d hd => ?_⟩
    obtain ⟨no, some_, _, element⟩ := map_flat hm ran d hd
    obtain ⟨c, hc, e⟩ := List.mem_map.1 (same ▸ List.mem_map_of_mem hd)
    exact ⟨(counting_are children c (List.mem_filter.1 hc).1).unkeyed no e, some_, element⟩

/-- spec 031 FR7: and it gives a list for all children of which something is said (`isNode`). -/
theorem toArray_ends {children : Data} (node : isNode L portal children = true) : ∃ list, toArray L portal children = some (.list list) := by
  cases some_ : isNothing children with
  | true =>
    cases children with
    | val v => cases v <;> first | exact ⟨[], rfl⟩ | cases some_
    | _ => cases some_
  | false =>
    obtain ⟨list, h⟩ := map_ends some_ node (calls_self (w := ())) (counting_nodes node)
    exact ⟨list, by unfold toArray; rw [h]; rfl⟩

theorem calls_count (children : Data) : ∃ returned, calls (W := Nat) (fun _ _ n => some (.val .undefined, n + 1)) children 0 = some (returned, (counting children).length) ∧
    ∀ d ∈ returned, d = .val .undefined := by
  have all : ∀ (cs : List Data) (i n : Nat), ∃ returned, (cs.zipIdx i).mapM (m := StateT Nat Option) (fun _ n => some (Data.val .undefined, n + 1)) n = some (returned, n + cs.length) ∧
      ∀ d ∈ returned, d = .val .undefined := by
    intro cs
    induction cs with
    | nil => exact fun _ _ => ⟨[], rfl, List.forall_mem_nil _⟩
    | cons c cs ih =>
      intro i n
      obtain ⟨ds, h, are⟩ := ih (i + 1) (n + 1)
      refine ⟨.val .undefined :: ds, ?_, fun d hd => (List.mem_cons.1 hd).elim id (are d)⟩
      rw [List.zipIdx_cons, mapM_first (b := .val .undefined) (s' := n + 1) rfl, h, List.length_cons, Nat.add_right_comm]; rfl
  obtain ⟨returned, h, are⟩ := all (counting children) 0 0
  exact ⟨returned, by rw [Nat.zero_add] at h; exact h, are⟩

/-- spec 031 FR7: what `Children.count` gives: how many children count, and 0 for *null* and *undefined*. -/
theorem count_right {children : Data} {n : Nat} (h : count L portal children = some n) : n = if isNothing children then 0 else (counting children).length := by
  obtain ⟨⟨r, m⟩, hm, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  cases some_ : isNothing children with
  | true =>
    cases children with
    | val v => cases v <;> first | (cases hm; rfl) | cases some_
    | _ => cases some_
  | false =>
    obtain ⟨_, _, ran, _, _⟩ := map_right some_ hm
    obtain ⟨_, h, _⟩ := calls_count children
    exact ((Prod.mk.inj (Option.some.inj (h.symm.trans ran))).2).symm

/-- spec 031 FR7: and it gives a number for all children of which something is said (`isNode`). -/
theorem count_ends {children : Data} (node : isNode L portal children = true) : ∃ n, count L portal children = some n := by
  cases some_ : isNothing children with
  | true =>
    cases children with
    | val v => cases v <;> first | exact ⟨0, rfl⟩ | cases some_
    | _ => cases some_
  | false =>
    obtain ⟨_, ran, are⟩ := calls_count children
    obtain ⟨list, h⟩ := map_ends some_ node ran fun d hd => by rw [are d hd]; rfl
    exact ⟨_, by unfold count; rw [h]; rfl⟩

theorem elements_have_keys {children : Data} {list returned : List Data} {w w' : W} (h : mapChildren L portal children func w = some (.list list, w'))
    (ran : calls func children w = some (returned, w')) : ∀ d ∈ list, isValidElement L d = some true → ∃ k, keyIn L d = some (some k) := fun d hd is => by
  obtain ⟨_, key, _, e⟩ := (map_flat h ran d hd).2.2.2 is
  subst e
  exact ⟨key.units, rfl⟩

/-- spec 031 DEC-10: **all elements that `Children.map` gives have keys that are different from each other**, when no two children in an Array have the same one, and when that is so in each Array that
the calls have returned, too. This needs two conditions more: no key of a child has `/.` in it, and an element that a call has returned alone has no key that begins with a point, unless the child has
the same one. `lean/Example/ReactChildren.lean` has two children with the same key for each of them. -/
theorem map_keys {children : Data} {list returned : List Data} {w w' : W} (h : mapChildren L portal children func w = some (.list list, w')) (ran : calls func children w = some (returned, w'))
    (distinct : isDistinct L children = true) (plain : ∀ k ∈ keysOf L (counting children), ¬ ("/." : Units) <:+: k)
    (gives : ∀ p ∈ (counting children).zip returned, Returnable L p.1 p.2) : KeysDiffer L list := by
  refine ⟨elements_have_keys h ran, ?_⟩
  obtain ⟨cs, _, outs, hcs, e, same, size, each⟩ := map_runs (not_nothing h) h
  cases e
  cases same.symm.trans ran
  have named := childrenOf_is hcs
  have cut (c : Data × Units) (hc : c ∈ cs) : ¬ Cut c.2 := fun h => by
    obtain ⟨k, hk, hc'⟩ := (named c hc).is.2.2 h
    have counts : c.1 ∈ counting children := by rw [← childrenOf_counting hcs]; exact List.mem_map_of_mem hc
    exact plain k (List.mem_filterMap.2 ⟨c.1, counts, by rw [hk]; rfl⟩) hc'
  exact keys_differ (K := fun c => KeyFrom c.2) distinct hcs size each gives (fun c hc _ _ ok h => given_keys (named c hc) ok h)
    fun c hc c' hc' k h h' => h.one (named c hc).is.1 (named c' hc').is.1 (cut c hc) (cut c' hc') h'

/-- spec 031 DEC-10: the same without a condition on the texts of the keys, when each call has returned one thing, with no key but that of the child. So it is for `child => <li>{child}</li>`. -/
theorem map_keys_one {children : Data} {list returned : List Data} {w w' : W} (h : mapChildren L portal children func w = some (.list list, w')) (ran : calls func children w = some (returned, w'))
    (distinct : isDistinct L children = true) (gives : ∀ p ∈ (counting children).zip returned, KeepsKey L p.1 p.2) : KeysDiffer L list := by
  refine ⟨elements_have_keys h ran, ?_⟩
  obtain ⟨cs, _, outs, hcs, e, same, size, each⟩ := map_runs (not_nothing h) h
  cases e
  cases same.symm.trans ran
  refine keys_differ (K := fun c k => k = c.2) distinct hcs size each gives (fun c hc d out ⟨no, same⟩ h => ?_) fun c _ c' _ k h h' => h.symm.trans h'
  have h : push L [] c.1 c.2 d = some out := by
    cases d with
    | list ds => exact absurd rfl (no ds)
    | _ => exact h
  rcases push_some h with ⟨_, rfl⟩ | ⟨_, no, rfl⟩ | ⟨ps, props, key, rfl, mark, hk, _, rfl⟩
  · exact ⟨List.nodup_nil, List.forall_mem_nil _⟩
  · rw [elementKeys_other no]; exact ⟨List.nodup_nil, List.forall_mem_nil _⟩
  · have none_ : own L c.1 key = [] := by
      cases key with
      | none => rfl
      | some key => exact ite_eq_left (same key (congrArg some mark) hk)
    rw [none_, List.append_nil, List.nil_append, elementKeys_element (childrenOf_is hcs c hc).is.2.1]
    exact ⟨nodup_one _, fun k hk => List.mem_singleton.1 hk⟩

/-- spec 031 DEC-10: the same for `Children.toArray`. -/
theorem toArray_keys {children : Data} {list : List Data} (h : toArray L portal children = some (.list list)) (distinct : isDistinct L children = true) : KeysDiffer L list := by
  obtain ⟨⟨r, u⟩, hm, h⟩ := Option.map_eq_some_iff.1 h
  have nothing {r : Data} (e : Data.list [] = .list list) : KeysDiffer L list := by cases e; exact ⟨List.forall_mem_nil _, List.nodup_nil⟩
  cases r with
  | list ds =>
    cases h
    refine map_keys_one hm calls_self distinct (calls_each (calls_self (w := ())) fun index child hc _ _ _ call => ?_)
    cases call
    exact ⟨(counting_are children child (List.mem_of_getElem? hc)).1, fun _ _ h => h⟩
  | val v => exact nothing (r := .val v) h
  | object ps => exact nothing (r := .object ps) h
  | content ds => exact nothing (r := .content ds) h

end

end ReactDom.Children
