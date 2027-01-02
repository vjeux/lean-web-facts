import Facts.Pages.ForInChain

/-!
# What an iterator of a `for-in` loop has

The iterator is an object with slots and four Lists: the keys that it gave, those that it still has of the object where it is, and the entries of the objects before it and after it. `Stands` says all of that in one
store, and that no object of the chain has changed since. Then `ToCome` says what it gives from there on: these keys, in this order, and then it's at the end (spec 025 FR5).
-/

namespace Facts.Walking

open Ecma Ecma.Machine EcmaEngine EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties EcmaEngine.ShortcutCorrect.Arguments Facts.Own Facts.Setting Facts.Making

variable {M : Model} {P : Machine.Program} {σ τ : M.Store}

/-! ## Which keys come -/

/-- The keys that a loop still gives, when it has given or passed `visited` and comes by `keys`: each that is enumerable, unless a key like it came before, enumerable or not. -/
def coming (visited : List (Value M)) : List (Value M × Bool) → List (Value M)
  | [] => []
  | (k, shown) :: keys => match isAmong k visited, shown with
    | true, _ => coming visited keys
    | false, true => k :: coming (visited ++ [k]) keys
    | false, false => coming (visited ++ [k]) keys

theorem coming_old {visited : List (Value M)} {k : Value M} {b : Bool} {keys : List (Value M × Bool)} (h : isAmong k visited = true) : coming visited ((k, b) :: keys) = coming visited keys := by
  conv => lhs; unfold coming
  rw [h]

theorem coming_shown {visited : List (Value M)} {k : Value M} {b : Bool} {keys : List (Value M × Bool)} (h : isAmong k visited = false) (hb : b = true) : coming visited ((k, b) :: keys) = k :: coming (visited ++ [k]) keys := by
  conv => lhs; unfold coming
  rw [h, hb]

theorem coming_hidden {visited : List (Value M)} {k : Value M} {b : Bool} {keys : List (Value M × Bool)} (h : isAmong k visited = false) (hb : b = false) : coming visited ((k, b) :: keys) = coming (visited ++ [k]) keys := by
  conv => lhs; unfold coming
  rw [h, hb]

/-- The keys of some objects, one object after the other. -/
def keysIn (xs : List (Seen M)) : List (Value M × Bool) := xs.flatMap Seen.keys

/-! ## Cells with just this in them -/

/-- At each of these addresses is this. -/
def Have (σ : M.Store) (ts : List (Ref × Contents M.toSorts)) : Prop := ∀ t ∈ ts, M.contents σ t.1 = t.2 ∧ t.2.kind ≠ none

theorem Have.same {ts : List (Ref × Contents M.toSorts)} (h : Have σ ts) (hs : ∀ t ∈ ts, M.contents τ t.1 = M.contents σ t.1) : Have τ ts := fun t ht => ⟨(hs t ht).trans (h t ht).1, (h t ht).2⟩

/-- One of them has something else in it. -/
theorem Have.change {as bs : List (Ref × Contents M.toSorts)} {r : Ref} {c : Contents M.toSorts} (h : Have σ (as ++ (r, c) :: bs)) (apart : ((as ++ (r, c) :: bs).map (·.1)).Nodup) (w : Write M) (at_ : w.at_ = r) :
    Have (w.to σ) (as ++ (r, w.after σ c) :: bs) := by
  have here := h (r, c) (List.mem_append_right _ (.head _))
  have kind : M.kind σ w.at_ ≠ none := by rw [at_]; exact fun e => here.2 (by rw [← here.1]; exact e)
  have after : (w.after σ c).kind ≠ none := by cases w <;> exact here.2
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at apart
  have other (t : Ref × Contents M.toSorts) (ht : t ∈ as ++ (r, c) :: bs) (ne : t.1 ≠ r) : M.contents (w.to σ) t.1 = t.2 ∧ t.2.kind ≠ none :=
    ⟨((w.contents kind t.1).trans (ite_eq_right (by rw [at_]; exact ne))).trans (h t ht).1, (h t ht).2⟩
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · exact other t (List.mem_append_left _ ht) (apart.2.2 t.1 (List.mem_map_of_mem ht) r (.head _))
  rcases List.mem_cons.1 ht with rfl | ht
  · exact ⟨((w.contents kind r).trans (ite_eq_left at_.symm)).trans (by rw [here.1]), after⟩
  · exact other t (List.mem_append_right _ (.tail _ ht)) fun e => apart.2.1.1 (e ▸ List.mem_map_of_mem ht)

/-! ## The iterator -/

/-- Where an iterator and its Lists are, its prototype, and the objects that it goes through, with what is known of them. None of this changes as it goes on. -/
structure Walk (M : Model) where
  it : Ref
  visitedAt : Ref
  remainingAt : Ref
  aheadAt : Ref
  behindAt : Ref
  proto : Value M
  elementsAt : Ref
  chain : List (Seen M)

/-- The cells that are its own. -/
def Walk.own (w : Walk M) : List Ref := [w.it, w.visitedAt, w.remainingAt, w.aheadAt, w.behindAt]

/-- All cells that it knows: its own, and those of the chain. -/
def Walk.cells (w : Walk M) : List Ref := w.own ++ w.chain.flatMap Seen.cells

/-- Its slots, when it's at the object `o`, and has or hasn't got its keys. -/
def Walk.slots (w : Walk M) (o : Value M) (was : Bool) : List (Name × Value M) := [(n%"Prototype", w.proto), (n%"Extensible", .bool true), (n%"Object", o), (n%"ObjectWasVisited", .bool was),
  (n%"VisitedKeys", .list w.visitedAt), (n%"RemainingKeys", .list w.remainingAt), (n%"Ahead", .list w.aheadAt), (n%"Behind", .list w.behindAt), (n%"PrivateElements", .list w.elementsAt)]

/-- What is in its own cells. -/
def Walk.has (w : Walk M) (o : Value M) (was : Bool) (visited remaining : List (Value M)) (ahead behind : List (Seen M)) : List (Ref × Contents M.toSorts) := [(w.it, objectOf (w.slots o was) []),
  (w.visitedAt, listOf visited), (w.remainingAt, listOf remaining), (w.aheadAt, listOf (ahead.map fun x => .record x.entry)), (w.behindAt, listOf (behind.map fun x => .record x.entry))]

/-- The objects of a chain are as their entries say, and each is the prototype of the one before it. -/
structure ChainAt (σ : M.Store) (xs : List (Seen M)) : Prop where
  each : ∀ x ∈ xs, EntryAt σ x
  linked : Linked σ (xs.map Seen.object)

theorem ChainAt.there {xs : List (Seen M)} (h : ChainAt σ xs) : ∀ r ∈ xs.flatMap Seen.cells, There σ r := fun r hr =>
  have ⟨x, hx, hr⟩ := List.mem_flatMap.1 hr
  (h.each x hx).there r hr

/-- So it is as long as these cells are as they were. -/
theorem ChainAt.same {xs : List (Seen M)} (h : ChainAt σ xs) (hs : ∀ r ∈ xs.flatMap Seen.cells, M.contents τ r = M.contents σ r) : ChainAt τ xs where
  each x hx := (h.each x hx).same fun r hr => hs r (List.mem_flatMap.2 ⟨x, hx, hr⟩)
  linked := h.linked.same fun o ho => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
    exact hs _ (List.mem_flatMap.2 ⟨x, hx, .head _⟩)

/-- The iterator `w` in a store: this is in its cells, and the chain is as it was when the loop began. -/
structure Stands (σ : M.Store) (w : Walk M) (o : Value M) (was : Bool) (visited remaining : List (Value M)) (ahead behind : List (Seen M)) : Prop where
  has : Have σ (w.has o was visited remaining ahead behind)
  chain : ChainAt σ w.chain
  apart : w.own.Nodup
  others : ∀ r ∈ w.chain.flatMap Seen.cells, r ∉ w.own

variable {w : Walk M} {o : Value M} {was : Bool} {visited remaining : List (Value M)} {ahead behind : List (Seen M)}

/-- Nobody has changed anything that it knows. -/
theorem Stands.same (h : Stands σ w o was visited remaining ahead behind) (hs : ∀ r ∈ w.cells, M.contents τ r = M.contents σ r) : Stands τ w o was visited remaining ahead behind where
  has := h.has.same fun t ht => hs t.1 (List.mem_append_left _ (by
    show t.1 ∈ (w.has o was visited remaining ahead behind).map (·.1)
    exact List.mem_map_of_mem ht))
  chain := h.chain.same fun r hr => hs r (List.mem_append_right _ hr)
  apart := h.apart
  others := h.others

theorem Stands.kind (h : Stands σ w o was visited remaining ahead behind) : ∀ r ∈ w.own, M.kind σ r ≠ none := fun r hr => by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (show r ∈ (w.has o was visited remaining ahead behind).map (·.1) from hr)
  exact fun e => (h.has t ht).2 (by rw [← (h.has t ht).1]; exact e)

theorem Stands.there (h : Stands σ w o was visited remaining ahead behind) : ∀ r ∈ w.cells, There σ r := fun r hr => (List.mem_append.1 hr).elim (fun hr => there_of_kind (h.kind r hr)) (h.chain.there r)

theorem Stands.adds (h : Stands σ w o was visited remaining ahead behind) (adds : Adds σ τ) : Stands τ w o was visited remaining ahead behind := h.same fun r hr => adds.keeps r (h.there r hr)

theorem Stands.object (h : Stands σ w o was visited remaining ahead behind) : M.contents σ w.it = objectOf (w.slots o was) [] := (h.has (w.it, _) (.head _)).1

theorem Stands.slot (h : Stands σ w o was visited remaining ahead behind) (f : Name) : M.field σ w.it f = (find? f (w.slots o was)).getD .absent := field_objectOf h.object f

theorem Stands.visited_has (h : Stands σ w o was visited remaining ahead behind) : M.contents σ w.visitedAt = listOf visited := (h.has (w.visitedAt, _) (.tail _ (.head _))).1
theorem Stands.remaining_has (h : Stands σ w o was visited remaining ahead behind) : M.contents σ w.remainingAt = listOf remaining := (h.has (w.remainingAt, _) (.tail _ (.tail _ (.head _)))).1
theorem Stands.ahead_has (h : Stands σ w o was visited remaining ahead behind) : M.contents σ w.aheadAt = listOf (ahead.map fun x => .record x.entry) := (h.has (w.aheadAt, _) (.tail _ (.tail _ (.tail _ (.head _))))).1
theorem Stands.behind_has (h : Stands σ w o was visited remaining ahead behind) : M.contents σ w.behindAt = listOf (behind.map fun x => .record x.entry) :=
  (h.has (w.behindAt, _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).1

/-- A change of one of its own cells leaves the chain as it is. -/
theorem Stands.chained (h : Stands σ w o was visited remaining ahead behind) (c : Write M) (mem : c.at_ ∈ w.own) : ChainAt (c.to σ) w.chain :=
  h.chain.same fun r hr => Since.write c mem (h.kind _ mem) r (h.chain.there r hr) (h.others r hr)

theorem Stands.visit (h : Stands σ w o was visited remaining ahead behind) (v : Value M) : Stands (M.push σ w.visitedAt v) w o was (visited ++ [v]) remaining ahead behind :=
  ⟨h.has.change (as := [_]) h.apart (.push w.visitedAt v) rfl, h.chained (.push w.visitedAt v) (.tail _ (.head _)), h.apart, h.others⟩

theorem Stands.remember (h : Stands σ w o was visited remaining ahead behind) (v : Value M) : Stands (M.push σ w.remainingAt v) w o was visited (remaining ++ [v]) ahead behind :=
  ⟨h.has.change (as := [_, _]) h.apart (.push w.remainingAt v) rfl, h.chained (.push w.remainingAt v) (.tail _ (.tail _ (.head _))), h.apart, h.others⟩

theorem Stands.pass {v : Value M} (h : Stands σ w o was visited (v :: remaining) ahead behind) : Stands (M.removeFirst σ w.remainingAt) w o was visited remaining ahead behind :=
  ⟨h.has.change (as := [_, _]) h.apart (.shift w.remainingAt) rfl, h.chained (.shift w.remainingAt) (.tail _ (.tail _ (.head _))), h.apart, h.others⟩

theorem Stands.leave {x : Seen M} (h : Stands σ w o was visited remaining (x :: ahead) behind) : Stands (M.removeFirst σ w.aheadAt) w o was visited remaining ahead behind :=
  ⟨h.has.change (as := [_, _, _]) h.apart (.shift w.aheadAt) rfl, h.chained (.shift w.aheadAt) (.tail _ (.tail _ (.tail _ (.head _)))), h.apart, h.others⟩

theorem Stands.reach (h : Stands σ w o was visited remaining ahead behind) (x : Seen M) : Stands (M.push σ w.behindAt (.record x.entry)) w o was visited remaining ahead (behind ++ [x]) where
  has := by
    have := h.has.change (as := [_, _, _, _]) h.apart (.push w.behindAt (.record x.entry)) rfl
    unfold Walk.has; rw [List.map_append]; exact this
  chain := h.chained (.push w.behindAt (.record x.entry)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  apart := h.apart
  others := h.others

theorem Stands.was_visited (h : Stands σ w o was visited remaining ahead behind) (b : Bool) : Stands (M.setField σ w.it n%"ObjectWasVisited" (.bool b)) w o b visited remaining ahead behind :=
  ⟨h.has.change (as := []) h.apart (.field w.it n%"ObjectWasVisited" (.bool b)) rfl, h.chained (.field w.it n%"ObjectWasVisited" (.bool b)) (.head _), h.apart, h.others⟩

theorem Stands.move {o' : Value M} (h : Stands σ w o was visited remaining ahead behind) (there : isThere o' = true) : Stands (M.setField σ w.it n%"Object" o') w o' was visited remaining ahead behind := by
  refine ⟨?_, h.chained (.field w.it n%"Object" o') (.head _), h.apart, h.others⟩
  have := h.has.change (as := []) h.apart (.field w.it n%"Object" o') rfl
  have slots : setIn n%"Object" o' (w.slots o was) = w.slots o' was := by cases o' <;> first | rfl | cases there
  rw [show (Write.field w.it n%"Object" o').after σ (objectOf (w.slots o was) []) = objectOf (w.slots o' was) [] from congrArg (fun fs => objectOf fs []) slots] at this
  exact this

/-! ## What it gives -/

/-- spec 025 FR5: **the iterator `w` gives the keys `ks`, in this order, and then it's at the end.** It can be before the first object, in the middle of one, or at the end. -/
def ToCome (σ : M.Store) (w : Walk M) (ks : List (Value M)) : Prop :=
  (∃ x visited ahead behind, Stands σ w (.obj x.object) false visited [] (x :: ahead) behind ∧ w.chain = behind ++ x :: ahead ∧ ks = coming visited (keysIn (x :: ahead))) ∨
  (∃ x visited ahead behind rest, Stands σ w (.obj x.object) true visited (rest.map (·.1)) ahead (behind ++ [x]) ∧ w.chain = behind ++ x :: ahead ∧ (∃ gone, x.keys = gone ++ rest) ∧
    ks = coming visited (rest ++ keysIn ahead))

/-- spec 025 FR5: **it gives the same keys whatever a program does in between, as long as the cells that it knows are as they were:** its own, and the objects that it goes through. -/
theorem ToCome.same {ks : List (Value M)} (h : ToCome σ w ks) (hs : ∀ r ∈ w.cells, M.contents τ r = M.contents σ r) : ToCome τ w ks := by
  rcases h with ⟨x, visited, ahead, behind, h, rest⟩ | ⟨x, visited, ahead, behind, left, h, rest⟩
  · exact .inl ⟨x, visited, ahead, behind, h.same hs, rest⟩
  · exact .inr ⟨x, visited, ahead, behind, left, h.same hs, rest⟩

/-- All of these cells are there. -/
theorem ToCome.there {ks : List (Value M)} (h : ToCome σ w ks) : ∀ r ∈ w.cells, There σ r := by
  rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ <;> exact h.there

end Facts.Walking
