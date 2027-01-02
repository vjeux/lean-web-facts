import Facts.Looking
import Facts.Pages.ForInNext

/-!
# The iterator of a `for-in` loop

`for (k in o)` asks EnumerateObjectProperties for an iterator (§14.7.5.9). It's a new object, and has the keys of `o` and of every object above it to come (spec 025 FR5).
-/

namespace Facts.Walking

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties EcmaEngine.ShortcutCorrect.Arguments Facts.Own Facts.Setting Facts.Making
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_record eval_prim evalAll_two evalAll_cons eval_var test_is test_not evalArgs_one test_and)

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ₂ σ' τ : M.Store} {K : List (Frame M.toSorts) → Prop} {Q : Value M → M.Store → Prop}

/-- The slots that the iterator has more than another object. -/
def more : List Name := [n%"Object", n%"ObjectWasVisited", n%"VisitedKeys", n%"RemainingKeys", n%"Ahead", n%"Behind"]

theorem Object.write {o : Ref} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : Object σ τ o fs ps) (w : Write M) (there : M.kind τ w.at_ ≠ none) (ne : o ≠ w.at_) : Object σ (w.to τ) o fs ps :=
  ⟨h.new, ((w.contents there o).trans (ite_eq_right ne)).trans h.has⟩

/-- The iterator `w` of a loop that begins with the object `o` in the store `σ`, and `os` above it: it gives `ks`, its own cells are new, and everything else that it knows is new, too, or one of these objects. Its
prototype, where a script finds its `next`, is `proto`. -/
structure Begins (σ τ : M.Store) (w : Walk M) (o : Ref) (os : List Ref) (proto : Value M) (ks : List (Value M)) : Prop where
  adds : Adds σ τ
  gives : ToCome τ w ks
  own : ∀ r ∈ w.own, M.contents σ r = .none M.toSorts
  cells : ∀ r ∈ w.cells, M.contents σ r = .none M.toSorts ∨ r ∈ o :: os
  proto : w.proto = proto

/-- So `next` finds the prototype of its results as it was. -/
theorem Begins.returns {w : Walk M} {o : Ref} {os : List Ref} {proto object : Value M} {ks : List (Value M)} (h : Begins σ τ w o os proto ks) (is : IsIntrinsic σ cx n%"Object.prototype" object) : Returns τ cx w.own object := by
  obtain ⟨c, others, realm, rs, e, h₁, h₂, h₃, ht⟩ := is
  have out {r : Ref} {f : Name} {v : Value M} (hr : M.field σ r f = v) (hv : v ≠ .absent) : r ∉ w.own := fun m => there_of_field (f := f) (by rw [hr]; exact hv) (h.own r m)
  have k := h.adds.keeps
  exact ⟨c, others, realm, rs, e, out h₁ nofun, out h₂ nofun, out h₃ (not_absent ht), k.field h₁ nofun, k.field h₂ nofun, k.field h₃ (not_absent ht), ht⟩

/-- An iterator has no property itself, and its prototype is always the same one. -/
theorem ToCome.object {w : Walk M} {ks : List (Value M)} (h : ToCome σ w ks) (k : Key M.toSorts) : M.prop σ w.it k = none ∧ (isThere w.proto = true → M.field σ w.it n%"Prototype" = w.proto) ∧
    ∀ m ∈ [n%"Get", n%"GetOwnProperty", n%"GetPrototypeOf"], hasOrdinary σ w.it m = true := by
  have of {o : Value M} {was : Bool} {visited remaining : List (Value M)} {ahead behind : List (Seen M)} (h : Stands σ w o was visited remaining ahead behind) : M.prop σ w.it k = none ∧
      (isThere w.proto = true → M.field σ w.it n%"Prototype" = w.proto) ∧ ∀ m ∈ [n%"Get", n%"GetOwnProperty", n%"GetPrototypeOf"], hasOrdinary σ w.it m = true := by
    refine ⟨prop_objectOf h.object k, fun _ => h.slot _, fun m hm => ?_⟩
    unfold hasOrdinary
    rw [h.slot m]
    rcases List.mem_cons.1 hm with rfl | hm
    · rfl
    rcases List.mem_cons.1 hm with rfl | hm
    · rfl
    · cases List.mem_singleton.1 hm; rfl
  rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ <;> exact of h

/-- spec 025 FR5: **`iterator.next` is the `next` of its prototype**, whatever is there. -/
theorem ToCome.method {w : Walk M} {ks : List (Value M)} (h : ToCome σ w ks) (there : isThere w.proto = true) (k : Key M.toSorts) (fuel : Nat) : Looking.found σ k (fuel + 1) (.obj w.it) = Looking.found σ k fuel w.proto := by
  obtain ⟨prop, proto, methods⟩ := h.object k
  conv => lhs; unfold Looking.found
  rw [methods _ (.head _), methods _ (.tail _ (.head _)), methods _ (.tail _ (.tail _ (.head _))), prop, proto there]; rfl

/-- What is there isn't what is new. -/
theorem apart_of {r s : Ref} (there : There σ r) (new : M.contents σ s = .none M.toSorts) : r ≠ s := fun e => there (by rw [e]; exact new)

theorem created_more {el : Ref} {proto : Value M} (there : isThere proto = true) : created more el proto = [(n%"Prototype", proto), (n%"Extensible", .bool true), (n%"Object", .undefined), (n%"ObjectWasVisited", .undefined),
    (n%"VisitedKeys", .undefined), (n%"RemainingKeys", .undefined), (n%"Ahead", .undefined), (n%"Behind", .undefined), (n%"PrivateElements", .list el)] := by cases proto <;> first | rfl | cases there

/-- An object and a new List beside it. -/
theorem eval_beside {E : Env M} {L : Locals M} {x : Nat} {o r : Ref} (hx : local? L x = .obj o) (made : Prim.newList ([] : List (Value M)) σ = .ok (.list r) τ) : evalAll E L [.var x, .list []] σ = .ok [.obj o, .list r] τ := by
  show andThen (evalAll E L [.list []]) (readLocal (local? L x) σ) = _
  rw [hx]
  show prependTo (.obj o) (andThen (.ok []) (makeList (.ok [] σ))) = _
  rw [show makeList (.ok ([] : List (Value M)) σ) = .ok (.list r) τ from made]; rfl

section
variable (has : HasWalking P)
include has

/-- spec 025 FR5: **CreateForInIterator makes an iterator that has the keys of these objects to come,** in this order, each object's array indices by size and then its other Strings. `o :: os` is the object and everything
above it. What the iterator knows is new, but for the objects themselves. -/
theorem iterator_made {o : Ref} {os : List Ref} {proto : Value M} (all : ∀ x ∈ o :: os, IsLoopable σ x) (linked : Linked σ (o :: os)) (intrinsic : IsIntrinsic σ cx n%"ForInIteratorPrototype" proto) :
    EndsIn P H cx ag σ n%"CreateForInIterator" [.obj o] fun v τ => ∃ w : Walk M, v = .obj w.it ∧ Begins σ τ w o os proto (coming [] ((o :: os).flatMap (keysOf σ))) := by
  have at_ := has.fetch (a := n%"CreateForInIterator") (by decide)
  obtain ⟨r₀, σ₀, h₀, a₀, m₀⟩ := newList_mine σ (more.map (Val.enum (S := M.toSorts)))
  refine ⟨_, has.steps n%"CreateForInIterator" (by decide), rfl, rfl, .makes (at_ 0) (σ₁ := σ₀) (vs := [proto, .list r₀]) (vs' := [proto, .list r₀]) (fun E hE => ?_) (fun q hq => ?_)
    (create (σ := σ₀) has.making (fs := more) (not_absent intrinsic.is_there) (.inr ⟨r₀, rfl, m₀.there, m₀.elems⟩) rfl rfl (fun _ => rfl) fun _ => rfl) fun x σ₁ ⟨a₁, it, el, e, mel, is₁⟩ => ?_⟩
  · refine evalArgs_one (intrinsic.eval hE) ?_
    refine evalArgs_one (v := .list r₀) (σ' := σ₀) ?_ rfl
    exact h₀
  · rw [has.making.def? (a := n%"OrdinaryObjectCreate") (by decide)] at hq; cases hq; rfl
  subst e
  rw [created_more intrinsic.is_there] at is₁
  have ob : There σ o := there_of_kind (all o (.head _)).there
  have b₁ : Adds σ σ₁ := a₀.trans a₁
  have it_new : M.contents σ it = .none M.toSorts := a₀.empty is₁.new
  -- [[Object]] and [[ObjectWasVisited]]
  have is₂ := is₁.put n%"Object" (.obj o)
  have b₂ := b₁.field it_new is₁.there n%"Object" (.obj o)
  have is₃ := is₂.put n%"ObjectWasVisited" (.bool false)
  have b₃ := b₂.field it_new is₂.there n%"ObjectWasVisited" (.bool false)
  refine .slot (at_ 1) (o := it) (v := .obj o) (fun E _ => rfl) (by rw [is₁.field]; rfl) (.slot (at_ 2) (o := it) (v := .bool false) (fun E _ => rfl) (by rw [is₂.field]; rfl) ?_)
  -- [[VisitedKeys]] and [[RemainingKeys]]
  obtain ⟨r₁, σ₄, h₄, a₄, m₄⟩ := newList_mine (M.setField (M.setField σ₁ it n%"Object" (.obj o)) it n%"ObjectWasVisited" (.bool false)) ([] : List (Value M))
  have is₄ := is₃.keeps a₄.keeps
  have ne₁ : it ≠ r₁ := apart_of (there_of_kind is₃.there) m₄.new
  have is₅ := is₄.put n%"VisitedKeys" (.list r₁)
  have b₅ := (b₃.trans a₄).field it_new is₄.there n%"VisitedKeys" (.list r₁)
  have v₅ := (m₄.before b₃).write (.field it n%"VisitedKeys" (.list r₁)) is₄.there ne₁.symm
  refine .slot (at_ 3) (o := it) (v := .list r₁) (σ' := σ₄) (fun E _ => eval_beside rfl h₄) (by rw [is₄.field]; rfl) ?_
  obtain ⟨r₂, σ₆, h₆, a₆, m₆⟩ := newList_mine (M.setField σ₄ it n%"VisitedKeys" (.list r₁)) ([] : List (Value M))
  have is₆ := is₅.keeps a₆.keeps
  have ne₂ : it ≠ r₂ := apart_of (there_of_kind is₅.there) m₆.new
  have ne₁₂ : r₁ ≠ r₂ := apart_of (there_of_kind v₅.there) m₆.new
  have is₇ := is₆.put n%"RemainingKeys" (.list r₂)
  have b₇ := (b₅.trans a₆).field it_new is₆.there n%"RemainingKeys" (.list r₂)
  have v₇ := (v₅.keeps a₆.keeps).write (.field it n%"RemainingKeys" (.list r₂)) is₆.there ne₁.symm
  have q₇ := (m₆.before b₅).write (.field it n%"RemainingKeys" (.list r₂)) is₆.there ne₂.symm
  refine .slot (at_ 4) (o := it) (v := .list r₂) (σ' := σ₆) (fun E _ => eval_beside rfl h₆) (by rw [is₆.field]; rfl) ?_
  -- the chain
  have there {x : Ref} (hx : x ∈ o :: os) : There σ x := there_of_kind (all x hx).there
  have all₇ : ∀ x ∈ o :: os, IsLoopable (M.setField σ₆ it n%"RemainingKeys" (.list r₂)) x := fun x hx => (all x hx).keeps b₇.keeps
  have linked₇ : Linked (M.setField σ₆ it n%"RemainingKeys" (.list r₂)) (o :: os) := linked.same fun x hx => b₇.keeps x (there hx)
  refine .gives (at_ 5) (vs := [.obj o]) (fun E _ => rfl) (chain_of has all₇ linked₇) fun x σ₈ ⟨a₈, l, xs, e, objects, keys, m₈, each⟩ => ?_
  subst e
  have b₈ := b₇.trans a₈
  have is₈ := is₇.keeps a₈.keeps
  have v₈ := v₇.keeps a₈.keeps
  have q₈ := q₇.keeps a₈.keeps
  have ne₃ : it ≠ l := apart_of (there_of_kind is₇.there) m₈.new
  have ne₁₃ : r₁ ≠ l := apart_of (there_of_kind v₇.there) m₈.new
  have ne₂₃ : r₂ ≠ l := apart_of (there_of_kind q₇.there) m₈.new
  have is₉ := is₈.put n%"Ahead" (.list l)
  have b₉ := b₈.field it_new is₈.there n%"Ahead" (.list l)
  have v₉ := v₈.write (.field it n%"Ahead" (.list l)) is₈.there ne₁.symm
  have q₉ := q₈.write (.field it n%"Ahead" (.list l)) is₈.there ne₂.symm
  have l₉ := (m₈.before b₇).write (.field it n%"Ahead" (.list l)) is₈.there ne₃.symm
  refine .slot (at_ 6) (o := it) (v := .list l) (fun E _ => rfl) (by rw [is₈.field]; rfl) ?_
  -- [[Behind]]
  obtain ⟨r₃, σ₁₀, h₁₀, a₁₀, m₁₀⟩ := newList_mine (M.setField σ₈ it n%"Ahead" (.list l)) ([] : List (Value M))
  have is₁₀ := is₉.keeps a₁₀.keeps
  have ne₄ : it ≠ r₃ := apart_of (there_of_kind is₉.there) m₁₀.new
  have ne₁₄ : r₁ ≠ r₃ := apart_of (there_of_kind v₉.there) m₁₀.new
  have ne₂₄ : r₂ ≠ r₃ := apart_of (there_of_kind q₉.there) m₁₀.new
  have ne₃₄ : l ≠ r₃ := apart_of (there_of_kind l₉.there) m₁₀.new
  have is₁₁ := is₁₀.put n%"Behind" (.list r₃)
  have b₁₁ := (b₉.trans a₁₀).field it_new is₁₀.there n%"Behind" (.list r₃)
  have v₁₁ := (v₉.keeps a₁₀.keeps).write (.field it n%"Behind" (.list r₃)) is₁₀.there ne₁.symm
  have q₁₁ := (q₉.keeps a₁₀.keeps).write (.field it n%"Behind" (.list r₃)) is₁₀.there ne₂.symm
  have l₁₁ := (l₉.keeps a₁₀.keeps).write (.field it n%"Behind" (.list r₃)) is₁₀.there ne₃.symm
  have c₁₁ := (m₁₀.before b₉).write (.field it n%"Behind" (.list r₃)) is₁₀.there ne₄.symm
  refine .slot (at_ 7) (o := it) (v := .list r₃) (σ' := σ₁₀) (fun E _ => eval_beside rfl h₁₀) (by rw [is₁₀.field]; rfl) (.ret (at_ 8) (fun E _ => rfl) ?_)
  -- the cells of the chain
  have mem {x : Seen M} (hx : x ∈ xs) : x.object ∈ o :: os := by rw [← objects]; exact List.mem_map_of_mem hx
  have outside {r : Ref} (new : M.contents σ r = .none M.toSorts) (was : There (M.setField σ₆ it n%"RemainingKeys" (.list r₂)) r) {x : Seen M} (hx : x ∈ xs) : r ∉ x.cells := by
    intro hr
    rcases List.mem_cons.1 hr with e | hr
    · exact there (mem hx) (by rw [← e]; exact new)
    · exact was ((each x hx).2.1 r hr)
  have it_outside {x : Seen M} (hx : x ∈ xs) := outside it_new (there_of_kind is₇.there) hx
  have each₉ : ∀ x ∈ xs, EntryAt (M.setField σ₈ it n%"Ahead" (.list l)) x := fun x hx =>
    (each x hx).1.since (rs := [it]) (.write (.field it n%"Ahead" (.list l)) (.head _) is₈.there) fun r hr m => it_outside hx (List.mem_singleton.1 m ▸ hr)
  have each₁₁ : ∀ x ∈ xs, EntryAt (M.setField σ₁₀ it n%"Behind" (.list r₃)) x := fun x hx =>
    ((each₉ x hx).keeps a₁₀.keeps).since (rs := [it]) (.write (.field it n%"Behind" (.list r₃)) (.head _) is₁₀.there) fun r hr m => it_outside hx (List.mem_singleton.1 m ▸ hr)
  let w : Walk M := ⟨it, r₁, r₂, l, r₃, proto, el, xs⟩
  have stands : Stands (M.setField σ₁₀ it n%"Behind" (.list r₃)) w (.obj o) false [] [] xs [] := by
    refine ⟨fun t ht => ?_, ⟨each₁₁, ?_⟩, ?_, fun r hr => ?_⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨is₁₁.has, nofun⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨v₁₁.has, nofun⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨q₁₁.has, nofun⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨l₁₁.has, nofun⟩
      · cases List.mem_singleton.1 ht; exact ⟨c₁₁.has, nofun⟩
    · show Linked _ (xs.map Seen.object)
      rw [objects]; exact linked.same fun x hx => b₁₁.keeps x (there hx)
    · show [it, r₁, r₂, l, r₃].Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨ne₁, ne₂, ne₃, ne₄⟩, ⟨ne₁₂, ne₁₃, ne₁₄⟩, ⟨ne₂₃, ne₂₄⟩, ne₃₄⟩
    · have ⟨x, hx, hc⟩ := List.mem_flatMap.1 hr
      intro m
      rcases List.mem_cons.1 m with e | m
      · exact it_outside hx ((show r = it from e) ▸ hc)
      rcases List.mem_cons.1 m with e | m
      · exact outside v₇.new (there_of_kind v₇.there) hx ((show r = r₁ from e) ▸ hc)
      rcases List.mem_cons.1 m with e | m
      · exact outside q₇.new (there_of_kind q₇.there) hx ((show r = r₂ from e) ▸ hc)
      rcases List.mem_cons.1 m with e | m
      · exact (each x hx).2.2 ((show r = l from e) ▸ hc)
      · exact (each₉ x hx).there _ hc (List.mem_singleton.1 m ▸ m₁₀.new)
  have keys_ : xs.flatMap Seen.keys = (o :: os).flatMap (keysOf σ) := by
    rw [List.flatMap_def, keys, List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left fun x hx => keysOf_same (b₇.keeps x (there hx)))
  have own : ∀ r ∈ w.own, M.contents σ r = .none M.toSorts := fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact it_new
    rcases List.mem_cons.1 hr with rfl | hr
    · exact v₁₁.new
    rcases List.mem_cons.1 hr with rfl | hr
    · exact q₁₁.new
    rcases List.mem_cons.1 hr with rfl | hr
    · exact l₁₁.new
    · cases List.mem_singleton.1 hr; exact c₁₁.new
  refine ⟨w, rfl, b₁₁, ?_, own, fun r hr => ?_, rfl⟩
  · cases xs with
    | nil => cases objects
    | cons x ahead =>
      have object : x.object = o := (List.cons.inj objects).1
      refine .inl ⟨x, [], ahead, [], by rw [object]; exact stands, rfl, ?_⟩
      show _ = coming [] (List.flatMap Seen.keys (x :: ahead))
      rw [keys_]
  · rcases List.mem_append.1 hr with hr | hr
    · exact .inl (own r hr)
    · obtain ⟨x, hx, hr⟩ := List.mem_flatMap.1 hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact .inr (mem hx)
      · exact .inl (b₇.empty ((each x hx).2.1 r hr))

/-- spec 025 FR5 (§14.7.5.9): **EnumerateObjectProperties returns an iterator that has the keys of `o` and of everything above it to come.** -/
theorem enumerated {o : Ref} {os : List Ref} {proto : Value M} (all : ∀ x ∈ o :: os, IsLoopable σ x) (linked : Linked σ (o :: os)) (intrinsic : IsIntrinsic σ cx n%"ForInIteratorPrototype" proto) :
    EndsIn P H cx ag σ n%"EnumerateObjectProperties" [.obj o] fun v τ => ∃ w : Walk M, v = .obj w.it ∧ Begins σ τ w o os proto (coming [] ((o :: os).flatMap (keysOf σ))) := by
  have at_ := has.fetch (a := n%"EnumerateObjectProperties") (by decide)
  refine ⟨_, has.steps n%"EnumerateObjectProperties" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.obj o]) (fun E _ => rfl) (iterator_made has all linked intrinsic) fun v σ₁ ⟨w, e, begins⟩ => ?_⟩
  subst e
  exact .ret (at_ 1) (fun E _ => rfl) ⟨w, rfl, begins⟩

end

end Facts.Walking
