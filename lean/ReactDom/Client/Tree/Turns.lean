import ReactDom.Client.Tree.Visits

/-!
# A pass whose turns take something away

For `through_turns` one condition holds all the time. But when a commit goes through the fibers, a turn can take something away that only this turn needs, such as what has gone from a fiber. So here
each fiber has a condition of its own, which has to hold until its turn comes:

- **`I`** is what holds all the time, and says that the tree stands.
- **`Ok f`** is what the first turn of the fiber `f` needs. Each turn leaves it to the fibers whose first turn is still to come (`Left`).

`Turned` says what is wanted of one fiber. From that come:

- **`turns_from`** and **`turn_from`**: the pass is a list of turns. Nothing is wanted of the fibers that it doesn't come to.
- **`begun_from`**: it does the same as if it went through all fibers that the render has begun, and through no other ones.
-/

namespace ReactDom.Client.Tree

section
variable {W : Type} {I : Store W → Prop} {Ok : Nat → Store W → Prop}

/-- From `s` to `s'` these fibers have had their first turn. -/
structure Left (I : Store W → Prop) (Ok : Nat → Store W → Prop) (l : List Nat) (s s' : Store W) : Prop where
  now : I s'
  rest : ∀ f, f ∉ l → Ok f s → Ok f s'

theorem Left.trans {l l' : List Nat} {s s' s'' : Store W} (h : Left I Ok l s s') (h' : Left I Ok l' s' s'') : Left I Ok (l ++ l') s s'' :=
  ⟨h'.now, fun f no ok => by rw [List.mem_append, not_or] at no; exact h'.rest f no.2 (h.rest f no.1 ok)⟩
theorem Left.mono {l l' : List Nat} {s s' : Store W} (h : Left I Ok l s s') (sub : ∀ f ∈ l, f ∈ l') : Left I Ok l' s s' := ⟨h.now, fun f no => h.rest f fun m => no (sub f m)⟩

/-- From `s` on, `x` does the same as `y`, and these fibers have their first turn in it. -/
def Passes (I : Store W → Prop) (Ok : Nat → Store W → Prop) (l : List Nat) (s : Store W) (x y : React W Unit) : Prop :=
  x.run.run s = y.run.run s ∧ ∀ r s', y.run.run s = some (r, s') → Left I Ok l s s'

theorem Passes.then {l l' : List Nat} {s : Store W} {x y x' y' : React W Unit} (h : Passes I Ok l s x y) (h' : ∀ s', Left I Ok l s s' → y.run.run s = some (.ok (), s') → Passes I Ok l' s' x' y') :
    Passes I Ok (l ++ l') s (do x; x') (do y; y') := by
  unfold Passes
  rw [run_bind, run_bind, h.1]
  have post := h.2
  cases e : y.run.run s with
  | none => exact ⟨rfl, fun _ _ h => nomatch h⟩
  | some p =>
    obtain ⟨a | a, s₁⟩ := p
    · exact ⟨rfl, fun r s' h => by cases h; exact (post _ _ e).mono fun _ h => List.mem_append_left _ h⟩
    · obtain ⟨same, post'⟩ := h' s₁ (post _ _ e) e
      exact ⟨same, fun r s' h => (post _ _ e).trans (post' r s' h)⟩

theorem Passes.self {l : List Nat} {s : Store W} {y : React W Unit} (h : ∀ r s', y.run.run s = some (r, s') → Left I Ok l s s') : Passes I Ok l s y y := ⟨rfl, h⟩

/-- What a turn has to do, and what the pass has to do at the fiber `f` from a state on. `x` is what goes through the fibers in `f`, and leaves `I` as it is behind the first turn of `f`. -/
structure Turned (I : Store W → Prop) (Ok : Nat → Store W → Prop) (on : Nat → React W Unit → React W Unit) (into out : Nat → React W Unit) (deep : Nat → Bool) (f : Nat) : Prop where
  first : ∀ s, I s → Ok f s → ∀ e s', (into f).run.run s = some (e, s') → Left I Ok [f] s s'
  last : ∀ s, I s → ∀ e s', (out f).run.run s = some (e, s') → Left I Ok [] s s'
  is : ∀ s, I s → Ok f s → ∀ x : React W Unit, (deep f = true → ∀ t, (into f).run.run s = some (.ok (), t) → ∀ e t', x.run.run t = some (e, t') → I t') →
    (on f x).run.run s = (around (into f) (out f) (deep f) x).run.run s

variable {on : Nat → React W Unit → React W Unit} {into out : Nat → React W Unit} {deep : Nat → Bool}

/-- One fiber with all that is in it, when the row in it is done like that -/
theorem Turned.node {f : Nat} (turned : Turned I Ok on into out deep f) {inside : Row} {s : Store W} {w : FiberNode} (hw : s.fibers[f]? = some w) (child : w.child = inside.first) (i : I s)
    (ok : Ok f s) {room : Nat} (below : ∀ s₁, Left I Ok [f] s s₁ → deep f = true →
      Passes I Ok (inside.down deep).all s₁ (through.siblings on room inside.first) ((inside.down deep).turns.forM (Turn.act into out))) :
    Passes I Ok ((Row.node f inside .nil).down deep).all s (through on (room + 1) f) (((Row.node f inside .nil).down deep).turns.forM (Turn.act into out)) := by
  have first := Passes.self (turned.first s i ok)
  have below : ∀ s₁, Left I Ok [f] s s₁ → Passes I Ok (if deep f then inside.down deep else .nil).all s₁ (if deep f then through.siblings on room inside.first else return)
      ((if deep f then inside.down deep else .nil).turns.forM (Turn.act into out)) := by
    intro s₁ l₁
    cases hd : deep f with
    | false => exact ⟨rfl, fun _ _ h => by cases h; exact ⟨l₁.now, fun _ _ h => h⟩⟩
    | true => exact below s₁ l₁ hd
  have all := first.then fun s₁ l₁ _ => (below s₁ l₁).then fun s₂ l₂ _ => .self (turned.last s₂ l₂.now)
  have y : ((Row.node f inside .nil).down deep).turns.forM (Turn.act into out) =
      (do into f; (do (if deep f then inside.down deep else .nil).turns.forM (Turn.act into out); out f)) := by
    simp only [Row.down, Row.turns, forM_cons, forM_append, Turn.act]
    exact bind_congr fun _ => bind_congr fun _ => bind_pure _
  rw [y]
  refine ⟨?_, fun e s' h => (all.2 e s' h).mono fun g m => by simpa [Row.down, Row.all, or_comm] using m⟩
  have same : (through on (room + 1) f).run.run s = (around (into f) (out f) (deep f) (through.siblings on room inside.first)).run.run s := by
    rw [through, run_bind, run_read hw]
    simp only [child]
    refine turned.is s i ok _ fun hd t ht e t' ht' => ?_
    obtain ⟨same, post⟩ := below t (first.2 _ _ ht)
    simp only [hd, ite_true] at same post
    exact (post e t' (same.symm.trans ht')).now
  refine same.trans ?_
  unfold around
  have := all.1
  cases hd : deep f <;> simp only [hd, Bool.false_eq_true, ite_false, ite_true, pure_bind] at this ⊢ <;> exact this

/-- **The turns of such a pass, one after the other.** -/
theorem turns_from : ∀ {r : Row}, (∀ s, I s → Stands s.fibers r) → (r.down deep).all.Nodup → (∀ f ∈ (r.down deep).all, Turned I Ok on into out deep f) →
    ∀ {s : Store W} {room : Nat}, I s → (∀ f ∈ (r.down deep).all, Ok f s) → 2 * r.all.length ≤ room →
      Passes I Ok (r.down deep).all s (through.siblings on room r.first) ((r.down deep).turns.forM (Turn.act into out))
  | .nil, _, _, _, s, room, i, _, _ => by
    rw [Row.first, through.siblings]
    exact ⟨rfl, fun _ _ h => by cases h; exact ⟨i, fun _ _ h => h⟩⟩
  | .node f inside behind, stands, nodup, turned, s, room, i, ok, enough => by
    have size : (Row.node f inside behind).all.length = inside.all.length + behind.all.length + 1 := by simp [Row.all]
    rw [size] at enough
    obtain ⟨room, rfl⟩ : ∃ k, room = k + 2 := ⟨room - 2, by omega⟩
    obtain ⟨⟨w, hw, child, -⟩, -, -⟩ := stands s i
    have here : f ∈ ((Row.node f inside behind).down deep).all := List.mem_cons_self
    have inl : deep f = true → ∀ g ∈ (inside.down deep).all, g ∈ ((Row.node f inside behind).down deep).all := fun hd g h => by
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_); rw [hd]; exact h
    have inr : ∀ g ∈ (behind.down deep).all, g ∈ ((Row.node f inside behind).down deep).all := fun g h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 (show (f :: ((if deep f then inside.down deep else .nil).all ++ (behind.down deep).all)).Nodup from nodup)
    obtain ⟨n₁, n₂, apart⟩ := List.nodup_append.1 nodup
    have node := (turned f here).node hw child i (ok f here) (room := room) fun s₁ l₁ hd => by
      simp only [hd, ite_true] at n₁ new
      exact turns_from (r := inside) (fun s i => (stands s i).2.1) n₁ (fun g h => turned g (inl hd g h)) l₁.now
        (fun g h => l₁.rest g (by rw [List.mem_singleton]; rintro rfl; exact new (List.mem_append_left _ h)) (ok g (inl hd g h))) (by omega)
    have rest := node.then (l' := (behind.down deep).all) (x' := do through.siblings on (room + 1) (← read f).sibling) (y' := (behind.down deep).turns.forM (Turn.act into out)) fun s₁ l₁ _ => by
      obtain ⟨⟨w, hw, -, sibling⟩, -, -⟩ := stands s₁ l₁.now
      obtain ⟨same, post⟩ := turns_from (r := behind) (fun s i => (stands s i).2.2) n₂ (fun g h => turned g (inr g h)) (room := room + 1) l₁.now (fun g h => l₁.rest g (fun m => by
          rcases List.mem_cons.1 m with rfl | m
          · exact new (List.mem_append_right _ h)
          · exact apart g ((List.mem_append.1 m).resolve_right nofun) g h rfl) (ok g (inr g h))) (by omega)
      refine ⟨?_, post⟩
      rw [run_bind, run_read hw]
      simp only [sibling]
      exact same
    have y : ((Row.node f inside behind).down deep).turns.forM (Turn.act into out) =
        (do ((Row.node f inside .nil).down deep).turns.forM (Turn.act into out); (behind.down deep).turns.forM (Turn.act into out)) := by
      rw [← forM_append]; simp [Row.down, Row.turns]
    rw [y]
    refine ⟨?_, fun e s' h => (rest.2 e s' h).mono fun g m => by simpa [Row.down, Row.all] using m⟩
    rw [Row.first, through.siblings]
    exact rest.1

/-- The same for one fiber with all that is in it -/
theorem turn_from {f : Nat} {inside : Row} (stands : ∀ s, I s → Stands s.fibers (.node f inside .nil)) (nodup : ((Row.node f inside .nil).down deep).all.Nodup)
    (turned : ∀ g ∈ ((Row.node f inside .nil).down deep).all, Turned I Ok on into out deep g) {s : Store W} (i : I s) (ok : ∀ g ∈ ((Row.node f inside .nil).down deep).all, Ok g s) {room : Nat}
    (enough : 2 * inside.all.length < room) :
    Passes I Ok ((Row.node f inside .nil).down deep).all s (through on room f) (((Row.node f inside .nil).down deep).turns.forM (Turn.act into out)) := by
  obtain ⟨room, rfl⟩ : ∃ k, room = k + 1 := ⟨room - 1, by omega⟩
  obtain ⟨⟨w, hw, child, -⟩, -, -⟩ := stands s i
  have inl : deep f = true → ∀ g ∈ (inside.down deep).all, g ∈ ((Row.node f inside .nil).down deep).all := fun hd g h => by
    refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_); rw [hd]; exact h
  obtain ⟨new, nodup⟩ := List.nodup_cons.1 (show (f :: ((if deep f then inside.down deep else .nil).all ++ [])).Nodup from nodup)
  refine (turned f List.mem_cons_self).node hw child i (ok f List.mem_cons_self) fun s₁ l₁ hd => ?_
  simp only [hd, ite_true, List.append_nil] at new nodup
  exact turns_from (fun s i => (stands s i).2.1) nodup (fun g h => turned g (inl hd g h)) l₁.now
    (fun g h => l₁.rest g (by rw [List.mem_singleton]; rintro rfl; exact new h) (ok g (inl hd g h))) (by omega)

/-! ## All fibers that the render has begun -/

theorem idle_turns {l : List Turn} (idle : ∀ u ∈ l, ∀ s, I s → (u.act into out).run.run s = some (.ok (), s)) {s : Store W} (i : I s) : (l.forM (Turn.act into out)).run.run s = some (.ok (), s) := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [forM_cons, run_bind, idle u List.mem_cons_self s i]; exact ih fun v hv => idle v (List.mem_cons_of_mem _ hv)

theorem turns_mem {r : Row} {u : Turn} (h : u ∈ r.turns) : ∃ f ∈ r.all, u = .into f ∨ u = .out f := by
  induction r with
  | nil => cases h
  | node g inside behind ih₁ ih₂ =>
    simp only [Row.turns, List.mem_cons, List.mem_append] at h
    have sub₁ : ∀ f ∈ inside.all, f ∈ (Row.node g inside behind).all := fun f h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have sub₂ : ∀ f ∈ behind.all, f ∈ (Row.node g inside behind).all := fun f h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    rcases h with h | h | h | h
    · exact ⟨g, List.mem_cons_self, .inl h⟩
    · obtain ⟨f, hf, is⟩ := ih₁ h; exact ⟨f, sub₁ f hf, is⟩
    · exact ⟨g, List.mem_cons_self, .inr h⟩
    · obtain ⟨f, hf, is⟩ := ih₂ h; exact ⟨f, sub₂ f hf, is⟩

/-- **These turns do the same as those of all fibers that the render has begun**, when nothing happens at a fiber without the flags of the phase. -/
theorem begun_from {fs : Array FiberNode} {mask : Nat} (all : mask &&& allFlags = mask) (no : mask &&& staticFlags = 0) : ∀ {t : Work}, Marked fs t → (t.row.down (goesIn fs mask)).all.Nodup →
    (∀ f ∈ (t.row.down (goesIn fs mask)).all, (∀ s, I s → Ok f s → ∀ e s', (into f).run.run s = some (e, s') → Left I Ok [f] s s') ∧
      ∀ s, I s → ∀ e s', (out f).run.run s = some (e, s') → Left I Ok [] s s') →
    (∀ f ∈ t.done, hasFlag fs mask f = false → ∀ s, I s → (into f).run.run s = some (.ok (), s) ∧ (out f).run.run s = some (.ok (), s)) →
    ∀ {s : Store W}, I s → (∀ f ∈ (t.row.down (goesIn fs mask)).all, Ok f s) →
      Passes I Ok (t.row.down (goesIn fs mask)).all s (t.begun.turns.forM (Turn.act into out)) ((t.row.down (goesIn fs mask)).turns.forM (Turn.act into out))
  | .nil, _, _, _, _, s, i, _ => ⟨rfl, fun _ _ h => by cases h; exact ⟨i, fun _ _ h => h⟩⟩
  | .skipped g inside behind, ⟨⟨w, hw, _, static⟩, m⟩, nodup, turned, idle, s, i, ok => by
    have dont : goesIn fs mask g = false := by rw [goesIn_is hw, static mask no]
    simp only [Work.row, Row.down, dont, Bool.false_eq_true, ite_false, Row.all, List.nil_append, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at nodup turned ok
    simp only [Work.row, Row.down, dont, Bool.false_eq_true, ite_false, Work.begun, Row.turns, List.nil_append, forM_cons, Row.all, Turn.act]
    refine (Passes.self (turned.1.1 s i ok.1)).then fun s₁ l₁ _ => (Passes.self (turned.1.2 s₁ l₁.now)).then (l := []) fun s₂ l₂ _ => ?_
    exact begun_from all no m nodup.2 turned.2 (fun f hf => idle f (List.mem_cons_of_mem _ hf)) l₂.now fun f hf =>
      l₂.rest f nofun (l₁.rest f (by rw [List.mem_singleton]; rintro rfl; exact nodup.1 hf) (ok.2 f hf))
  | .through g gone lost inside behind, ⟨⟨w, hw, _, flags⟩, _, m₁, m₂⟩, nodup, turned, idle, s, i, ok => by
    have inl : ∀ f ∈ inside.done, f ∈ (Work.through g gone lost inside behind).done := fun f h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have inr : ∀ f ∈ behind.done, f ∈ (Work.through g gone lost inside behind).done := fun f h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    simp only [Work.row, Row.down, Row.all, List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or, forall_eq_or_imp] at nodup turned ok
    obtain ⟨⟨new₁, new₂⟩, n₁, n₂, apart⟩ := nodup
    have inner : ∀ s₁, I s₁ → (∀ f ∈ (if goesIn fs mask g then inside.row.down (goesIn fs mask) else .nil).all, Ok f s₁) →
        Passes I Ok (if goesIn fs mask g then inside.row.down (goesIn fs mask) else .nil).all s₁ (inside.begun.turns.forM (Turn.act into out))
          ((if goesIn fs mask g then inside.row.down (goesIn fs mask) else .nil).turns.forM (Turn.act into out)) := by
      intro s₁ i₁ ok₁
      cases hd : goesIn fs mask g with
      | true =>
        simp only [hd, ite_true] at n₁ turned ok₁ ⊢
        exact begun_from all no m₁ n₁ (fun f hf => turned.2 f (.inl hf)) (fun f hf => idle f (inl f hf)) i₁ ok₁
      | false =>
        refine ⟨idle_turns (fun u hu s i => ?_) i₁, fun _ _ h => by cases h; exact ⟨i₁, fun _ _ h => h⟩⟩
        obtain ⟨f, hf, is⟩ := turns_mem hu
        rw [begun_all] at hf
        have idle := idle f (inl f hf) (Bool.eq_false_iff.2 fun h => by
          rw [goesIn_is hw, flags mask, all, flagged_up all m₁ f hf h] at hd; cases hd) s i
        rcases is with rfl | rfl
        · exact idle.1
        · exact idle.2
    simp only [Work.row, Row.down, Work.begun, Row.turns, forM_cons, forM_append, Row.all, Turn.act]
    refine (Passes.self (turned.1.1 s i ok.1)).then fun s₁ l₁ _ => ?_
    refine (inner s₁ l₁.now fun f hf => l₁.rest f (by rw [List.mem_singleton]; rintro rfl; exact new₁ hf) (ok.2 f (.inl hf))).then fun s₂ l₂ _ => ?_
    refine (Passes.self (turned.1.2 s₂ l₂.now)).then (l := []) fun s₃ l₃ _ => ?_
    exact begun_from all no m₂ n₂ (fun f hf => turned.2 f (.inr hf)) (fun f hf => idle f (inr f hf)) l₃.now fun f hf =>
      l₃.rest f nofun (l₂.rest f (fun m => apart f m f hf rfl) (l₁.rest f (by rw [List.mem_singleton]; rintro rfl; exact new₂ hf) (ok.2 f (.inr hf))))

end

end ReactDom.Client.Tree
