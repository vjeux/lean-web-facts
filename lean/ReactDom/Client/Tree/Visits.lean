import ReactDom.Client.Tree.Built
import ReactDom.Client.Tree.Passes

/-!
# A commit forgets no fiber that has something to do

A render writes the flags of each fiber down in the one around it, so that the commit finds its way (`Marked` in `Built.lean`). Here is what that gives for a phase of the commit that looks for the
flags in `mask`:

- **`flagged_down`**: whoever has one of them and was begun in this render has a turn.
- **`down_done`**: a phase comes to no fiber that the render hasn't begun. What it has skipped can still have the flags of a render long ago.
- **`down_begun`**: so a phase does the same as if it went through all fibers that the render has begun (`Work.begun`), and through no other ones. It doesn't have to do that: where nothing is to be
  done it doesn't go in, and what it would do there is nothing. Nothing is said here of who looks at a fiber and does nothing.

`Mutation.lean` and `Unmounts.lean` say it for each phase of a commit, one after the other.
-/

namespace ReactDom.Client.Tree

variable {fs : Array FiberNode}

/-- The row of the fibers that a render has begun. In one that it has skipped it hasn't begun any. -/
def Work.begun : Work → Row
  | .nil => .nil
  | .skipped f _ behind => .node f .nil behind.begun
  | .through f _ _ inside behind => .node f inside.begun behind.begun

theorem begun_all : ∀ t : Work, t.begun.all = t.done
  | .nil => rfl
  | .skipped f inside behind => by simp [Work.begun, Row.all, Work.done, begun_all behind]
  | .through f _ _ inside behind => by simp [Work.begun, Row.all, Work.done, begun_all inside, begun_all behind]

theorem begun_sublist : ∀ t : Work, t.begun.all.Sublist t.row.all
  | .nil => .refl _
  | .skipped f inside behind => .cons_cons f ((begun_sublist behind).trans (List.sublist_append_right inside.all _))
  | .through f _ _ inside behind => .cons_cons f (.append (begun_sublist inside) (begun_sublist behind))

/-- The flags of a fiber itself -/
def hasFlag (fs : Array FiberNode) (mask f : Nat) : Bool := ((fs[f]?).map fun w => overlaps w.flags mask).getD false

theorem flagsOf_has {mask f : Nat} (h : hasFlag fs mask f = true) : overlaps (flagsOf fs f) mask = true := by
  unfold hasFlag at h; unfold flagsOf
  cases hw : fs[f]? with
  | none => rw [hw] at h; cases h
  | some w => rw [hw] at h; simp only [Option.map_some, Option.getD_some] at h ⊢; rw [overlaps_or, h]; rfl

theorem goesIn_is {mask f : Nat} {w : FiberNode} (hw : fs[f]? = some w) : goesIn fs mask f = overlaps w.subtreeFlags mask := by simp [goesIn, hw]

/-- A fiber that was begun and has a flag is found from the top: of each fiber around it one knows that there is something to do. -/
theorem flagged_up {mask : Nat} (all : mask &&& allFlags = mask) : ∀ {t : Work}, Marked fs t → ∀ f ∈ t.done, hasFlag fs mask f = true → t.row.tops.any (fun g => overlaps (flagsOf fs g) mask) = true
  | .skipped g inside behind, ⟨_, m⟩, f, hf, h => by
    rw [Work.row, Row.tops, List.any_cons]
    rcases List.mem_cons.1 hf with rfl | hf
    · rw [flagsOf_has h]; rfl
    · rw [flagged_up all m f hf h, Bool.or_true]
  | .through g _ _ inside behind, ⟨⟨w, hw, _, flags⟩, _, m₁, m₂⟩, f, hf, h => by
    rw [Work.row, Row.tops, List.any_cons]
    rcases List.mem_cons.1 hf with rfl | hf
    · rw [flagsOf_has h]; rfl
    · rcases List.mem_append.1 hf with hf | hf
      · have : overlaps (flagsOf fs g) mask = true := by
          simp only [flagsOf, hw, Option.map_some, Option.getD_some]
          rw [overlaps_or, flags mask, all, flagged_up all m₁ f hf h, Bool.or_true]
        rw [this]; rfl
      · rw [flagged_up all m₂ f hf h, Bool.or_true]

/-- **No fiber is left out:** whoever was begun in this render and has a flag that the phase looks for has a turn in it. -/
theorem flagged_down {mask : Nat} (all : mask &&& allFlags = mask) : ∀ {t : Work}, Marked fs t → ∀ f ∈ t.done, hasFlag fs mask f = true → f ∈ (t.row.down (goesIn fs mask)).all
  | .skipped g _ behind, ⟨_, m⟩, f, hf, h => by
    rcases List.mem_cons.1 hf with rfl | hf
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (flagged_down all m f hf h))
  | .through g _ _ inside behind, ⟨⟨w, hw, _, flags⟩, _, m₁, m₂⟩, f, hf, h => by
    rcases List.mem_cons.1 hf with rfl | hf
    · exact List.mem_cons_self
    · rcases List.mem_append.1 hf with hf | hf
      · have : goesIn fs mask g = true := by rw [goesIn_is hw, flags mask, all]; exact flagged_up all m₁ f hf h
        refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
        rw [this]
        exact flagged_down all m₁ f hf h
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (flagged_down all m₂ f hf h))

/-- **No old flag counts:** a phase comes only to fibers that the render has begun, and those it has made ready for that before, without the flags of an earlier render (`Ready`). -/
theorem down_done {mask : Nat} (no : mask &&& staticFlags = 0) : ∀ {t : Work}, Marked fs t → ∀ f ∈ (t.row.down (goesIn fs mask)).all, f ∈ t.done
  | .nil, _, _, h => nomatch h
  | .skipped g inside behind, ⟨⟨w, hw, _, static⟩, m⟩, f, hf => by
    have : goesIn fs mask g = false := by rw [goesIn_is hw, static mask no]
    simp only [Work.row, Row.down, this, Bool.false_eq_true, ite_false, Row.all, List.nil_append] at hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (down_done no m f hf)
  | .through g _ _ inside behind, ⟨_, _, m₁, m₂⟩, f, hf => by
    rcases List.mem_cons.1 hf with rfl | hf
    · exact List.mem_cons_self
    · rcases List.mem_append.1 hf with hf | hf
      · split at hf
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (down_done no m₁ f hf))
        · cases hf
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (down_done no m₂ f hf))

/-- None of the phases looks for a flag that says something of a component for as long as it's there: not the mutation phase, the layout phase, and the passive phase. -/
example : [13886, 8772, 10256, 10262].all fun mask => mask &&& allFlags = mask ∧ mask &&& staticFlags = 0 := by decide

section
variable {W α : Type} {I J : Store W → Prop}

theorem Agree.nothing {x : α → React W Unit} : ∀ {as : List α}, (∀ a ∈ as, Agree I (x a) (return)) → Agree I (as.forM x) (return)
  | [], _ => .refl _
  | a :: as, h => by
    have h₁ := h a List.mem_cons_self
    refine .trans (.bind (g := fun _ => as.forM x) (g' := fun _ => return) h₁ (h₁.symm.keeps (.pure _)) fun _ => .nothing fun b hb => h b (List.mem_cons_of_mem _ hb)) ?_
    rw [pure_bind]; exact .refl _

/-- **A phase does the same as if it went through all fibers that the render has begun, and through no other ones**, when it does nothing at a fiber without its flags. -/
theorem down_begun {mask : Nat} (all : mask &&& allFlags = mask) (no : mask &&& staticFlags = 0) {own : Nat → React W Unit} (first : Nat → Bool) :
    ∀ {t : Work}, Marked fs t → (∀ f ∈ t.done, Keeps I (own f)) →
    (∀ f ∈ t.done, hasFlag fs mask f = false → Agree I (own f) (return)) → Agree I (((t.row.down (goesIn fs mask)).order first).forM own) ((t.begun.order first).forM own)
  | .nil, _, _, _ => .refl _
  | .skipped g inside behind, ⟨⟨w, hw, _, static⟩, m⟩, keeps, idle => by
    have : goesIn fs mask g = false := by rw [goesIn_is hw, static mask no]
    have ih := down_begun all no first m (fun f hf => keeps f (List.mem_cons_of_mem _ hf)) fun f hf => idle f (List.mem_cons_of_mem _ hf)
    simp only [Work.row, Row.down, this, Bool.false_eq_true, ite_false, Work.begun, order_node]
    split <;> simp only [Row.order, List.nil_append, forM_cons] <;> exact .bind (.refl _) (keeps g List.mem_cons_self) fun _ => ih
  | .through g _ _ inside behind, ⟨⟨w, hw, _, flags⟩, _, m₁, m₂⟩, keeps, idle => by
    have ih₂ := down_begun all no first m₂ (fun f hf => keeps f (List.mem_cons_of_mem _ (List.mem_append_right _ hf))) fun f hf => idle f (List.mem_cons_of_mem _ (List.mem_append_right _ hf))
    have ih₁ : Agree I (((if goesIn fs mask g then inside.row.down (goesIn fs mask) else .nil).order first).forM own) ((inside.begun.order first).forM own) ∧
        Keeps I ((inside.begun.order first).forM own) := by
      refine ⟨?_, .forM fun f hf => keeps f (List.mem_cons_of_mem _ (List.mem_append_left _ (by rw [← begun_all]; exact (order_perm first _).mem_iff.1 hf)))⟩
      split
      · exact down_begun all no first m₁ (fun f hf => keeps f (List.mem_cons_of_mem _ (List.mem_append_left _ hf))) fun f hf => idle f (List.mem_cons_of_mem _ (List.mem_append_left _ hf))
      · next h =>
        refine (Agree.nothing fun f hf => idle f (List.mem_cons_of_mem _ (List.mem_append_left _ ?_)) ?_).symm
        · rw [← begun_all]; exact (order_perm first _).mem_iff.1 hf
        · have hf : f ∈ inside.done := by rw [← begun_all]; exact (order_perm first _).mem_iff.1 hf
          refine Bool.eq_false_iff.2 fun h' => h ?_
          rw [goesIn_is hw, flags mask, all]
          exact flagged_up all m₁ f hf h'
    have k := keeps g List.mem_cons_self
    simp only [Work.row, Row.down, Work.begun, order_node]
    split
    · simp only [forM_cons, forM_append]
      exact .bind (.refl _) k fun _ => .bind ih₁.1 (ih₁.1.symm.keeps ih₁.2) fun _ => ih₂
    · simp only [forM_cons, forM_append]
      exact .bind ih₁.1 (ih₁.1.symm.keeps ih₁.2) fun _ => .bind (.refl _) k fun _ => ih₂

end

/-! ## An example -/

/-- A root with a component (1), in which an effect has to run, and an element (2) that was skipped. In that one is a component (3) that had an effect in the render before. -/
private def after : Array FiberNode := #[{ tag := 3, child := some 1, subtreeFlags := 2048 }, { return_ := some 0, child := some 2, flags := 2048 }, { tag := 5, return_ := some 1, child := some 3 },
  { return_ := some 2, flags := 2048 }]
private def rendered : Work := .through 0 [] [] (.through 1 [] [] (.skipped 2 (.node 3 .nil .nil) .nil) .nil) .nil

-- The phase for these effects comes to the component 1, and to the element, but not to the component in it. That is as if it went through all that the render has begun.
#guard (rendered.row.down (goesIn after 10256)).outward = [1, 0] ∧ rendered.begun.outward = [2, 1, 0]

end ReactDom.Client.Tree
