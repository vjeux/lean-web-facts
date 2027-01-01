import Facts.Ending

/-!
# One call stands for all later ones

A sort calls its comparison many times, and each call finds a store in which the ones before have left garbage. Here such a call is run once, with unknowns, from the store at the
beginning, and may change nothing of that. Then it says what the same call gives from every later store that still has all that was there: the same value, and only more garbage
(`later_call`, spec 025 FR5).
-/

namespace Facts.Exact

open Ecma Ecma.Machine EcmaEngine EcmaEngine.ShortcutCorrect

section
variable {S : Sorts}

mutual
/-- What a value is depends only on where the cells are and on what the unknowns are. -/
theorem _root_.Facts.Filling.val_congr {F G : Filling S} (ha : F.addr = G.addr) (hu : F.unknown = G.unknown) (hm : F.marks = G.marks) : ∀ v : Val S, F.val v = G.val v
  | .completion _ v w => by simp only [Filling.val, Filling.val_congr ha hu hm v, Filling.val_congr ha hu hm w]
  | .closure _ vs | .rest vs => by simp only [Filling.val, Filling.vals_congr ha hu hm vs]
  | .prop _ k => by simp only [Filling.val, Filling.val_congr ha hu hm k, ha]
  | .sym _ => by simp only [Filling.val, ha, hu]
  | .real _ => by simp only [Filling.val, Filling.behind, hm]
  | .obj _ | .list _ | .record _ | .node _ _ => by simp only [Filling.val, ha]
  | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .math _ | .enum _ | .alg _ | .text _ | .charSet _ | .interval _ _ _ | .absent => rfl
theorem _root_.Facts.Filling.vals_congr {F G : Filling S} (ha : F.addr = G.addr) (hu : F.unknown = G.unknown) (hm : F.marks = G.marks) : ∀ vs : List (Val S), F.vals vs = G.vals vs
  | [] => rfl
  | v :: vs => by simp only [Filling.vals, Filling.val_congr ha hu hm v, Filling.vals_congr ha hu hm vs]
end

theorem _root_.Facts.Filling.frame_congr {F G : Filling S} (ha : F.addr = G.addr) (hu : F.unknown = G.unknown) (hm : F.marks = G.marks) (f : Frame S) : F.frame f = G.frame f := by
  cases f with
  | alg => simp only [Filling.frame, Filling.locals, show F.val = G.val from funext (Filling.val_congr ha hu hm)]
  | resumed => simp only [Filling.frame, ha]

/-- The same filling for a piece of a run in which all cells below `n` stay as they are. -/
def _root_.Facts.Filling.staying (F : Filling S) (n : Nat) (nb : F.both = false) : Filling S where
  addr := F.addr
  shared := F.shared
  addr_inj := F.addr_inj
  stays r := Nat.blt r n || F.stays r
  unknown := F.unknown
  marks := F.marks
  unsaid := F.unsaid
  secret := F.secret
  both := F.both
  pure h := Bool.noConfusion (h.symm.trans nb)

/-- What is known of it. -/
def _root_.Facts.Knowledge.staying (K : Knowledge S) (n : Nat) : Knowledge S := { K with stays := some fun r => Nat.blt r n || K.fixes r }

end

theorem knows_staying {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} (hF : F.Knows K) (hK : K.Closed) (nb : F.both = false) (n : Nat) :
    (F.staying n nb).Knows (K.staying n) :=
  hF.of_stores (G := F.staying n nb) (unsaid := K.unsaid) (shared := K.shared) (stays := some fun r => Nat.blt r n || K.fixes r) hK rfl rfl (fun r s h => hF.unsaid r s h) (fun r h => hF.shared r h)
    (fun r h => by
      have h : (Nat.blt r n || F.stays r) = true := h
      unfold Knowledge.fixes
      show (_ || (Nat.blt r n || K.fixes r)) = true
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h]; simp
      · rw [hF.stays r h]; simp) (fun r h => hF.secret r h) fun h => Bool.noConfusion (h.symm.trans nb)

theorem closed_staying {M : Model} {K : Knowledge M.toSorts} (hK : K.Closed) (n : Nat) : (K.staying n).Closed := by
  intro op vs v h
  have shape (v : Value M) : (K.staying n).shapeOf v = K.shapeOf v := by cases v <;> rfl
  have shapes (vs : List (Value M)) : (K.staying n).shapesOf vs = K.shapesOf vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [Knowledge.shapesOf, shape, ih]
  have settled : (K.staying n).settled v = K.settled v := by cases v <;> rfl
  rw [shapes, settled]; exact hK op vs v h

variable {p : Profile} {answers : Answers}

/-- What a call gives that is run alone, when it leaves all that was there and the stack of contexts as they were. -/
def endsQuietly (K : Knowledge sorts) (ss : List (Summary (withAnswers p answers))) (P : Machine.Program) (n : Nat) (fs : List (Frame sorts)) (cx : List Ref) (ag : Ref) (σ : Store) :
    Option (Val sorts) :=
  match ends (K.staying σ.size) ss P n σ ⟨fs, cx, ag, σ, (), 0⟩ with
  | some (v, cx', _) => match decide (cx' = cx) with
    | true => some v
    | false => none
  | none => none

mutual
/-- Which cells stay as they are makes no difference to which cells there are. -/
theorem within_staying (K : Knowledge sorts) (m n : Nat) : ∀ v : Val sorts, (K.staying m).within n v = K.within n v
  | .completion _ v w => by simp only [Knowledge.within, within_staying K m n v, within_staying K m n w]
  | .closure _ vs | .rest vs => by simp only [Knowledge.within, withins_staying K m n vs]
  | .prop _ k => by simp only [Knowledge.within, within_staying K m n k]
  | .sym _ | .real _ | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _
  | .charSet _ | .interval _ _ _ | .absent => rfl
theorem withins_staying (K : Knowledge sorts) (m n : Nat) : ∀ vs : List (Val sorts), (K.staying m).withins n vs = K.withins n vs
  | [] => rfl
  | v :: vs => by simp only [Knowledge.withins, within_staying K m n v, withins_staying K m n vs]
end

theorem withinStore_staying (K : Knowledge sorts) (m n : Nat) (σ : Store) : withinStore (K.staying m) n σ = withinStore K n σ := by
  have val : (K.staying m).within n = K.within n := funext (within_staying K m n)
  have key : ∀ k : Key sorts, Knowledge.withinKey n k = Knowledge.withinKey n k := fun _ => rfl
  have property : (K.staying m).withinProperty n = K.withinProperty n := funext fun q => by cases q <;> simp only [Knowledge.withinProperty, val]
  have binding : (K.staying m).withinBinding n = K.withinBinding n := funext fun b => by cases b <;> simp only [Knowledge.withinBinding, val]
  have frame : (K.staying m).withinFrame n = K.withinFrame n := funext fun f => by cases f <;> simp only [Knowledge.withinFrame, withins_staying K m n]
  unfold withinStore withinCell
  simp only [val, withins_staying K m n, property, binding, frame]

/-- spec 025 FR5: where a call ends that is run alone from the store at the beginning, the real one ends from every later store that has all that was there, wherever its cells are and
whatever called it, with the value that it has there. It leaves only more behind, and takes the same number of steps whatever the host is and has. -/
theorem later_call (to : Nat) [AnswersFilled answers] [AnswersGrow answers] {P Q : Machine.Program} (stands : Stands P Q) {H : HostOps (withAnswers p answers)} {K : Knowledge sorts}
    {ss : List (Summary (withAnswers p answers))} (hss : ∀ s ∈ ss, s.Right Q) {F : Filling sorts}
    (hF : Filling.Knows (M := withAnswers p answers) F K) (hK : Knowledge.Closed (M := withAnswers p answers) K) (nb : F.both = false) {σ τ τ' : Store} (hR : Filled F σ τ)
    (hg : Grows τ τ') {fs : List (Frame sorts)} {cx : List Ref} {ag : Ref} {v : Val sorts} {n : Nat} (he : endsQuietly (p := p) (answers := answers) K ss P n fs cx ag σ = some v)
    (hw : withinStore K σ.size σ = true) (hfs : fs.all (K.withinFrame σ.size) = true) (hcx : cx.all (fun r => Nat.blt r σ.size) = true) (hag : Nat.blt ag σ.size = true)
    {a : AlgId} {pc : Nat} {L : Locals (withAnswers p answers)} {dst : Nat} {below : List (Frame sorts)}
    (hq : quiet (M := withAnswers p answers) Q (.alg a pc L dst :: below) = true) :
    ∃ G τ'' k, F.Moved G ∧ (∀ r : Nat, r < σ.size → G.addr r = F.addr r) ∧ Grows τ' τ'' ∧
      GoesTo (M := withAnswers p answers) Q H (cx.map F.addr) (F.addr ag) k (onto (M := withAnswers p answers) to (.alg a pc L dst :: below) (fs.map F.frame)) τ'
        (.alg a pc (setLocal L to (G.val v)) dst :: below) τ'' := by
  obtain ⟨G, moved, hA, hR'⟩ := Filled.later (K := K) hR hg hw hF.unknown_ne
  have nb' : G.both = false := moved.both.trans nb
  have hG := knows_staying (M := withAnswers p answers) (hF.moved hK moved) hK nb' σ.size
  have hK' : Knowledge.Closed (M := withAnswers p answers) (K.staying σ.size) := closed_staying (M := withAnswers p answers) hK σ.size
  have alone (k : Nat) : (G.staying σ.size nb').fixed (σ.size + k) = false := by
    have h := Bool.or_eq_false_iff.1 (hR'.alone k)
    show (G.shared (σ.size + k) || (Nat.blt (σ.size + k) σ.size || G.stays (σ.size + k))) = false
    rw [h.1, h.2, show Nat.blt (σ.size + k) σ.size = false from Bool.eq_false_iff.2 fun h => by rw [Nat.blt_eq] at h; omega]; rfl
  have filled : Filled (G.staying σ.size nb') σ τ' := by
    have same : Agree K σ.size G (G.staying σ.size nb') := ⟨fun _ _ => rfl, fun _ _ => Filling.val_congr rfl rfl rfl _, fun _ _ => rfl, fun _ _ h => h, fun _ h => h⟩
    exact hR'.agree same rfl (fun _ h => h) alone hw
  have since : Since τ' σ.size (G.staying σ.size nb') := by
    refine ⟨fun r hr => ?_, fun r h => ?_⟩
    · have := hR.addr_lt hr
      rw [hA.addr r hr] at this
      exact Nat.lt_of_lt_of_le this hg.size
    · have h : (G.shared r || (Nat.blt r σ.size || G.stays r)) = false := h
      have hr : ¬(r : Nat) < σ.size := fun hr => by
        rw [show Nat.blt r σ.size = true from Nat.blt_eq ▸ hr] at h
        simp at h
      obtain ⟨k, rfl⟩ : ∃ k, r = σ.size + k := ⟨r - σ.size, by omega⟩
      show τ'.size ≤ (G.addr (σ.size + k) : Nat)
      rw [hR'.next]
      exact Nat.le_add_right τ'.size k
  unfold endsQuietly at he
  split at he
  case h_2 => cases he
  next v' cx' σ' hends =>
  split at he
  case h_2 => cases he
  next hsame =>
  cases he
  obtain rfl := of_decide_eq_true hsame
  have hframes : fs.map F.frame = fs.map (G.staying σ.size nb').frame := (hA.frames hfs).trans (List.map_congr_left fun f _ => Filling.frame_congr (F := G) (G := G.staying σ.size nb') rfl rfl rfl f)
  have hcontext : cx'.map F.addr = cx'.map (G.staying σ.size nb').addr := context_agree hA hcx
  have hagent : F.addr ag = (G.staying σ.size nb').addr ag := hA.addr ag (by simpa only [Nat.blt_eq] using hag)
  have hu : Under (M := withAnswers p answers) (H := nobody) (H' := nobody) (G.staying σ.size nb') (FilledFrom τ' (G.staying σ.size nb')) (fun _ _ _ _ => True)
      ⟨fs, cx', ag, σ, (), 0⟩ ⟨fs.map F.frame, cx'.map F.addr, F.addr ag, τ', (), 0⟩ := ⟨hframes, hcontext, hagent, ⟨filled, .refl τ'⟩, trivial⟩
  obtain ⟨G', k, τ'', moved', same', hR'', rest⟩ := ends_right stands (H := H) hss hK' to hq hends ((withinStore_staying K σ.size σ.size σ).trans hw) hG nb' since hu
  have here (r : Nat) (hr : r < σ.size) : G'.addr r = F.addr r := (same' r hr).trans (hA.addr r hr).symm
  have context : cx'.map G'.addr = cx'.map F.addr := List.map_congr_left fun r hm => here r (by simpa only [Nat.blt_eq] using List.all_eq_true.1 hcx r hm)
  -- the cells that stay are no part of what the statement says
  let back : Filling sorts := { G' with stays := F.stays, pure := fun h => Bool.noConfusion (h.symm.trans ((moved'.both.trans moved.both).trans nb)) }
  have moved'' : F.Moved back :=
    ⟨moved'.unknown.trans moved.unknown, moved'.marks.trans moved.marks, moved'.unsaid.trans moved.unsaid, moved'.shared.trans moved.shared, rfl, moved'.secret.trans moved.secret, moved'.both.trans moved.both⟩
  refine ⟨back, τ'', k, moved'', here, hR''.grows, fun h m j cs => (rest h m j cs).trans ?_⟩
  refine congrArg (fun c => run (M := withAnswers p answers) j Q H c cs) (same_config ?_ context rfl _ _ _)
  exact congrArg (fun w => Frame.alg a pc (setLocal L to w) dst :: below) (Filling.val_congr (F := G') (G := back) rfl rfl rfl v)

end Facts.Exact
