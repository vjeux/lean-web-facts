import Facts.Follow
import Facts.Growing
import Facts.Pieces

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

variable {p : Profile} {answers : Answers}

/-- What a call gives that is run alone, when it leaves all that was there and the stack of contexts as they were. -/
def endsQuietly (K : Knowledge sorts) (P : Machine.Program) (n : Nat) (fs : List (Frame sorts)) (cx : List Ref) (ag : Ref) (σ : Store) : Option (Val sorts) :=
  match Knowledge.ends (M := withAnswers p answers) (K.staying σ.size) P n ⟨fs, cx, ag, σ, (), 0⟩ with
  | some (v, cx', _) => match decide (cx' = cx) with
    | true => some v
    | false => none
  | none => none

/-- spec 025 FR5: where a call ends that is run alone from the store at the beginning, the real one ends from every later store that has all that was there, wherever its cells are and
whatever called it, with the value that it has there. It leaves only more behind. -/
theorem later_call [AnswersFilled answers] [AnswersGrow answers] {P : Machine.Program} {H : HostOps (withAnswers p answers)} {K : Knowledge sorts} {F : Filling sorts}
    (hF : Filling.Knows (M := withAnswers p answers) F K) (hK : Knowledge.Closed (M := withAnswers p answers) K) (nb : F.both = false) {σ τ τ' : Store} (hR : Filled F σ τ)
    (hg : Grows τ τ') {fs : List (Frame sorts)} {cx : List Ref} {ag : Ref} {v : Val sorts} {n : Nat} (he : endsQuietly (p := p) (answers := answers) K P n fs cx ag σ = some v)
    (hw : withinStore K σ.size σ = true) (hfs : fs.all (K.withinFrame σ.size) = true) (hcx : cx.all (fun r => Nat.blt r σ.size) = true) (hag : Nat.blt ag σ.size = true)
    (hh : H.State) (m₀ : Nat) {a : AlgId} {pc : Nat} {L : Locals (withAnswers p answers)} {dst : Nat} {below : List (Frame sorts)}
    (hq : quiet (M := withAnswers p answers) P (.alg a pc L dst :: below) = true) :
    ∃ G τ'' k, F.Moved G ∧ Agree K σ.size F G ∧ Grows τ' τ'' ∧ ∀ m cs, run (M := withAnswers p answers) (k + m) P H (Config.over (M := withAnswers p answers) ⟨fs.map F.frame, cx.map F.addr, F.addr ag, τ', hh, m₀⟩ (.alg a pc L dst :: below)) cs =
        run m P H ⟨.alg a pc (setLocal L (returnsTo (M := withAnswers p answers) (fs.map F.frame) 0) (G.val v)) dst :: below, cx.map F.addr, F.addr ag, τ'', hh, m₀ + k⟩ cs := by
  obtain ⟨G, moved, hA, hR'⟩ := Filled.later (K := K) hR hg hw hF.unknown_ne
  have nb' : G.both = false := moved.both.trans nb
  have hG := knows_staying (M := withAnswers p answers) (hF.moved hK moved) hK nb' σ.size
  have alone (k : Nat) : (G.staying σ.size nb').fixed (σ.size + k) = false := by
    have h := Bool.or_eq_false_iff.1 (hR'.alone k)
    show (G.shared (σ.size + k) || (Nat.blt (σ.size + k) σ.size || G.stays (σ.size + k))) = false
    rw [h.1, h.2, show Nat.blt (σ.size + k) σ.size = false from Bool.eq_false_iff.2 fun h => by rw [Nat.blt_eq] at h; omega]; rfl
  have filled : Filled (G.staying σ.size nb') σ τ' := by
    have same : Agree K σ.size G (G.staying σ.size nb') := ⟨fun _ _ => rfl, fun _ _ => Filling.val_congr rfl rfl rfl _, fun _ _ => rfl, fun _ _ h => h, fun _ h => h⟩
    exact hR'.agree same rfl (fun _ h => h) alone hw
  have later (r : Nat) (h : (G.staying σ.size nb').fixed r = false) : τ'.size ≤ (G.addr r : Nat) := by
    have h : (G.shared r || (Nat.blt r σ.size || G.stays r)) = false := h
    have hr : ¬(r : Nat) < σ.size := fun hr => by
      rw [show Nat.blt r σ.size = true from Nat.blt_eq ▸ hr] at h
      simp at h
    obtain ⟨k, rfl⟩ : ∃ k, r = σ.size + k := ⟨r - σ.size, by omega⟩
    rw [hR'.next]
    exact Nat.le_add_right τ'.size k
  have hs : Fills (withAnswers p answers) (G.staying σ.size nb') (FilledFrom τ' (G.staying σ.size nb')) := fills_from p answers later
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
  have hu : Under (M := withAnswers p answers) (H := nobody) (H' := H) (G.staying σ.size nb') (FilledFrom τ' (G.staying σ.size nb')) (Still m₀ hh)
      ⟨fs, cx', ag, σ, (), 0⟩ ⟨fs.map F.frame, cx'.map F.addr, F.addr ag, τ', hh, m₀⟩ := ⟨hframes, hcontext, hagent, ⟨filled, .refl τ'⟩, ⟨(Nat.zero_add m₀).symm, rfl⟩⟩
  obtain ⟨k, τ'', hR'', rest⟩ := ends_sound (M := withAnswers p answers) hs hG nb' hq hh m₀ hends hu
  refine ⟨G, τ'', k, moved, hA, hR''.grows, fun m cs => ?_⟩
  have value : Filling.val (S := (withAnswers p answers).toSorts) (G.staying σ.size nb') v = Filling.val (S := (withAnswers p answers).toSorts) G v :=
    Filling.val_congr (F := G.staying σ.size nb') (G := G) rfl rfl rfl v
  refine (rest m cs).trans (congrArg (fun c => run (M := withAnswers p answers) m P H c cs) ?_)
  show (⟨.alg a pc (setLocal L _ _) dst :: below, _, _, τ'', hh, m₀ + k⟩ : Config (withAnswers p answers) H) = ⟨.alg a pc (setLocal L _ _) dst :: below, _, _, τ'', hh, m₀ + k⟩
  rw [value, ← hcontext]; rfl

end Facts.Exact
