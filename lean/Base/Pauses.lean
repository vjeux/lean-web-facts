import Base.Run

/-!
# What is kept when code pauses

A generator or an async function that pauses leaves its activations behind, and somebody else goes on with them later. `resumed_more` says that one more activation below them changes nothing but what
happens after them. So a caller needs no thought for the pauses of what it calls (`Runs.call`).
-/

namespace Base

open Ecma Ecma.Machine

variable {M : Ecma.Model} {H : HostOps M} {P : Machine.Program} {ag : Ref}

/-- Activations, the last of which gives its value to the local `d`. -/
def endsAt (d : Nat) : List (Frame M.toSorts) → Bool
  | [] => false
  | [.alg _ _ _ e] => e == d
  | .alg .. :: f :: fs => endsAt d (f :: fs)
  | .resumed .. :: _ => false
theorem endsAt_plain {d : Nat} : ∀ {fs : List (Frame M.toSorts)}, endsAt d fs = true → plain fs = true
  | [], h => by simp [endsAt] at h
  | [.alg _ _ _ e], _ => rfl
  | .alg .. :: f :: fs, h => by have := endsAt_plain (fs := f :: fs) h; simpa [plain] using this
  | .resumed .. :: _, h => by simp [endsAt] at h
theorem endsAt_append {d : Nat} {gs : List (Frame M.toSorts)} (hg : endsAt d gs = true) : ∀ {fs : List (Frame M.toSorts)}, plain fs = true → endsAt d (fs ++ gs) = true
  | [], _ => hg
  | .alg .. :: fs, h => by
    have ih := endsAt_append hg (fs := fs) (by simpa [plain] using h)
    cases hq : fs ++ gs with
    | nil => rw [hq] at ih; simp [endsAt] at ih
    | cons f l => rw [hq] at ih; show endsAt d (_ :: (fs ++ gs)) = true; rw [hq]; exact ih
  | .resumed .. :: _, h => by simp [plain] at h
def Saved (d : Nat) (c : Ref) (saved : List (Frame M.toSorts)) : Prop := ∃ e fs, saved = .resumed c e :: fs ∧ endsAt d fs = true

theorem one_saved {below : List (Frame M.toSorts)} {a : AlgId} {pc dst : Nat} {L : Locals M} {σ σ' : M.Store} {cx cx' : List Ref} {i : Instr} {v : Value M} {c : Ref} {saved : List (Frame M.toSorts)}
    (h : one P ag below a pc L dst σ cx i = .out (.yields v c saved) σ' cx') : Saved dst c saved := by
  cases i <;> simp only [one] at h <;> (repeat' split at h) <;> first | cases h | skip
  exact ⟨_, _, rfl, by simp [endsAt]⟩

/-- Three things at once: `run` and `resumed` are what they are; what a pause keeps has the form that is needed; and one more activation at the end changes nothing but what happens after it. -/
theorem resumed_more (P : Machine.Program) (H : HostOps M) (ag : Ref) :
    (∀ below a pc L dst (w : World M H) r, run P H ag below a pc L dst w = some r → run P H ag below a pc L dst w = some r ∧ ∀ v c saved, r.1 = .yields v c saved → Saved dst c saved) ∧
    (∀ below fs (w : World M H) r, resumed P H ag below fs w = some r → resumed P H ag below fs w = some r ∧ ∀ d, endsAt d fs = true → (∀ v c saved, r.1 = .yields v c saved → Saved d c saved) ∧
      ∀ a pc L dst below', below = .alg a pc L dst :: below' → resumed P H ag below' (fs ++ [.alg a pc L dst]) w = match r.1 with
        | .returns v => resumed P H ag below' [.alg a pc (setLocal L d v) dst] r.2
        | .yields v c saved => some (.yields v c (saved ++ [.alg a pc L dst]), r.2)) := by
  refine run.mutual_partial_correctness P H ag
    (motive_1 := fun below a pc L dst w r => run P H ag below a pc L dst w = some r ∧ ∀ v c saved, r.1 = .yields v c saved → Saved dst c saved)
    (motive_2 := fun below fs w r => resumed P H ag below fs w = some r ∧ ∀ d, endsAt d fs = true → (∀ v c saved, r.1 = .yields v c saved → Saved d c saved) ∧
      ∀ a pc L dst below', below = .alg a pc L dst :: below' → resumed P H ag below' (fs ++ [.alg a pc L dst]) w = match r.1 with
        | .returns v => resumed P H ag below' [.alg a pc (setLocal L d v) dst] r.2
        | .yields v c saved => some (.yields v c (saved ++ [.alg a pc L dst]), r.2)) ?_ ?_
  · intro run' resumed' ihr ihs below a pc L dst w r h
    have last (L : Locals M) (pc : Nat) : endsAt dst [Frame.alg (S := M.toSorts) a pc L dst] = true := by simp [endsAt]
    have calls {d : Nat} {q : Proc} {vs : List (Value M)} {w₁ : World M H}
        (h : (do let r ← run' (.alg a (pc + 1) L dst :: below) q.id 0 (initialLocals vs q.size) d w₁
                 match r.1 with
                 | .returns v => run' below a (pc + 1) (setLocal L d v) dst r.2
                 | .yields v c saved => some (.yields v c (saved ++ [.alg a (pc + 1) L dst]), r.2)) = some r) :
        (do let r ← run P H ag (.alg a (pc + 1) L dst :: below) q.id 0 (initialLocals vs q.size) d w₁
            match r.1 with
            | .returns v => run P H ag below a (pc + 1) (setLocal L d v) dst r.2
            | .yields v c saved => some (.yields v c (saved ++ [.alg a (pc + 1) L dst]), r.2)) = some r ∧ ∀ v c saved, r.1 = .yields v c saved → Saved dst c saved := by
      cases hr : run' (.alg a (pc + 1) L dst :: below) q.id 0 (initialLocals vs q.size) d w₁ with
      | none => simp [hr] at h
      | some r₁ =>
        obtain ⟨o, w₂⟩ := r₁
        obtain ⟨real, shape⟩ := ihr _ _ _ _ _ _ _ hr
        simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
        simp only [real, Option.bind_eq_bind, Option.bind_some]
        cases o with
        | returns v => exact ihr _ _ _ _ _ _ _ h
        | yields v c saved =>
          cases h
          refine ⟨rfl, fun v' c' saved' e => ?_⟩
          cases e
          obtain ⟨e, fs, rfl, he⟩ := shape _ _ _ rfl
          exact ⟨e, fs ++ [.alg a (pc + 1) L dst], rfl, endsAt_append (last _ _) (endsAt_plain he)⟩
    split at h
    · cases h
    · rename_i l hf
      rw [Base.run, hf]
      simp only
      split at h
      · exact ihr _ _ _ _ _ _ _ h
      · rename_i o σ₁ cx₁ ho; cases h
        exact ⟨rfl, fun v c saved e => by cases e; exact one_saved ho⟩
      · exact calls h
      · rename_i d c fs σ₁ ho
        cases hr : resumed' (.resumed c d :: .alg a (pc + 1) L dst :: below) fs (w.to σ₁ w.context) with
        | none => simp [hr] at h
        | some r₁ =>
          obtain ⟨o, w₂⟩ := r₁
          have real := (ihs _ _ _ _ hr).1
          simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
          simp only [real, Option.bind_eq_bind, Option.bind_some]
          cases o with
          | returns v => exact ihr _ _ _ _ _ _ _ h
          | yields v c' saved =>
            simp only at h ⊢
            split at h
            · rename_i e; simp only [e, ite_true]; exact ihr _ _ _ _ _ _ _ h
            · cases h
      · rename_i d b args σ₁ ho
        split at h
        · exact ihr _ _ _ _ _ _ _ h
        · exact calls h
        · cases h
      · cases h
  · intro run' resumed' ihr ihs below fs w r h
    split at h
    · rename_i a pc L dst fs
      cases hr : run' (fs ++ below) a pc L dst w with
      | none => simp [hr] at h
      | some r₁ =>
        obtain ⟨o, w₂⟩ := r₁
        obtain ⟨real, shape⟩ := ihr _ _ _ _ _ _ _ hr
        simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
        cases o with
        | returns v =>
          cases fs with
          | nil =>
            simp only at h
            cases h
            refine ⟨by rw [Base.resumed]; simp only [real, Option.bind_eq_bind, Option.bind_some], fun d hd => ⟨fun _ _ _ e => (nomatch e), fun a' pc' L' dst' below' eb => ?_⟩⟩
            subst eb
            have e : dst = d := by simpa [endsAt] using hd
            subst e
            show resumed P H ag below' (.alg a pc L dst :: [.alg a' pc' L' dst']) w = _
            rw [Base.resumed]
            simp only [List.singleton_append, List.nil_append] at real ⊢
            simp only [real, Option.bind_eq_bind, Option.bind_some]
          | cons f fs =>
            cases f with
            | resumed => simp only at h; cases h
            | alg a₂ pc₂ L₂ d₂ =>
              simp only at h
              obtain ⟨real₂, more⟩ := ihs _ _ _ _ h
              refine ⟨by rw [Base.resumed]; simp only [real, Option.bind_eq_bind, Option.bind_some]; exact real₂, fun d hd => ?_⟩
              have hd₂ : endsAt d (.alg a₂ pc₂ (setLocal L₂ dst v) d₂ :: fs) = true := by cases fs <;> exact hd
              obtain ⟨m₁, m₂⟩ := more d hd₂
              refine ⟨m₁, fun a' pc' L' dst' below' eb => ?_⟩
              rw [← m₂ a' pc' L' dst' below' eb]
              subst eb
              show resumed P H ag below' (.alg a pc L dst :: (.alg a₂ pc₂ L₂ d₂ :: (fs ++ [.alg a' pc' L' dst']))) w = _
              rw [Base.resumed]
              have real' : run P H ag (.alg a₂ pc₂ L₂ d₂ :: (fs ++ [.alg a' pc' L' dst']) ++ below') a pc L dst w = some (.returns v, w₂) := by simpa using real
              simp only [real', Option.bind_eq_bind, Option.bind_some]
              rfl
        | yields v c saved =>
          simp only at h
          split at h
          · rename_i hp
            cases h
            obtain ⟨e, gs, rfl, he⟩ := shape _ _ _ rfl
            refine ⟨by rw [Base.resumed]; simp only [real, Option.bind_eq_bind, Option.bind_some, hp, ite_true], fun d hd => ⟨fun v' c' saved' e' => ?_, fun a' pc' L' dst' below' eb => ?_⟩⟩
            · cases e'
              refine ⟨e, gs ++ fs, rfl, ?_⟩
              cases fs with
              | nil => have e : dst = d := by simpa [endsAt] using hd
                       subst e; simpa using he
              | cons f fs => exact endsAt_append (show endsAt d (f :: fs) = true from hd) (endsAt_plain he)
            · subst eb
              show resumed P H ag below' (.alg a pc L dst :: (fs ++ [.alg a' pc' L' dst'])) w = _
              rw [Base.resumed]
              have real' : run P H ag ((fs ++ [.alg a' pc' L' dst']) ++ below') a pc L dst w = some (.yields v c (.resumed c e :: gs), w₂) := by simpa using real
              have hp' : plain (fs ++ [.alg a' pc' L' dst']) = true := by simp [plain] at hp ⊢; exact hp
              simp only [real', Option.bind_eq_bind, Option.bind_some, hp', ite_true]; simp
          · cases h
    · cases h

/-- One activation that goes on is that activation. -/
theorem resumed_one {below : List (Frame M.toSorts)} {a : AlgId} {pc dst : Nat} {L : Locals M} {w : World M H} : resumed P H ag below [.alg a pc L dst] w = run P H ag below a pc L dst w := by
  rw [Base.resumed]
  cases h : run P H ag ([] ++ below) a pc L dst w with
  | none => rw [List.nil_append] at h; simp [h]
  | some r =>
    rw [List.nil_append] at h
    obtain ⟨o, w'⟩ := r
    cases o <;> simp [h, plain]

end Base
