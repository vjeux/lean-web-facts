import Facts.Matching
import Facts.Wrote

/-!
# Loops over a List

A "For each" step goes over what is left of a List, which is the value of a local. One that only does something with the elements for which a condition holds is the instruction `nextSuch`, and a step of it looks at
1,024 elements at most. `Ends.such` takes any number of these steps together: the next element for which the condition holds, or the end (spec 025 FR5).
-/

namespace EcmaEngine.ShortcutCorrect

open Ecma Ecma.Machine

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref} {K : List (Frame M.toSorts) → Prop} {a : AlgId} {pc : Nat} {p : Notation.StepPath}
  {Q : Value M → M.Store → Prop}

/-- What `nextSuch` finds among the elements that are left: the first one for which `is` holds and those behind it, or nothing. -/
def suchThat (is : Value M → Bool) : List (Value M) → Option (Value M × List (Value M))
  | [] => none
  | v :: vs => match is v with
    | true => some (v, vs)
    | false => suchThat is vs

/-- One step looks at some elements, and either finds the next one, or is at the end, or has some left. -/
theorem seekNext_such {E : Env M} {c : Test} {x r : Nat} {is : Value M → Bool} (ne : x ≠ r) : ∀ (most : Nat) (L : Locals M) (vs : List (Value M)), r < L.size → local? L r = .rest vs →
    (∀ v ∈ vs, ∀ L' : Locals M, L'.size = L.size → local? L' x = v → (∀ y, y ≠ x → y ≠ r → local? L' y = local? L y) → test E L' c σ = .ok (is v) σ) → x < L.size →
    ∃ o L', seekNext E c x r most L σ = .ok (o, L') σ ∧ L'.size = L.size ∧ (∀ y, y ≠ x → y ≠ r → local? L' y = local? L y) ∧ match o with
      | .found => ∃ v rest, suchThat is vs = some (v, rest) ∧ local? L' x = v ∧ local? L' r = .rest rest
      | .nothing => suchThat is vs = none ∧ local? L' r = .rest []
      | .more => ∃ rest, local? L' r = .rest rest ∧ suchThat is vs = suchThat is rest ∧ rest.length + most = vs.length ∧ ∀ v ∈ rest, v ∈ vs
  | 0, L, vs, _, h, _, _ => ⟨.more, L, rfl, rfl, fun _ _ _ => rfl, vs, h, rfl, rfl, fun _ h => h⟩
  | most + 1, L, [], _, h, _, _ => ⟨.nothing, L, by unfold seekNext; rw [h]; rfl, rfl, fun _ _ _ => rfl, rfl, h⟩
  | most + 1, L, v :: vs, hr, h, hc, hx => by
    have hs : (setLocal (setLocal L r (.rest vs)) x v).size = L.size := by rw [size_setLocal, size_setLocal]
    have at_x : local? (setLocal (setLocal L r (.rest vs)) x v) x = v := local?_same _ (by rw [size_setLocal]; exact hx)
    have at_r : local? (setLocal (setLocal L r (.rest vs)) x v) r = .rest vs := by rw [local?_apart _ ne]; exact local?_same _ hr
    have others (y) (hy : y ≠ x) (hy' : y ≠ r) : local? (setLocal (setLocal L r (.rest vs)) x v) y = local? L y := by rw [local?_apart _ (Ne.symm hy), local?_apart _ (Ne.symm hy')]
    have asked := hc v (.head _) _ hs at_x others
    have start : seekNext E c x r (most + 1) L σ = match test E (setLocal (setLocal L r (.rest vs)) x v) c σ with
        | .ok true σ => .ok (.found, setLocal (setLocal L r (.rest vs)) x v) σ
        | .ok false σ => seekNext E c x r most (setLocal (setLocal L r (.rest vs)) x v) σ
        | .fail why σ => .fail why σ := by
      show (match (local? L r).visit with | some (some (v, rest)) => _ | some none => _ | none => _) = _
      rw [h]; rfl
    rw [start, asked]
    cases hv : is v with
    | true => exact ⟨.found, _, rfl, hs, others, v, vs, by unfold suchThat; rw [hv], at_x, at_r⟩
    | false =>
      obtain ⟨o, L', go, size, same, what⟩ := seekNext_such ne most _ vs (by rw [hs]; exact hr) at_r (fun w hw L' s e o => hc w (.tail _ hw) L' (s.trans hs) e fun y hy hy' => (o y hy hy').trans (others y hy hy')) (by rw [hs]; exact hx)
      have skip : suchThat is (v :: vs) = suchThat is vs := by show (match is v with | true => _ | false => _) = _; rw [hv]
      refine ⟨o, L', go, size.trans hs, fun y hy hy' => (same y hy hy').trans (others y hy hy'), ?_⟩
      cases o with
      | found => rw [skip]; exact what
      | nothing => rw [skip]; exact what
      | more =>
        obtain ⟨rest, h₁, h₂, h₃, h₄⟩ := what
        exact ⟨rest, h₁, by rw [skip]; exact h₂, by rw [List.length_cons]; omega, fun w hw => .tail _ (h₄ w hw)⟩

/-- "For each … such that", with what is done for it in the loop: the steps for the next element for which the condition holds, or those behind the loop. -/
theorem Ends.such {x r skip : Nat} {c : Test} {is : Value M → Bool} (hf : fetch P a pc = some ⟨p, .nextSuch x r c skip⟩) (ne : x ≠ r) : ∀ (n : Nat) {L : Locals M} {vs : List (Value M)}, vs.length ≤ n →
    r < L.size → x < L.size → local? L r = .rest vs →
    (∀ E, In P cx ag K E → ∀ v ∈ vs, ∀ L' : Locals M, L'.size = L.size → local? L' x = v → (∀ y, y ≠ x → y ≠ r → local? L' y = local? L y) → test E L' c σ = .ok (is v) σ) →
    (∀ v rest, suchThat is vs = some (v, rest) → ∀ L' : Locals M, L'.size = L.size → local? L' x = v → local? L' r = .rest rest → (∀ y, y ≠ x → y ≠ r → local? L' y = local? L y) →
      Ends P H cx ag K σ a (pc + 1) L' Q) →
    (suchThat is vs = none → ∀ L' : Locals M, L'.size = L.size → (∀ y, y ≠ x → y ≠ r → local? L' y = local? L y) → Ends P H cx ag K σ a (pc + 1 + skip) L' Q) →
    Ends P H cx ag K σ a pc L Q := by
  intro n
  induction n with
  | zero =>
    intro L vs hn hr hx h hc found nothing dst a' pc' L' dst' below hK
    obtain ⟨o, L₁, go, size, same, what⟩ := seekNext_such (σ := σ) (is := is) ne mostInAStep L vs hr h (hc ⟨P, .alg a' pc' L' dst' :: below, cx, ag⟩ ⟨rfl, rfl, rfl, hK⟩) hx
    have step := goes_such (H := H) (dst := dst) hf go
    obtain rfl : vs = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    cases o with
    | found => obtain ⟨_, _, e, _⟩ := what; cases e
    | nothing =>
      obtain ⟨j, w, σ', hj, hq⟩ := nothing what.1 L₁ size same dst a' pc' L' dst' below hK
      exact ⟨1 + j, w, σ', step.trans hj, hq⟩
    | more => obtain ⟨_, _, _, e, _⟩ := what; simp [mostInAStep] at e
  | succ n ih =>
    intro L vs hn hr hx h hc found nothing dst a' pc' L' dst' below hK
    obtain ⟨o, L₁, go, size, same, what⟩ := seekNext_such (σ := σ) (is := is) ne mostInAStep L vs hr h (hc ⟨P, .alg a' pc' L' dst' :: below, cx, ag⟩ ⟨rfl, rfl, rfl, hK⟩) hx
    have step := goes_such (H := H) (dst := dst) hf go
    cases o with
    | found =>
      obtain ⟨v, rest, e, hv, hrest⟩ := what
      obtain ⟨j, w, σ', hj, hq⟩ := found v rest e L₁ size hv hrest same dst a' pc' L' dst' below hK
      exact ⟨1 + j, w, σ', step.trans hj, hq⟩
    | nothing =>
      obtain ⟨j, w, σ', hj, hq⟩ := nothing what.1 L₁ size same dst a' pc' L' dst' below hK
      exact ⟨1 + j, w, σ', step.trans hj, hq⟩
    | more =>
      obtain ⟨rest, hrest, e, len, sub⟩ := what
      have next := ih (L := L₁) (vs := rest) (by have : mostInAStep = 1024 := rfl; omega) (by rw [size]; exact hr) (by rw [size]; exact hx) hrest
        (fun E hE v hv L' s e' o => hc E hE v (sub v hv) L' (s.trans size) e' fun y hy hy' => (o y hy hy').trans (same y hy hy'))
        (fun v rest' e' L' s e₁ e₂ o => found v rest' (e.trans e') L' (s.trans size) e₁ e₂ fun y hy hy' => (o y hy hy').trans (same y hy hy'))
        (fun e' L' s o => nothing (e.trans e') L' (s.trans size) fun y hy hy' => (o y hy hy').trans (same y hy hy'))
      obtain ⟨j, w, σ', hj, hq⟩ := next dst a' pc' L' dst' below hK
      exact ⟨1 + j, w, σ', step.trans hj, hq⟩

end EcmaEngine.ShortcutCorrect
