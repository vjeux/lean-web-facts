import Facts.Comes
import Facts.Pages.Same

/-!
# Runs that ask for choices

`Talks` says of a run which choices it gets, what it shows each time where it asks for one, and what it shows at its end. Two runs that talk alike, whatever they are
told, behave the same: also when somebody stops telling them, or tells them something that isn't allowed there (`interchangeable_of_talks`, spec 010 FR4). So whoever
compares two scripts can follow the one to its end, and then the other one.
-/

namespace Facts.ScriptRun

open Ecma Ecma.Machine

variable {M : Model} {S : ScriptRun M} {allowed : S.H.Choice → Bool}

/-- From `c` the run asks for a choice again and again, gets these, and then comes to its end. `seen` is what it shows where it asks for each of them, and `o` what it
shows at its end. It takes none that isn't allowed. -/
inductive Talks (S : ScriptRun M) (allowed : S.H.Choice → Bool) : Config M S.H → List S.H.Choice → List Shown → Shown → Prop where
  | ends {c d e : Config M S.H} {v : Value M} (hd : Comes S.P S.H c d) (hs : step S.P S.H d = .done v e) : Talks S allowed c [] [] (shown (S.observe e))
  | asks {c d e : Config M S.H} {f : S.H.Choice → Option (Config M S.H)} {ch : S.H.Choice} {chs : List S.H.Choice} {seen : List Shown} {o : Shown} (hd : Comes S.P S.H c d)
      (hs : step S.P S.H d = .needs d f) (no : ∀ ch, allowed ch = false → f ch = none) (hc : f ch = some e) (rest : Talks S allowed e chs seen o) :
      Talks S allowed c (ch :: chs) (shown (S.observe d) :: seen) o

theorem Talks.before {c d : Config M S.H} {chs : List S.H.Choice} {seen : List Shown} {o : Shown} (h : Comes S.P S.H c d) (hd : Talks S allowed d chs seen o) :
    Talks S allowed c chs seen o := by
  cases hd with
  | ends hd hs => exact .ends (h.trans hd) hs
  | asks hd hs no hc rest => exact .asks (h.trans hd) hs no hc rest

/-- How a run ends that talks like this when it gets the choices in the first list, and what it shows then. -/
def endOf (allowed : S.H.Choice → Bool) : List S.H.Choice → List S.H.Choice → List Shown → Shown → Outcome × Shown
  | _, [], _, o | _, _ :: _, [], o => (.done, o)
  | [], _ :: _, s :: _, _ => (.needsChoice, s)
  | ch :: cs, _ :: chs, s :: seen, o => match allowed ch with
    | true => endOf allowed cs chs seen o
    | false => (.stop .invalidChoice, s)

/-- The choices in the first list are those in the second one, up to the first that isn't allowed, or to the end of one of them. -/
def Follows (allowed : S.H.Choice → Bool) : List S.H.Choice → List S.H.Choice → Prop
  | ch :: cs, ch' :: chs => allowed ch = false ∨ (ch = ch' ∧ Follows allowed cs chs)
  | _, _ => True

theorem endOf_known : ∀ (cs chs : List S.H.Choice) (seen : List Shown) (o : Shown), (endOf allowed cs chs seen o).1.known = true ∧ (endOf allowed cs chs seen o).2 ∈ o :: seen
  | _, [], _, _ => by unfold endOf; exact ⟨rfl, List.mem_cons_self⟩
  | _, _ :: _, [], _ => by unfold endOf; exact ⟨rfl, List.mem_cons_self⟩
  | [], _ :: _, _ :: _, _ => by unfold endOf; exact ⟨rfl, List.mem_cons_of_mem _ List.mem_cons_self⟩
  | ch :: cs, _ :: chs, s :: seen, o => by
    unfold endOf
    split
    · obtain ⟨hk, hm⟩ := endOf_known cs chs seen o
      refine ⟨hk, ?_⟩
      rcases List.mem_cons.1 hm with e | h
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · exact ⟨rfl, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- So it ends, whatever is told after something that isn't allowed, or after its end. -/
theorem Talks.end {c : Config M S.H} {chs : List S.H.Choice} {seen : List Shown} {o : Shown} (h : Talks S allowed c chs seen o) :
    ∀ cs, Follows allowed cs chs → S.Ends c cs (endOf allowed cs chs seen o).1 (endOf allowed cs chs seen o).2 := by
  induction h with
  | ends hd hs => intro cs _; unfold endOf; exact ⟨_, hd.runs (.done hs), rfl, rfl⟩
  | @asks c d e f ch chs seen o hd hs no hc _ ih =>
    intro cs hf
    cases cs with
    | nil => unfold endOf; exact ⟨_, hd.runs (.needsChoice hs), rfl, rfl⟩
    | cons ch' cs =>
      unfold endOf
      rcases hf with hf | ⟨rfl, hf⟩
      · rw [hf]; exact ⟨_, hd.runs (.invalidChoice hs (no _ hf)), rfl, rfl⟩
      · have ok : allowed ch' = true := by
          cases ha : allowed ch' with
          | true => rfl
          | false => rw [no _ ha] at hc; cases hc
        rw [ok]
        obtain ⟨r, hr, hh, ho⟩ := ih cs hf
        exact ⟨r, hd.runs (.choice (Step_of_needs hs hc) hr), hh, ho⟩

/-- What is told from the place `j` on, `n` times. -/
def giving {C : Type} (ans : Nat → C) (j n : Nat) : List C := (List.range' j n).map ans

theorem giving_succ {C : Type} (ans : Nat → C) (j n : Nat) : giving ans j (n + 1) = ans j :: giving ans (j + 1) n := rfl

/-- The choices of a list, and after the first that isn't allowed, or after its end, always the same one. -/
def goOn (allowed : S.H.Choice → Bool) (always : S.H.Choice) : List S.H.Choice → Nat → S.H.Choice
  | [], _ => always
  | ch :: cs, i => match allowed ch with
    | false => always
    | true => match i with
      | 0 => ch
      | i + 1 => goOn allowed always cs i

theorem goOn_allowed {always : S.H.Choice} (ha : allowed always = true) : ∀ (cs : List S.H.Choice) (i : Nat), allowed (goOn allowed always cs i) = true
  | [], _ => ha
  | ch :: cs, i => by
    unfold goOn
    cases h : allowed ch with
    | false => exact ha
    | true => cases i with
      | zero => exact h
      | succ i => exact goOn_allowed ha cs i

theorem follows_goOn {always : S.H.Choice} : ∀ (cs : List S.H.Choice) (n : Nat) (ans : Nat → S.H.Choice) (j : Nat), (∀ i, ans (j + i) = goOn allowed always cs i) → Follows allowed cs (giving ans j n)
  | [], _, _, _, _ => trivial
  | _ :: _, 0, _, _, _ => trivial
  | ch :: cs, n + 1, ans, j, h => by
    rw [giving_succ]
    unfold Follows
    cases ha : allowed ch with
    | false => exact .inl rfl
    | true =>
      refine .inr ⟨?_, follows_goOn (always := always) cs n ans (j + 1) fun i => ?_⟩
      · have := h 0; unfold goOn at this; rw [ha] at this; exact this.symm
      · have := h (i + 1); unfold goOn at this; rw [ha] at this; rw [Nat.add_assoc, Nat.add_comm 1]; exact this

/-- spec 010 FR4: two configurations can stand for each other, when they talk alike whatever they are told. -/
theorem interchangeable_of_talks {c₁ c₂ : Config M S.H} {always : S.H.Choice} (ha : allowed always = true)
    (h : ∀ ans : Nat → S.H.Choice, (∀ i, allowed (ans i) = true) → ∃ n seen o, Talks S allowed c₁ (giving ans 0 n) seen o ∧ Talks S allowed c₂ (giving ans 0 n) seen o) :
    S.Interchangeable c₁ c₂ := by
  have both (cs : List S.H.Choice) : ∃ how o, S.Ends c₁ cs how o ∧ S.Ends c₂ cs how o ∧ how.known = true := by
    obtain ⟨n, seen, o, h₁, h₂⟩ := h (goOn allowed always cs) (goOn_allowed ha cs)
    have hf := follows_goOn (allowed := allowed) (always := always) cs n (goOn allowed always cs) 0 fun i => by rw [Nat.zero_add]
    exact ⟨_, _, h₁.end cs hf, h₂.end cs hf, (endOf_known cs _ seen o).1⟩
  have never {c : Config M S.H} {cs : List S.H.Choice} {how : Outcome} {o : Shown} (h : S.Ends c cs how o) : ¬S.Forever c cs := let ⟨_, hr, _⟩ := h; not_forever hr
  exact {
    same := {
      ends := fun cs how o => by
        obtain ⟨how', o', h₁, h₂, _⟩ := both cs
        exact ⟨fun h => by obtain ⟨rfl, rfl⟩ := h.unique h₁; exact h₂, fun h => by obtain ⟨rfl, rfl⟩ := h.unique h₂; exact h₁⟩
      forever := fun cs => let ⟨_, _, h₁, h₂, _⟩ := both cs; iff_of_false (never h₁) (never h₂)
      log₁ := fun cs hf => let ⟨_, _, h₁, _, _⟩ := both cs; absurd hf (never h₁)
      log₂ := fun cs hf => let ⟨_, _, _, h₂, _⟩ := both cs; absurd hf (never h₂) }
    known := fun cs how o he => by
      obtain ⟨how', o', h₁, _, hk⟩ := both cs
      obtain ⟨rfl, rfl⟩ := he.unique h₁
      exact hk }

end Facts.ScriptRun
