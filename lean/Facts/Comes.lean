import Ecma.Machine.Run

/-!
# Steps without a choice

The machine goes from one configuration to another and asks for nothing on the way.
-/

namespace Facts

open Ecma Ecma.Machine

/-- The run comes from one configuration to another without a choice. -/
inductive Comes {M : Model} (P : Machine.Program) (H : HostOps M) : Config M H → Config M H → Prop where
  | here {c} : Comes P H c c
  | next {c c' w} (h : step P H c = .next c') (hr : Comes P H c' w) : Comes P H c w

theorem Comes.trans {M : Model} {P : Machine.Program} {H : HostOps M} {a b c : Config M H} (h : Comes P H a b) (h' : Comes P H b c) : Comes P H a c := by
  induction h with
  | here => exact h'
  | next hs _ ih => exact .next hs (ih h')

theorem Comes.runs {M : Model} {P : Machine.Program} {H : HostOps M} {c w : Config M H} (h : Comes P H c w) {cs : List H.Choice} {r : RunResult M H}
    (hr : Runs P H w cs r) : Runs P H c cs r := by
  induction h with
  | here => exact hr
  | next hs _ ih => exact .next (Step_of_next hs) (ih hr)

section
variable {M : Model} {P : Machine.Program} {H : HostOps M}

/-- The run comes from one configuration to another in so many steps, without a choice. -/
inductive ComesIn (P : Machine.Program) (H : HostOps M) : Nat → Config M H → Config M H → Prop where
  | here {c} : ComesIn P H 0 c c
  | next {n c c' w} (h : step P H c = .next c') (hr : ComesIn P H n c' w) : ComesIn P H (n + 1) c w

theorem ComesIn.cast {n m : Nat} {c w : Config M H} (h : ComesIn P H n c w) (e : n = m) : ComesIn P H m c w := e ▸ h

theorem ComesIn.comes {n : Nat} {c w : Config M H} (h : ComesIn P H n c w) : Comes P H c w := by
  induction h with
  | here => exact .here
  | next hs _ ih => exact .next hs ih

theorem comesIn_of {c w : Config M H} (h : Comes P H c w) : ∃ n, ComesIn P H n c w := by
  induction h with
  | here => exact ⟨0, .here⟩
  | next hs _ ih => obtain ⟨n, ih⟩ := ih; exact ⟨n + 1, .next hs ih⟩

theorem ComesIn.trans {n m : Nat} {a b c : Config M H} (h : ComesIn P H n a b) (h' : ComesIn P H m b c) : ComesIn P H (n + m) a c := by
  induction h with
  | here => rw [Nat.zero_add]; exact h'
  | next hs _ ih => rw [Nat.add_right_comm]; exact .next hs (ih h')

theorem ComesIn.run {n : Nat} {c w : Config M H} (h : ComesIn P H n c w) (m : Nat) (cs : List H.Choice) : run (n + m) P H c cs = Machine.run m P H w cs := by
  induction h with
  | here => rw [Nat.zero_add]
  | @next n c c' w hs _ ih => rw [Nat.add_right_comm]; simp only [Machine.run, hs]; exact ih

end

end Facts
