import Facts.Filling

/-!
# Whether two stacks of activations are the same

An activation has nodes of the script's syntax tree in its locals, and such a node is as large as the part of the script below it. In a page with a large library a run is
inside hundreds of activations, so a comparison of two stacks would go through the library's tree hundreds of times. Nearly always the two nodes are one object in memory.
Here that is looked at first, and it makes no difference for the answer (`sameFrames_iff`).
-/

namespace Facts

open Ecma Ecma.Machine

variable {S : Sorts} [DecidableEq S.Number] [DecidableEq S.BigInt] [DecidableEq S.Str]

/-- Whether two trees are the same. -/
def isSameTree (n m : ParseNode) : Bool := withPtrEq n m (fun _ => decide (n = m)) (by rintro rfl; simp)

theorem isSameTree_iff {n m : ParseNode} : isSameTree n m = true ↔ n = m := by simp only [isSameTree, withPtrEq, decide_eq_true_eq]

mutual
/-- Whether two values are the same. -/
def sameVal : Val S → Val S → Bool
  | .node t n, w => match w with
    | .node u m => Nat.beq t u && isSameTree n m
    | _ => false
  | .completion t v v', w => match w with
    | .completion u x x' => Nat.beq t u && (sameVal v x && sameVal v' x')
    | _ => false
  | .closure a vs, w => match w with
    | .closure b ws => Nat.beq a b && sameVals vs ws
    | _ => false
  | v, w => decide (v = w)
/-- Whether two lists of values are the same. -/
def sameVals : List (Val S) → List (Val S) → Bool
  | [], [] => true
  | v :: vs, w :: ws => sameVal v w && sameVals vs ws
  | _, _ => false
end

mutual
theorem sameVal_iff : ∀ {v w : Val S}, sameVal v w = true ↔ v = w
  | .node t n, w => by
    unfold sameVal
    cases w <;> simp [isSameTree_iff]
  | .completion t v v', w => by
    unfold sameVal
    cases w <;> simp [sameVal_iff (v := v), sameVal_iff (v := v')]
  | .closure a vs, w => by
    unfold sameVal
    cases w <;> simp [sameVals_iff (vs := vs)]
  | .undefined, _ | .null, _ | .bool _, _ | .str _, _ | .sym _, _ | .num _, _ | .big _, _ | .obj _, _ | .math _, _ | .enum _, _ | .list _, _ | .record _, _ | .alg _, _ | .text _, _ | .real _, _
  | .charSet _, _ | .interval _ _ _, _ | .prop _ _, _ | .rest _, _ | .absent, _ => by unfold sameVal; exact decide_eq_true_iff
theorem sameVals_iff : ∀ {vs ws : List (Val S)}, sameVals vs ws = true ↔ vs = ws
  | [], [] => by simp [sameVals]
  | [], _ :: _ => by simp [sameVals]
  | _ :: _, [] => by simp [sameVals]
  | v :: vs, w :: ws => by simp [sameVals, sameVal_iff (v := v), sameVals_iff (vs := vs)]
end

/-- Whether two activations are the same. -/
def sameFrame : Frame S → Frame S → Bool
  | .alg a pc L d, .alg b qc M e => Nat.beq a b && (Nat.beq pc qc && (decide (d = e) && sameVals L.toList M.toList))
  | .resumed c d, .resumed c' d' => Nat.beq c c' && Nat.beq d d'
  | _, _ => false

theorem sameFrame_iff {f g : Frame S} : sameFrame f g = true ↔ f = g := by
  cases f <;> cases g <;> simp [sameFrame, sameVals_iff, Array.toList_inj, and_comm]

/-- Whether two stacks are the same. -/
def sameFrames : List (Frame S) → List (Frame S) → Bool
  | [], [] => true
  | f :: fs, g :: gs => sameFrame f g && sameFrames fs gs
  | _, _ => false

theorem sameFrames_iff : ∀ {fs gs : List (Frame S)}, sameFrames fs gs = true ↔ fs = gs
  | [], [] => by simp [sameFrames]
  | [], _ :: _ => by simp [sameFrames]
  | _ :: _, [] => by simp [sameFrames]
  | f :: fs, g :: gs => by simp [sameFrames, sameFrame_iff, sameFrames_iff (fs := fs)]

end Facts
