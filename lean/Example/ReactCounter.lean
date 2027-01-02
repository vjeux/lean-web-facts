import Ecma.Meta.Decide
import ReactDom.Client.Events
import ReactDom.Client.Tree.Calls
import ReactDom.Client.Tree.Commit

/-!
# A counter, as a page of React's own functions

`function Counter() { const [n, setN] = useState(0); return <div><a onClick={() => setN(n + 1)}>more</a><Shows count={n} /></div>; }` `function Shows({ count }) { return <p>{count}</p>; }`

Here are these two as a page of `ReactDom/Client`. While one of them renders it leaves the tree of fibers alone (`calm`), whatever React's variables are. That's all that the theorems about a render
and a commit ask of a page. So they hold for this one, and it goes through its whole life with them: the first render, a click by a script, the second render, `root.render(null)`, and the cleanup of
what has gone then. Behind each of these `root.current` shows a tree that is as it has to be (`AtRest`). The stores are those that React's functions give from `createRoot` on.
-/

namespace Example.ReactCounter

open ReactDom ReactDom.Client ReactDom.Client.Tree

/-- `() => setN(n + 1)`, with the values of its variables -/
structure More where
  n : Val
  setN : Val

/-- What the page has of its own: the functions that it has made, by their numbers -/
abbrev Own := List (Nat × More)

def plusOne : Val → Val
  | .number x => .number (x.add (.ofMath (.int 1)))
  | v => v

/-- `<type {...props} />` -/
def jsx (type : Val) (props : List (Units × Val)) : React Own Val := do newObject (.element type none (← newObject (.object props)))

def counter : Val := .obj 0 .function
def shows : Val := .obj 1 .function

/-- What the functions of the page do. `Counter` has the number 0, and `Shows` 1. -/
def says (P : Page Own) (f : Nat) (args : List Val) : React Own Val := do
  match f with
  | 0 =>
    let (n, setN) ← useState P (.number (.ofMath (.int 0)))
    let k := (← get).nextObject
    let more ← newObject .function
    modify fun s => { s with page := (k, ⟨n, setN⟩) :: s.page }
    let children ← newObject (.list [← jsx (.text "a") [("onClick", more), ("children", .text "more")], ← jsx shows [("count", n)]])
    jsx (.text "div") [("children", children)]
  | 1 => jsx (.text "p") [("children", (args.headD .undefined).get "count")]
  | f => match (← get).page.lookup f with
    | some more => P.callVal more.setN [plusOne more.n]
    | none => stops

/-- These can call each other and React's functions, three deep: a click calls `() => setN(n + 1)`, and that calls `setN`. -/
def page : Page Own := pageOf says (fun _ _ => return) 3

/-- **While a component of this page renders, it leaves the tree alone,** whatever React's variables are. -/
theorem calm (f : Nat) (v : Val) (context : Nat) : CalmIn Calm page f v context := calm_page (fun P h g args => by unfold says jsx; quiet_steps [h, quiet_useState h]) 3 v

/-! ## What a render of it does -/

/-- A fiber of one of the kinds that `begun` and `completed` speak of -/
def Known (s : Store Own) (f : Nat) : Prop := ∃ w, s.fibers[f]? = some w ∧ w.tag ∈ [0, 3, 5, 6, 7]

/-- The work of a render, when all its fibers are of these kinds -/
abbrev Renders := Works (fun f s child s' => Gives (beginFiber page f) s child s' ∧ Known s f) (fun f s s' => Completes f s s' ∧ Known s f)

/-- Goes along a row as the loop of a render does: begins each fiber, does what is in it, completes it, and goes on with those behind it. Where the fibers say something else, nothing comes out. -/
def replay : Row → (up : Option Nat) → Store Own → Option (Store Own)
  | .nil, _, s => some s
  | .node f inside behind, up, s => match (beginFiber page f).run.run s with
    | some (.ok child, s₁) => match replay inside (some f) s₁ with
      | some s₂ => match (completeFiber f).run.run s₂ with
        | some (.ok none, s₃) =>
          let known (s : Store Own) (is : FiberNode → Bool) : Bool := (s.fibers[f]?).any fun w => decide (w.tag ∈ [0, 3, 5, 6, 7]) && is w
          let goes := known s (fun _ => child == inside.first) && known s₂ (!overlaps ·.flags 32768) && (s₃.fibers[f]?).any fun w => w.return_ == up && w.sibling == behind.first
          if goes then replay behind up s₃ else none
        | _ => none
      | none => none
    | _ => none

theorem replay_renders : ∀ {r : Row} {up : Option Nat} {s s' : Store Own}, replay r up s = some s' → Renders up r.all r.first s s'
  | .nil, _, _, _, h => by cases h; exact .nil
  | .node f inside behind, up, s, s', h => by
    rw [replay] at h
    split at h
    · next child s₁ begins =>
      split at h
      · next s₂ does =>
        split at h
        · next s₃ completes =>
          dsimp only at h
          split at h
          · next fits =>
            simp only [Bool.and_eq_true] at fits
            obtain ⟨⟨a, b⟩, c⟩ := fits
            obtain ⟨w, hw, a⟩ := (Option.any_eq_true _ _).1 a
            obtain ⟨v, hv, b⟩ := (Option.any_eq_true _ _).1 b
            obtain ⟨u, hu, c⟩ := (Option.any_eq_true _ _).1 c
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at a b c
            obtain ⟨tag, rfl⟩ := a
            exact .node ⟨begins, w, hw, tag⟩ (replay_renders does) ⟨⟨⟨v, hv, b.2⟩, completes⟩, v, hv, b.1⟩ hu c.1 (c.2 ▸ replay_renders h)
          · cases h
        · cases h
      · cases h
    · cases h

/-- Whether these fibers have this row -/
def has (fs : Array FiberNode) : Row → Bool
  | .nil => true
  | .node f inside behind => (fs[f]?).any (fun w => w.child == inside.first && w.sibling == behind.first) && has fs inside && has fs behind

theorem has_stands {fs : Array FiberNode} : ∀ {r : Row}, has fs r = true → Stands fs r
  | .nil, _ => trivial
  | .node f inside behind, h => by
    simp only [has, Bool.and_eq_true] at h
    obtain ⟨⟨h, i⟩, b⟩ := h
    obtain ⟨w, hw, h⟩ := (Option.any_eq_true _ _).1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨⟨w, hw, h⟩, has_stands i, has_stands b⟩

/-- Whether each fiber has its node, and is of one of the kinds that are described as yet -/
def good (fs : Array FiberNode) : Bool := fs.toList.all fun w => decide ((w.stateNode.isSome ∨ w.tag ∈ [0, 3, 7]) ∧ w.tag ∈ [0, 3, 5, 6, 7])

/-! ## From one tree to the next -/

/-- What is there behind `x`, when that comes to its end -/
def behind {α : Type} (x : React Own α) (s : Store Own) : Store Own := match x.run.run s with
  | some (.ok _, s) => s
  | _ => s

/-- All that `Rest` says something of -/
def seen (s : Store Own) : Array FiberNode × Nat × Nat × Lanes := (s.fibers.map FiberNode.still, s.root.current, s.pendingEffectsStatus, s.pendingEffectsLanes)

/-- The page is at rest, with the row `r` in the root `f`. Nothing is asked of its own variables. -/
def AtRest (f : Nat) (r : Row) (s : Store Own) : Prop := ∃ fs, Rest (fun _ => True) page f r fs s

/-- It stays so while nothing changes but lanes. -/
theorem AtRest.same {s e : Store Own} {f : Nat} {r : Row} (rest : AtRest f r s) (same : seen e = seen s) : AtRest f r e := by
  simp only [seen, Prod.mk.injEq] at same
  exact rest.imp fun _ h => h.asWas trivial (asWas_iff.2 same.1) same.2.1 same.2.2

/-- A render in these lanes and its commit lead from `s` to `e`, along the row `r` in the root `g`. `c` is the root that is shown before. The loop begins with `s₁` and leaves `s₂`. All these stores
are written out, so the kernel can compute whether this is true. -/
structure Leads (lanes : Lanes) (s : Store Own) (c g : Nat) (r : Row) (e : Store Own) (s₁ := behind (do modify ({ · with executionContext := 2 }); prepareFreshStack lanes) s)
    (s₂ := (replay (.node g r .nil) none s₁).getD s) : Prop where
  begins : Gives (createWorkInProgress c .null) s g (s.put (behind (createWorkInProgress c .null) s).fibers)
  lanes_only : s₁.fibers.map FiberNode.still = (behind (createWorkInProgress c .null) s).fibers.map FiberNode.still
  works : ((replay (.node g r .nil) none s₁).isSome && good s₂.fibers && has s₂.fibers (.node g r .nil) && s₂.root.current == c && s₂.pendingEffectsStatus == 0) = true
  commits : Gives (commitRoot page (return) g lanes) { s₂ with executionContext := 0 } () (behind (commitRoot page (return) g lanes) { s₂ with executionContext := 0 })
  ends : seen e = seen (behind (commitRoot page (return) g lanes) { s₂ with executionContext := 0 })

/-- **From one tree to the next** -/
theorem AtRest.next {s e : Store Own} {c g : Nat} {r r' : Row} {lanes : Lanes} (rest : AtRest c r s) (h : Leads lanes s c g r' e) : AtRest g r' e := by
  obtain ⟨_, rest⟩ := rest
  obtain ⟨begins, lanes_only, works, commits, ends⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at works
  obtain ⟨⟨⟨⟨does, fits⟩, shape⟩, current⟩, effects⟩ := works
  obtain ⟨s₂, work⟩ := Option.isSome_iff_exists.1 does
  rw [work, Option.getD_some] at fits shape current effects commits ends
  have all (f : Nat) (w : FiberNode) (hw : s₂.fibers[f]? = some w) := of_decide_eq_true (List.all_eq_true.1 fits w (Array.mem_toList_iff.2 (Array.mem_of_getElem? hw)))
  have start : Between (fun _ => True) c (· = s₂.fibers) { s₂ with executionContext := 0 } := ⟨trivial, current, effects, rfl⟩
  obtain ⟨f, r₂, fs, ⟨rfl, rfl⟩, rest⟩ := rest.next (G := fun f r₂ _ => f = g ∧ r₂ = r') calm_leaves
    (fun ⟨run, w, hw, tag⟩ p ready nodup => (begun calm_leaves p hw ready nodup tag (fun _ => calm _ _ _) run).1)
    (fun ⟨run, v, hv, tag⟩ p hw child st nodup => by
      cases hw.symm.trans hv
      exact (completed calm_leaves p hw (by simp only [List.mem_cons, List.not_mem_nil, or_false] at tag ⊢; omega) child st nodup run).1)
    (fun _ _ _ _ => trivial) (.pure fun _ i => i) begins (asWas_iff.2 lanes_only) (replay_renders work) (fun f _ w hw => (all f w hw).1.imp_right (by simp; grind))
    (fun t => commit_calm page (fun _ _ _ _ => trivial) lanes t fun f w hw => by have := (all f w hw).2; simp at this ⊢; omega)
    (fun r₂ shown => ⟨rfl, by cases Stands.unique shown.stands (has_stands shape) rfl; rfl⟩) start commits
  exact AtRest.same ⟨fs, rest⟩ ends

/-! ## Its whole life -/

/-- `createRoot(container)`. The two components are the functions 0 and 1. -/
def created : Store Own := { createRoot [] with nextObject := 2 }
/-- `root.render(<Counter />)`, and the microtask behind it. React has asked for a task. -/
def asked : Store Own := behind (do render (← jsx counter []); runMicrotasks page) created
/-- That task, with the first render and its commit -/
def first : Store Own := behind (performWorkUntilDeadline page) asked
/-- A script clicks at "more", whose node is 1. The handler has called `setN(1)`, and nothing is rendered yet. -/
def clicked : Store Own := behind (click page 1 false) first
/-- The microtask behind the click, with the second render and its commit -/
def second : Store Own := behind (runMicrotasks page) clicked
/-- `root.render(null)`, in the same way -/
def leaves : Store Own := behind (do render .null; runMicrotasks page) second
def left : Store Own := behind (performWorkUntilDeadline page) leaves
/-- What has gone is cleaned up in a task of its own. -/
def cleaned : Store Own := behind (performWorkUntilDeadline page) left

-- All of this comes to its end.
example : Gives (do render (← jsx counter []); runMicrotasks page) created () asked := by unfold Gives; kernel_computes
example : Gives (performWorkUntilDeadline page) asked () first := by unfold Gives; kernel_computes
example : Gives (click page 1 false) first () clicked := by unfold Gives; kernel_computes
example : Gives (runMicrotasks page) clicked () second := by unfold Gives; kernel_computes
example : Gives (do render .null; runMicrotasks page) second () leaves := by unfold Gives; kernel_computes
example : Gives (performWorkUntilDeadline page) leaves () left := by unfold Gives; kernel_computes
example : Gives (performWorkUntilDeadline page) left () cleaned := by unfold Gives; kernel_computes

/-- `<div>` in `Counter`, with `<a>` and `<Shows>` in it, and `<p>` in that one: the fibers from `f` on, in the order in which a render makes them -/
def tree (f : Nat) : Row := .node f (.node (f + 1) (.node (f + 2) .nil (.node (f + 3) (.node (f + 4) .nil .nil) .nil)) .nil) .nil

/-- Each equation is computed. -/
macro "computes" : tactic => `(tactic| exact ⟨by unfold Gives; kernel_computes, by kernel_computes, by kernel_computes, by unfold Gives; kernel_computes, by kernel_computes⟩)

theorem created_rests : AtRest 0 .nil created := ⟨_, Shown.rest (s := created) (createRoot_shown ([] : Own)) trivial rfl rfl⟩
/-- Behind the first render its tree is shown, in the other fiber of the root. -/
theorem first_rests : AtRest 1 (tree 2) first := (created_rests.same (e := asked) (by kernel_computes)).next (lanes := 32) (by computes)
/-- The click leaves that tree as it is. Behind it the second one is shown, in the first fiber of the root again. Each part has two fibers now. -/
theorem second_rests : AtRest 0 (tree 7) second := (first_rests.same (e := clicked) (by kernel_computes)).next (lanes := 2) (by computes)
/-- Nothing is shown any more. What has gone is still to be cleaned up (5). -/
theorem left_rests : AtRest 1 .nil left ∧ left.pendingEffectsStatus = 5 := ⟨(second_rests.same (e := leaves) (by kernel_computes)).next (lanes := 32) (by computes), by kernel_computes⟩
/-- And so it is when that's done. -/
theorem cleaned_rests : AtRest 1 .nil cleaned := by
  have run : Gives (flushPassiveEffects page (return)) left true (behind (flushPassiveEffects page (return)) left) := by unfold Gives; kernel_computes
  obtain ⟨fs, rest⟩ := left_rests.1
  obtain ⟨⟨_, _, _, ⟨rfl, rfl⟩, rest⟩, -⟩ := flushPassiveEffects_rests (G := fun f r _ => f = 1 ∧ r = .nil) (fun _ _ _ _ => trivial) (.pure fun _ i => i) _ _ _ ⟨1, .nil, fs, ⟨rfl, rfl⟩, rest⟩ run
  exact AtRest.same ⟨_, rest⟩ (by kernel_computes)

-- So behind the click and its render `root.current` shows this tree, and it's as it has to be (`Shown`).
example : Shown second.fibers second.root.current (tree 7) := by
  obtain ⟨_, h⟩ := second_rests
  rw [h.current]; exact h.shown

end Example.ReactCounter
