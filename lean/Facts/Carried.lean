import Lean.Elab.Command
import Facts.Bytes
import Facts.Contexts
import Facts.Garbage
import Facts.Numbers
import Facts.Objects
import Facts.Patterns
import Facts.Strings

/-!
# The primitives carry over

What stands for each of lean-web's primitives in a run with unknowns: mostly the primitive itself, when no unknown is in its arguments (`Carries`), or when a check says yes, too
(`CarriesIf`). The table is made from the theorems of `Facts.Prims`, and it has to have all primitives: a new one of lean-web stops the build until it has its theorem
(spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

/-! ## The checks say yes where nothing is unknown -/

section
variable {M : Model} (E : Env M) (args : List (Value M)) (σ : M.Store)

theorem knowsOperator_nothing : knowsOperator .nothing E args σ = true := by rw [knowsOperator, isHidden_none]; rfl

theorem hasClearRecords_nothing : hasClearRecords .nothing E args σ = true := List.all_eq_true.2 fun v _ => clearRecord_nothing v

theorem hasClearLists_nothing : hasClearLists .nothing E args σ = true := List.all_eq_true.2 fun v _ => by split <;> first | exact clears_none _ | rfl

theorem makesReal_nothing : makesReal .nothing E args σ = true := by
  unfold makesReal
  split
  · split <;> first | exact clear_none _ | rfl
  · rfl

theorem tellsFirst_nothing : tellsFirst .nothing E args σ = true := by
  unfold tellsFirst
  split <;> first | exact amongIn_nothing _ _ _ | rfl

theorem tellsElements_nothing : tellsElements .nothing E args σ = true := by
  unfold tellsElements
  split
  · exact List.all_eq_true.2 fun _ _ => by rw [sameIn_nothing]; rfl
  · rfl

theorem tellsKeys_nothing : tellsKeys .nothing E args σ = true := by
  unfold tellsKeys
  split
  · split
    · rw [knowsRows_nothing, Bool.true_and]; exact List.all_eq_true.2 fun row _ => by cases row.2 <;> rfl
    · rfl
  · rfl

theorem hasClearKeys_nothing : hasClearKeys .nothing E args σ = true := by
  unfold hasClearKeys
  split <;> first | exact clears_none _ | rfl

theorem saysKeys_nothing : saysKeys .nothing E args σ = true := by unfold saysKeys; split <;> rfl

theorem saysBinding_nothing : saysBinding .nothing E args σ = true := by unfold saysBinding; split <;> rfl

theorem saysProperty_nothing : saysProperty .nothing E args σ = true := by unfold saysProperty; split <;> first | exact saysKey_nothing _ _ | rfl

theorem makesSymbol_nothing : makesSymbol .nothing E args σ = true := by
  unfold makesSymbol
  split <;> rfl

theorem hasClearName_nothing : hasClearName .nothing E args σ = true := by
  unfold hasClearName
  split <;> first | (rw [clear_none, isHidden_none]; rfl) | rfl

theorem knowsDiscarded_nothing : knowsDiscarded .nothing E args σ = true := List.all_eq_true.2 fun _ _ => hasKind_none _

theorem knowsScripts_nothing : knowsScripts .nothing E args σ = true := by
  unfold knowsScripts
  generalize E.context = cs
  induction cs with
  | nil => rfl
  | cons c cs ih => unfold Knowledge.knowsScript; split <;> first | exact ih | exact hasKind_none _

theorem knowsCells_nothing : knowsCells .nothing E args σ = true := by
  unfold knowsCells
  split
  · exact List.all_eq_true.2 fun _ _ => by split <;> rw [isHidden_none] <;> rfl
  · rfl

theorem hasFields_nothing : hasFields .nothing E args σ = true := by
  unfold hasFields
  split
  · rw [Knowledge.knowsAsked, isHidden_none]; rfl
  · rfl

theorem tellsComponent_nothing : tellsComponent .nothing E args σ = true := by unfold tellsComponent; split <;> rfl

theorem tellsNamed_nothing : tellsNamed .nothing E args σ = true := by unfold tellsNamed; split <;> first | rfl | (split <;> rfl)

theorem tellsAllFields_nothing : tellsAllFields .nothing E args σ = true := by unfold tellsAllFields; split <;> rfl

theorem tellsOrder_nothing : tellsOrder .nothing E args σ = true := by unfold tellsOrder; split <;> rfl

theorem tellsIntrinsic_nothing : tellsIntrinsic .nothing E args σ = true := by unfold tellsIntrinsic; split <;> rfl

theorem tellsPropertyName_nothing : tellsPropertyName .nothing E args σ = true := by unfold tellsPropertyName; split <;> first | rfl | (split <;> rfl)

theorem tellsGlobal_nothing : tellsGlobal .nothing E args σ = true := by unfold tellsGlobal; split <;> first | rfl | (split <;> rfl)

end

/-- The theorem that a check says yes where nothing is unknown. A new check needs its own here. -/
macro "says_yes" : tactic => `(tactic| first
  | exact fun _ _ _ => rfl
  | exact knowsOperator_nothing
  | exact hasClearRecords_nothing
  | exact hasClearLists_nothing
  | exact makesReal_nothing
  | exact tellsFirst_nothing
  | exact tellsElements_nothing
  | exact tellsKeys_nothing
  | exact hasClearKeys_nothing
  | exact saysKeys_nothing
  | exact saysBinding_nothing
  | exact saysProperty_nothing
  | exact makesSymbol_nothing
  | exact hasClearName_nothing
  | exact knowsDiscarded_nothing
  | exact knowsScripts_nothing
  | exact knowsCells_nothing
  | exact hasFields_nothing
  | exact tellsComponent_nothing
  | exact tellsNamed_nothing
  | exact tellsAllFields_nothing
  | exact tellsOrder_nothing
  | exact tellsIntrinsic_nothing
  | exact tellsPropertyName_nothing
  | exact tellsGlobal_nothing)

/-- What stands for a primitive in a run with unknowns, and the proof that it can. -/
structure Carried (M : Model) (p : Env M → List (Value M) → M.Store → Res M (Value M)) where
  run : Stand M
  proof : StandsFor run p

open Lean Meta Elab Command in
/-- Defines `carried`: for each primitive the theorem in `Facts.Prims` with the name of its function. -/
elab "carried_table" : command => do
  let .inductInfo info ← getConstInfo ``Ecma.Notation.Prim | throwError "not an inductive type"
  let mut arms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for c in info.ctors do
    let function ← liftTermElabM <| withLocalDeclD `M (mkConst ``Ecma.Model) fun M => do
      let e ← mkAppOptM ``Ecma.Machine.Prim.run #[M, mkConst c]
      let some e ← unfoldDefinition? e | return none
      return (← whnfCore e).getAppFn.constName?
    let some function := function | throwError "{c} has no function"
    let proof := `Facts.Prims ++ function.componentsRev.head!
    let some known := (← getEnv).find? proof | throwError "{c} has no theorem: {proof}"
    let states (what : Lean.Name) : Bool := (known.type.find? (·.isConstOf what)).isSome
    let term ← if states ``StandsFor then `($(mkIdent proof))
      else if states ``CarriesIf then `(CarriesIf.stands $(mkIdent proof) (by says_yes))
      else if states ``FollowsOperator then `(CarriesIf.stands (FollowsOperator.carries $(mkIdent proof)) (by says_yes))
      else if states ``Carries then `(CarriesIf.stands (Carries.always $(mkIdent proof)) (by says_yes))
      else `(CarriesIf.stands (Carries.always (Follows.carries $(mkIdent proof))) (by says_yes))
    arms := arms.push (← `(Lean.Parser.Term.matchAltExpr| | $(mkIdent c) => ⟨_, $term⟩))
  let name := mkIdent `carried
  elabCommand (← `(/-- What stands for each primitive in a run with unknowns. -/
    def $name (M : Model) : (p : Ecma.Notation.Prim) → Carried M (Prim.run p) $arms:matchAlt*))

carried_table

/-! ## Where nothing is unknown -/

variable {M : Model} {E : Env M} {σ : M.Store}

theorem itself_nothing {check : Check M} {p : Env M → List (Value M) → M.Store → Res M (Value M)} {args : List (Value M)} (hc : check Knowledge.nothing E args σ = true) :
    itself check p Knowledge.nothing E args σ = p E args σ := by
  unfold itself; rw [clears_none, hc]; rfl

/-- spec 020 FR2: no check says no to a run without unknowns: there each primitive stands for itself. (In the place of `garbage` is the same search, with nothing to leave
out.) -/
theorem carried_nothing (p : Notation.Prim) (hp : p ≠ .garbage) (args : List (Value M)) : (carried M p).run Knowledge.nothing E args σ = Prim.run p E args σ := by
  cases p <;> first
    | exact absurd rfl hp
    | exact itself_nothing (check := fun _ _ _ _ => true) rfl
    | exact itself_nothing (knowsOperator_nothing _ _ _)
    | exact itself_nothing (hasClearRecords_nothing _ _ _)
    | exact itself_nothing (hasClearLists_nothing _ _ _)
    | exact itself_nothing (makesReal_nothing _ _ _)
    | exact itself_nothing (tellsFirst_nothing _ _ _)
    | exact itself_nothing (tellsElements_nothing _ _ _)
    | exact itself_nothing (tellsKeys_nothing _ _ _)
    | exact itself_nothing (hasClearKeys_nothing _ _ _)
    | exact itself_nothing (saysKeys_nothing _ _ _)
    | exact itself_nothing (saysBinding_nothing _ _ _)
    | exact itself_nothing (saysProperty_nothing _ _ _)
    | exact itself_nothing (makesSymbol_nothing _ _ _)
    | exact itself_nothing (hasClearName_nothing _ _ _)
    | exact itself_nothing (knowsDiscarded_nothing _ _ _)
    | exact itself_nothing (knowsScripts_nothing _ _ _)
    | exact itself_nothing (knowsCells_nothing _ _ _)
    | exact itself_nothing (hasFields_nothing _ _ _)
    | exact itself_nothing (tellsComponent_nothing _ _ _)
    | exact itself_nothing (tellsNamed_nothing _ _ _)
    | exact itself_nothing (tellsAllFields_nothing _ _ _)
    | exact itself_nothing (tellsOrder_nothing _ _ _)
    | exact itself_nothing (tellsIntrinsic_nothing _ _ _)
    | exact itself_nothing (tellsPropertyName_nothing _ _ _)
    | exact itself_nothing (tellsGlobal_nothing _ _ _)
    | rfl

end Facts
