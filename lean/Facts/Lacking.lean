import Facts.Step
import Facts.Summary

/-!
# What is lacking for the next step

A run with unknowns stops where it would have to know more. Here is what that is: the value of an operation for some arguments, such as the sum of the count and 1, or whether the
count is less than 10. With a term for that, or with an answer, the run goes on from there. So whoever makes a tree of `Facts.Cases` can follow a run and ask this where it stops
(spec 025 FR6). Nothing is proved of it, since what is made with it is checked.
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model}

/-- The value of an operation that would have to be known. -/
abbrev Lacks (S : Sorts) := Option (Op × List (Val S))

def Told.lacks {S : Sorts} {α : Type} : Told S α → Lacks S
  | .ok _ => none
  | .error q => q

mutual
/-- What is lacking for an expression. -/
def Knowledge.lacksFor (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) (σ : M.Store) : Exp → Lacks M.toSorts
  | .list es | .record _ _ es | .childNodes es => K.lacksForOne E L σ es
  | .byValue p es => K.lacksForOne E L σ es <|> match K.evalArgs E L es σ with
    | .ok vs σ =>
      let vs := if !countsByValue p vs || vs.all K.counts then operands p vs else []
      if vs.isEmpty || K.readsAll σ p vs then none else (K.ofUnknowns σ p vs).lacks
    | .fail _ _ => none
  | .field e _ | .elements e | .asCompletion e => K.lacksFor E L σ e
  | .index e i => K.lacksFor E L σ e <|> K.lacksFor E L σ i
  | .prim p es => K.lacksForOne E L σ es <|> match K.evalArgs E L es σ with
    | .ok vs σ => if K.readsAll σ p vs then none else (K.ofUnknowns σ p vs).lacks
    | .fail _ _ => none
  | .same how a b => K.lacksFor E L σ a <|> K.lacksFor E L σ b <|> match K.evalAll E L [a, b] σ with
    | .ok [v, w] _ => (K.compared how v w).lacks
    | _ => none
  | .var _ | .lit _ | .closure .. | .parse .. | .earlyErrors _ => none
/-- What is lacking for the first of some expressions that lacks something. -/
def Knowledge.lacksForOne (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) (σ : M.Store) : List Exp → Lacks M.toSorts
  | [] => none
  | e :: es => K.lacksFor E L σ e <|> K.lacksForOne E L σ es
end

mutual
/-- What is lacking for a condition that has no answer. -/
def Knowledge.lacksToTest (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) (σ : M.Store) : Test → Lacks M.toSorts
  | .is a b => K.lacksForOne E L σ [a, b] <|> match K.evalAll E L [a, b] σ with
    | .ok [v, w] _ => (K.isIt v w).lacks
    | _ => none
  | .isOneOf a bs => K.lacksForOne E L σ (a :: bs) <|> match K.evalAll E L (a :: bs) σ with
    | .ok (v :: ws) _ => (K.isOneOf v ws).lacks
    | _ => none
  | .contains xs x => K.lacksForOne E L σ [xs, x] <|> match K.evalAll E L [xs, x] σ with
    | .ok [.list r, v] σ => (K.isOneOf v (M.elems σ r)).lacks
    | _ => none
  | .compare op a b => K.lacksForOne E L σ [a, b] <|> match K.evalAll E L [a, b] σ with
    | .ok [v, w] _ => (K.inThisOrder op v w).lacks
    | _ => none
  | .not c => K.lacksToTest E L σ c
  | .and cs | .or cs => K.lacksToTestOne E L σ cs
  | .implies c d => match K.test E L c σ with
    | .ok _ σ => K.lacksToTest E L σ d
    | .fail _ _ => K.lacksToTest E L σ c
  | .isByValue a bs => K.lacksForOne E L σ (a :: bs) <|> match K.evalAll E L (a :: bs) σ with
    | .ok (v :: ws) _ => (K.isOneOfByValue v ws).lacks
    | _ => none
  | .containsByValue xs x => K.lacksForOne E L σ [xs, x] <|> match K.evalAll E L [xs, x] σ with
    | .ok [.list r, v] σ => (K.isOneOfByValue v (M.elems σ r)).lacks
    | _ => none
  | .compareByValue op a b => K.lacksForOne E L σ [a, b] <|> match K.evalAll E L [a, b] σ with
    | .ok [v, w] _ => (K.inThisOrder op v w).lacks
    | _ => none
  | .isA e t => K.lacksFor E L σ e <|> match K.eval E L e σ with
    | .ok v σ => (K.isOf E σ t v).lacks
    | .fail _ _ => none
  | .isPresent e | .hasField e _ | .hasSlot e _ | .hasInternalMethod e _ | .isInstanceOf e _ | .isAByValue e _ => K.lacksFor E L σ e
  | .pred p es => K.lacksForOne E L σ es <|> match K.evalAll E L es σ with
    | .ok vs σ => if K.clears vs then none else (K.asksUnknown σ p vs).lacks
    | .fail _ _ => none
/-- What is lacking for the first of some conditions that has no answer. -/
def Knowledge.lacksToTestOne (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) (σ : M.Store) : List Test → Lacks M.toSorts
  | [] => none
  | c :: cs => match K.test E L c σ with
    | .ok _ σ => K.lacksToTestOne E L σ cs
    | .fail _ _ => K.lacksToTest E L σ c
end

/-- What is lacking for the first of some elements for which a condition has no answer. -/
def Knowledge.lacksToFind (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) (σ : M.Store) (x : Nat) (c : Test) : List (Value M) → Lacks M.toSorts
  | [] => none
  | v :: vs => match K.test E (setLocal L x v) c σ with
    | .ok _ σ => K.lacksToFind E (setLocal L x v) σ x c vs
    | .fail _ _ => K.lacksToTest E (setLocal L x v) σ c

/-- What is lacking for a call that has a summary. The steps of what is called could still go on without it, but they would ask more. -/
def Knowledge.lacksToCall {H : HostOps M} (K : Knowledge M.toSorts) (ss : List (Summary M)) (P : Machine.Program) (c : Config M H) : Lacks M.toSorts :=
  match c with
  | ⟨.alg alg pc L _ :: fs, cx, ag, σ, _, _⟩ => match fetch P alg pc with
    | some ⟨_, .call _ f args⟩ => match mayHave ss f with
      | true => match K.evalArgs ⟨P, fs, cx, ag⟩ L args σ with
        | .ok vs σ => match K.resolve ⟨P, fs, cx, ag⟩ σ f vs with
          | .ok t => (told ss K t.alg t.args).lacks
          | .error _ => none
        | .fail _ _ => none
      | false => none
    | _ => none
  | _ => none

/-- What is lacking for a step that is refused. -/
def Knowledge.lacksToStep {H : HostOps M} (K : Knowledge M.toSorts) (P : Machine.Program) (c : Config M H) : Lacks M.toSorts :=
  match c with
  | ⟨.alg alg pc L _ :: fs, cx, ag, σ, _, _⟩ =>
    let E : Env M := ⟨P, fs, cx, ag⟩
    match fetch P alg pc with
    | none => none
    | some ⟨_, i⟩ => match i with
      | .eval _ e | .ret e | .returnIfAbrupt _ e | .mustBeNormal _ e => K.lacksFor E L σ e
      | .setField r _ e => K.lacksForOne E L σ [r, e]
      | .setElem l i e => K.lacksForOne E L σ [l, i, e]
      | .act _ args | .call _ _ args => K.lacksForOne E L σ args
      | .branch c _ | .assert c => K.lacksToTest E L σ c
      | .nextSuch x r c _ => match itemsOf (local? L r) with
        | some (vs, _) => K.lacksToFind E L σ x c vs
        | none => none
      | .first x _ xs c _ | .search _ _ x xs c => K.lacksFor E L σ xs <|> match allElements (K.eval E L (.elements xs) σ) with
        | .ok vs σ => K.lacksToFind E L σ x c vs
        | .fail _ _ => none
      | .resume _ c v => K.lacksForOne E L σ [c, v]
      | .suspend _ r v c => K.lacksForOne E L σ [r, v, c]
      | .jump _ | .loop _ | .next .. | .unsupported _ => none
  | _ => none

end Facts
