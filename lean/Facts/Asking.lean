import Facts.Comes
import Facts.Step

/-!
# What a step asks of the activations below its own

Nearly all steps read nothing of the activations below their own. A few do: ResolveBinding looks for the Parse Node that is being evaluated, and a text that is parsed can be that of a
direct `eval`. `Asked` lists what they ask, and `instrAsks` finds in the code who asks it. Where the activations of a piece of a run don't tell, `quietAbout` looks for those below it that
could make a difference (spec 020 FR5).

`Sees` says that two lists of activations give the same answer to a question. They can be those of two programs: one that leaves an algorithm open, such as the sort, which the standard
leaves to an engine, and one that has any steps for it (`Stands`).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

/-! ## What a step asks of the activations below its own -/

/-- A question that a step has about the activations below its own. -/
inductive Asked where
  /-- Which Parse Node is being evaluated? -/
  | node
  /-- Is this BigInt wanted by an operator of the script? For these an engine knows before it computes that it has no room. -/
  | operator
  /-- Is this text that of a direct `eval` in strict mode code? -/
  | strictEval
  /-- Is it that of a direct `eval`? -/
  | directEval
  /-- Is JSON.parse evaluating this? -/
  | json
  /-- Is this array being joined? -/
  | joined
  /-- Is a TypedArray being sorted? -/
  | sorted
  /-- Is `toSorted` making its copy? -/
  | copied
  /-- Is this the environment of a catch clause? -/
  | caught
  /-- What is garbage? Nothing that an activation has is. -/
  | garbage
deriving DecidableEq, Repr

/-- What a primitive asks. -/
def primAsks : Notation.Prim → Asked → Bool
  | .evaluatedNode, .node | .garbage, .garbage => true
  | .add, .operator | .sub, .operator | .mul, .operator | .pow, .operator => true
  | _, _ => false

/-- What a predicate asks. -/
def predAsks : Notation.Pred → Asked → Bool
  | .isDirectEval, .directEval | .isForParseJSON, .json | .isBeingJoined, .joined | .isSortingTypedArray, .sorted | .isSortingCopy, .copied | .isForCatchClause, .caught => true
  | _, _ => false

mutual
/-- What an expression asks. -/
def expAsks (q : Asked) : Exp → Bool
  | .var _ | .lit _ | .closure _ _ => false
  | .list es | .record _ _ es | .childNodes es => allAsk q es
  | .field e _ | .elements e | .asCompletion e | .earlyErrors e => expAsks q e
  | .index a b | .same _ a b => expAsks q a || expAsks q b
  | .parse a b => q == .strictEval || (expAsks q a || expAsks q b)
  | .prim p es | .byValue p es => primAsks p q || allAsk q es
/-- What one of some expressions asks. -/
def allAsk (q : Asked) : List Exp → Bool
  | [] => false
  | e :: es => expAsks q e || allAsk q es
end

mutual
/-- What a condition asks. -/
def testAsks (q : Asked) : Test → Bool
  | .is a b | .compare _ a b | .contains a b | .compareByValue _ a b | .containsByValue a b => allAsk q [a, b]
  | .isOneOf a bs | .isByValue a bs => allAsk q (a :: bs)
  | .isA a _ | .hasField a _ | .hasSlot a _ | .hasInternalMethod a _ | .isInstanceOf a _ | .isAByValue a _ => expAsks q a
  | .isPresent a => allAsk q [a]
  | .not c => testAsks q c
  | .and cs | .or cs => testsAsk q cs
  | .implies c d => testAsks q c || testAsks q d
  | .pred p es => predAsks p q || allAsk q es
/-- What one of some conditions asks. -/
def testsAsk (q : Asked) : List Test → Bool
  | [] => false
  | c :: cs => testAsks q c || testsAsk q cs
end

/-- What an instruction asks. -/
def instrAsks (q : Asked) : Instr → Bool
  | .eval _ e | .ret e | .returnIfAbrupt _ e | .mustBeNormal _ e => expAsks q e
  | .setField a _ b | .resume _ a b => allAsk q [a, b]
  | .setElem a b c | .suspend _ a b c => allAsk q [a, b, c]
  | .act .takeGarbage es => q == .garbage || allAsk q es
  | .act _ es | .call _ _ es => allAsk q es
  | .branch c _ | .assert c | .nextSuch _ _ c _ => testAsks q c
  | .first _ _ xs c _ | .search _ _ _ xs c => expAsks q xs || testAsks q c
  | .jump _ | .loop _ | .next _ _ _ | .unsupported _ => false

section
variable {M : Model}

/-- What the next step asks. -/
def nextAsks (P : Machine.Program) {H : HostOps M} (c : Config M H) (q : Asked) : Bool :=
  match c.frames with
  | .alg a pc _ _ :: _ => match fetch P a pc with
    | some l => instrAsks q l.instr
    | none => false
  | _ => false

/-- What an algorithm asks in one of its steps. -/
def algAsks (P : Machine.Program) (a : AlgId) (q : Asked) : Bool :=
  match P.def? a with
  | some (.proc p) => p.code.any fun l => instrAsks q l.instr
  | _ => false

/-- The next step asks only what its algorithm does. -/
theorem nextAsks_alg {P : Machine.Program} {H : HostOps M} {c : Config M H} {q : Asked} (h : nextAsks P c q = true) :
    ∃ a pc L d fs, c.frames = .alg a pc L d :: fs ∧ algAsks P a q = true := by
  unfold nextAsks at h
  split at h
  · next a pc L d fs hf =>
    refine ⟨a, pc, L, d, fs, hf, ?_⟩
    split at h
    · next l hl =>
      unfold fetch at hl
      unfold algAsks
      split at hl
      · next p hp =>
        simp only [hp]
        rw [item?_eq] at hl
        exact Array.any_eq_true'.2 ⟨l, Array.mem_of_getElem? hl, h⟩
      · cases hl
    · cases h
  · cases h

/-- Whether no activation is one of these algorithms. -/
def noneOf (as : List AlgId) (fs : List (Frame M.toSorts)) : Bool :=
  fs.all fun
    | .alg a .. => !as.any (Nat.beq a)
    | .resumed .. => true

/-- Whether these activations make no difference to a question of a step above them. What a piece of a run finds among its own activations isn't asked here: the closest Parse Node that is
being evaluated. And of garbage nobody can say so. -/
def quietAbout (P : Machine.Program) (below : List (Frame M.toSorts)) : Asked → Bool
  | .node => true
  | .operator => noneOf [n%"ApplyStringOrNumericBinaryOperator"] (below.take 1)
  | .strictEval | .directEval => noneOf [n%"PerformEval"] below
  | .json => noneOf [n%"ParseJSON"] below
  | .joined => noneOf [n%"%Array.prototype.join%", n%"%Array.prototype.toLocaleString%"] below
  | .sorted => noneOf [n%"%TypedArray.prototype.sort%", n%"%TypedArray.prototype.toSorted%"] below
  | .copied => noneOf [n%"%Array.prototype.toSorted%"] below
  | .caught => below.all fun f => match aliasOf P n%"catchEnv" f with | .record _ => false | _ => true
  | .garbage => false

/-- Whether they make no difference to any step above them but one that looks for garbage: nobody there is in a direct `eval`, in JSON.parse, in `join`, in the sort of a TypedArray, in
`toSorted` or in a catch clause, and the closest one isn't an operator that wants a BigInt. -/
def quiet (P : Machine.Program) (below : List (Frame M.toSorts)) : Bool :=
  [Asked.operator, .strictEval, .directEval, .json, .joined, .sorted, .copied, .caught].all (quietAbout P below)

theorem quiet_about {P : Machine.Program} {below : List (Frame M.toSorts)} (h : quiet P below = true) (q : Asked) (hq : q ≠ .garbage) : quietAbout P below q = true := by
  have h := List.all_eq_true.1 h
  cases q with
  | node => rfl
  | garbage => exact absurd rfl hq
  | _ => exact h _ (by decide)

/-! ## The answers are the same -/

theorem noneOf_cons {as : List AlgId} {f : Frame M.toSorts} {fs : List (Frame M.toSorts)} (h : noneOf as (f :: fs) = true) :
    (∀ a pc L d, f = .alg a pc L d → ∀ b ∈ as, Nat.beq a b = false) ∧ noneOf as fs = true := by
  simp only [noneOf, List.all_cons, Bool.and_eq_true] at h
  refine ⟨fun a pc L d e b hb => ?_, h.2⟩
  subst e
  have h := Bool.not_eq_true' _ |>.mp h.1
  exact Bool.not_eq_true _ ▸ List.any_eq_false.1 h b hb

variable {P : Machine.Program} {below : List (Frame M.toSorts)}

theorem node_over : ∀ {fs : List (Frame M.toSorts)} {v : Value M}, Prim.nodeOfFrames P fs = some v → Prim.nodeOfFrames P (fs ++ below) = some v
  | [], _, h => by cases h
  | .resumed .. :: fs, _, h => node_over (fs := fs) h
  | .alg a pc L d :: fs, v, h => by
    rw [List.cons_append]
    unfold Prim.nodeOfFrames at h ⊢
    split at h
    · split at h
      · exact h
      · exact node_over h
    · exact node_over h

theorem operator_over (h : quietAbout P below .operator = true) (cx : List Ref) (ag : Ref) : ∀ fs : List (Frame M.toSorts),
    Prim.isOperator ⟨P, fs ++ below, cx, ag⟩ = Prim.isOperator ⟨P, fs, cx, ag⟩
  | f :: _ => by cases f <;> rfl
  | [] => by
    rw [List.nil_append]
    rcases below with _ | ⟨f, below⟩
    · rfl
    · cases f with
      | resumed => rfl
      | alg a pc L d =>
        have := (noneOf_cons (as := [n%"ApplyStringOrNumericBinaryOperator"]) h).1 a pc L d rfl _ (.head _)
        unfold Prim.isOperator
        simp only [this]

/-- Nobody below is in PerformEval, so none of them says anything of it. -/
theorem says_none {x : Name} {name : Option Name} {f : Frame M.toSorts} {fs : List (Frame M.toSorts)} (h : noneOf [n%"PerformEval"] (f :: fs) = true) :
    says P n%"PerformEval" x name f = false := by
  cases f with
  | resumed => rfl
  | alg a pc L d => unfold says; simp only [(noneOf_cons h).1 a pc L d rfl _ (.head _)]

theorem strictEval_over (h : quietAbout P below .strictEval = true) : ∀ fs : List (Frame M.toSorts), isStrictEval P (fs ++ below) = isStrictEval P fs
  | _ :: _ => rfl
  | [] => by
    rw [List.nil_append]
    cases below with
    | nil => rfl
    | cons f below => exact says_none h

theorem directEval_over (h : quietAbout P below .directEval = true) : ∀ fs : List (Frame M.toSorts), isDirectEval P (fs ++ below) = isDirectEval P fs
  | f :: g :: fs => by cases f <;> rfl
  | [f] => by
    rw [List.cons_append, List.nil_append]
    cases f with
    | resumed => rfl
    | alg a pc L d => cases below with
      | nil => rfl
      | cons g below =>
        unfold isDirectEval
        simp only [says_none (x := n%"direct") (name := some n%"direct-eval") h]
        cases Nat.beq a n%"ParseText" <;> rfl
  | [] => by
    rw [List.nil_append]
    rcases below with _ | ⟨f, _ | ⟨g, below⟩⟩
    · rfl
    · cases f <;> rfl
    · cases f with
      | resumed => rfl
      | alg a pc L d =>
        unfold isDirectEval
        simp only [says_none (x := n%"direct") (name := some n%"direct-eval") (noneOf_cons h).2]
        cases Nat.beq a n%"ParseText" <;> rfl

theorem running_over {alg : AlgId} (h : noneOf [alg] below = true) : ∀ fs : List (Frame M.toSorts), isRunning alg (fs ++ below) = isRunning alg fs
  | .resumed .. :: fs => running_over h fs
  | .alg a pc L d :: fs => by
    rw [List.cons_append]
    unfold isRunning
    rw [running_over h fs]
  | [] => by
    rw [List.nil_append]
    induction below with
    | nil => rfl
    | cons f below ih =>
      obtain ⟨hf, hb⟩ := noneOf_cons h
      cases f with
      | resumed => exact ih hb
      | alg a pc L d =>
        unfold isRunning
        simp only [hf a pc L d rfl _ (.head _)]
        exact ih hb

theorem any_over {p : Frame M.toSorts → Bool} (h : below.any p = false) (fs : List (Frame M.toSorts)) : (fs ++ below).any p = fs.any p := by
  rw [List.any_append, h, Bool.or_false]

theorem joined_over (h : quietAbout P below .joined = true) (o : Ref) (fs : List (Frame M.toSorts)) : isBeingJoined P o (fs ++ below) = isBeingJoined P o fs := by
  refine any_over (List.any_eq_false.2 fun f hf => ?_) fs
  have h := List.all_eq_true.1 (show noneOf _ below = true from h) f hf
  cases f with
  | resumed => exact Bool.false_ne_true
  | alg a pc L d =>
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [h.1, h.2]
    exact Bool.false_ne_true

theorem caught_over (h : quietAbout P below .caught = true) (env : Ref) (fs : List (Frame M.toSorts)) :
    ((fs ++ below).any fun f => match aliasOf P n%"catchEnv" f with | .record r => Nat.beq r env | _ => false) =
      fs.any fun f => match aliasOf P n%"catchEnv" f with | .record r => Nat.beq r env | _ => false := by
  refine any_over (List.any_eq_false.2 fun f hf => ?_) fs
  have h := List.all_eq_true.1 (show below.all _ = true from h) f hf
  revert h
  cases aliasOf P n%"catchEnv" f with
  | record r => exact fun h => by cases h
  | _ => exact fun _ => Bool.false_ne_true

/-- Who calls SortIndexedProperties is no one below, when these are none of them. -/
theorem sorting_over {callers : List AlgId} {of : Name → Bool} (ho : ∀ b, (∀ a ∈ callers, Nat.beq b a = false) → of b = false) (h : noneOf callers below = true) :
    ∀ fs : List (Frame M.toSorts), isSortingFor of (fs ++ below) = isSortingFor of fs
  | f :: g :: fs => by
    have ih := sorting_over ho h (g :: fs)
    simp only [List.cons_append] at ih ⊢
    unfold isSortingFor
    rw [ih]
    cases f <;> cases g <;> rfl
  | [f] => by
    rw [List.cons_append, List.nil_append]
    have ih := sorting_over ho h []
    rw [List.nil_append] at ih
    unfold isSortingFor
    rw [ih]
    cases below with
    | nil => cases f <;> rfl
    | cons g below => cases f <;> cases g <;> first
      | rfl
      | (next a pc L d b pc' L' d' =>
          simp only [ho b ((noneOf_cons h).1 b pc' L' d' rfl)]
          cases Nat.beq a n%"SortIndexedProperties" <;> rfl)
  | [] => by
    rw [List.nil_append]
    induction below with
    | nil => rfl
    | cons f below ih =>
      have hb := (noneOf_cons h).2
      unfold isSortingFor
      rw [ih hb]
      cases below with
      | nil => cases f <;> rfl
      | cons g below => cases f <;> cases g <;> first
        | rfl
        | (next a pc L d b pc' L' d' =>
            simp only [ho b ((noneOf_cons hb).1 b pc' L' d' rfl)]
            cases Nat.beq a n%"SortIndexedProperties" <;> rfl)

theorem sorted_over (h : quietAbout P below .sorted = true) (fs : List (Frame M.toSorts)) : isSortingTypedArray (fs ++ below) = isSortingTypedArray fs :=
  sorting_over (callers := [n%"%TypedArray.prototype.sort%", n%"%TypedArray.prototype.toSorted%"])
    (fun b hb => by simp only [hb _ (.head _), hb _ (.tail _ (.head _)), Bool.or_self]) h fs

theorem copied_over (h : quietAbout P below .copied = true) (fs : List (Frame M.toSorts)) :
    isSortingFor (Nat.beq n%"%Array.prototype.toSorted%") (fs ++ below) = isSortingFor (Nat.beq n%"%Array.prototype.toSorted%") fs :=
  sorting_over (callers := [n%"%Array.prototype.toSorted%"]) (fun b hb => by
    have := hb _ (.head _)
    cases he : Nat.beq n%"%Array.prototype.toSorted%" b with
    | false => rfl
    | true => rw [← Nat.eq_of_beq_eq_true he, Nat.beq_refl] at this; cases this) h fs
/-! ## Two programs -/

/-- The same program with other definitions of its algorithms. -/
abbrev _root_.Ecma.Machine.Program.having (P : Machine.Program) (defs : NameMap (List (AlgId × Def))) (index : Squash (Memo (defIn defs))) : Machine.Program := { P with defs, index }

/-- The algorithms that somebody above an activation asks for by their names. -/
def askedFor : List AlgId :=
  [n%"ApplyStringOrNumericBinaryOperator", n%"PerformEval", n%"%Array.prototype.join%", n%"%Array.prototype.toLocaleString%"]

/-- An algorithm that makes no difference to anybody who doesn't call it: an operation that isn't for a Parse Node, has no environment of a catch clause, and isn't one that somebody asks for. -/
structure IsApart (a : AlgId) (q : Proc) : Prop where
  kind : q.kind = .operation
  isConstructor : q.isConstructor = false
  node : q.node = none
  names : q.names.findIdx? (Nat.beq n%"catchEnv") = none
  asked : ∀ b ∈ askedFor, Nat.beq a b = false

/-- The program `Q` has all that `P` has, and can have steps for what `P` leaves open. So `P` can be a program without its sort, and `Q` any engine with one. -/
structure Stands (P Q : Machine.Program) : Prop where
  rest : ∃ defs index, Q = P.having defs index
  has : ∀ {a d}, P.def? a = some d → Q.def? a = some d
  more : ∀ {a q}, P.def? a = none → Q.def? a = some (.proc q) → IsApart a q
  /-- What is known without the steps is the same. In a program of steps alone nothing is. -/
  known : ∀ {M : Model} {a q}, P.def? a = some (.proc q) → ∀ (cx : List Ref) (ag : Ref) (vs : List (Value M)) (σ : M.Store), q.known Q cx ag vs σ = q.known P cx ag vs σ

theorem Stands.refl (P : Machine.Program) : Stands P P := ⟨⟨P.defs, P.index, rfl⟩, id, fun h h' => absurd (h.symm.trans h') nofun, fun _ _ _ _ _ => rfl⟩

section
variable {Q : Machine.Program} (stands : Stands P Q)
include stands

theorem Stands.alias {x : Name} {a : AlgId} (h : P.def? a ≠ none ∨ Nat.beq n%"catchEnv" x = true ∨ a ∈ askedFor) (pc : Nat) (L : Locals M) (d : Nat) :
    aliasOf Q x (.alg a pc L d) = aliasOf P x (.alg a pc L d) := by
  unfold aliasOf
  simp only
  cases hp : P.def? a with
  | some df => rw [stands.has hp]
  | none =>
    cases hq : Q.def? a with
    | none => rfl
    | some df => cases df with
      | host => rfl
      | proc q =>
        have apart := stands.more hp hq
        rcases h with h | h | h
        · exact absurd hp h
        · obtain rfl := Nat.eq_of_beq_eq_true h
          simp only [apart.names]
        · exact absurd (apart.asked a h) (by rw [Nat.beq_refl]; exact Bool.noConfusion)

theorem Stands.alias_of {x : Name} {a : AlgId} (h : a ∈ askedFor) (f : Frame M.toSorts) (hf : ∀ b pc L d, f = .alg b pc L d → b = a) : aliasOf Q x f = aliasOf P x f := by
  cases f with
  | resumed => rfl
  | alg b pc L d => obtain rfl := hf b pc L d rfl; exact stands.alias (.inr (.inr h)) pc L d

theorem Stands.says (x : Name) (name : Option Name) (f : Frame M.toSorts) : Machine.says Q n%"PerformEval" x name f = Machine.says P n%"PerformEval" x name f := by
  cases f with
  | resumed => rfl
  | alg a pc L d =>
    unfold Machine.says
    simp only
    cases h : Nat.beq a n%"PerformEval" with
    | false => rfl
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true h
      simp only [stands.alias (x := x) (a := n%"PerformEval") (.inr (.inr (by decide))) pc L d]

theorem Stands.isConstructor (a : AlgId) : (match Q.def? a with | some (.proc p) => p.isConstructor | _ => false) = match P.def? a with | some (.proc p) => p.isConstructor | _ => false := by
  cases hp : P.def? a with
  | some df => rw [stands.has hp]
  | none =>
    cases hq : Q.def? a with
    | none => rfl
    | some df => cases df with
      | host => rfl
      | proc q => simp only [(stands.more hp hq).isConstructor]

theorem Stands.isBehaviour (a : AlgId) : isBehaviour Q a = Machine.isBehaviour P a := by
  unfold Machine.isBehaviour
  cases hp : P.def? a with
  | some df => rw [stands.has hp]
  | none =>
    cases hq : Q.def? a with
    | none => rfl
    | some df => cases df with
      | host => rfl
      | proc q => simp only [(stands.more hp hq).kind]

end

/-! ## A program that leaves its sort open -/

/-- The same program without the steps of one of its algorithms. A run with unknowns stops where that is called, and whoever follows it says there what the standard asks of it. -/
def _root_.Ecma.Machine.Program.without (P : Machine.Program) (a : AlgId) : Machine.Program := P.having (P.defs.modify (fun ds => ds.filter fun d => !Nat.beq a d.1) (ownerOf 8 a)) (noIndex _)

theorem find?_modify_self {α : Type} (f : α → α) (x : Name) : ∀ m : NameMap α, (m.modify f x).find? x = (m.find? x).map f
  | .leaf => rfl
  | .node k v l r => by
    unfold NameMap.modify NameMap.find?
    cases h : Nat.beq x k with
    | true => simp only [h]; rfl
    | false => cases hl : Nat.ble x k with
      | true => simp only [h, hl]; exact find?_modify_self f x l
      | false => simp only [h, hl]; exact find?_modify_self f x r

theorem find?_modify_other {α : Type} (f : α → α) {x y : Name} (ne : Nat.beq y x = false) : ∀ m : NameMap α, (m.modify f x).find? y = m.find? y
  | .leaf => rfl
  | .node k v l r => by
    unfold NameMap.modify
    cases h : Nat.beq x k with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true h
      simp only [NameMap.find?, ne]
    | false => cases hl : Nat.ble x k with
      | true => simp only [NameMap.find?, find?_modify_other f ne l]
      | false => simp only [NameMap.find?, find?_modify_other f ne r]

theorem find?_filter (a b : AlgId) : ∀ ds : List (AlgId × Def), find? b (ds.filter fun d => !Nat.beq a d.1) = match Nat.beq a b with | true => none | false => find? b ds
  | [] => by cases Nat.beq a b <;> rfl
  | (c, d) :: ds => by
    have ih := find?_filter a b ds
    rw [List.filter_cons]
    cases hc : Nat.beq a c with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true hc
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih]
      cases hb : Nat.beq a b with
      | true => rfl
      | false =>
        have : Nat.beq b a = false := by cases h : Nat.beq b a with | false => rfl | true => rw [Nat.eq_of_beq_eq_true h, Nat.beq_refl] at hb; cases hb
        simp only [find?, this]
    | false =>
      simp only [Bool.not_false, ite_true]
      unfold find?
      cases hb : Nat.beq b c with
      | true => obtain rfl := Nat.eq_of_beq_eq_true hb; simp only [hc]
      | false => exact ih

/-- It has the other algorithms, and not that one. -/
theorem def?_without (P : Machine.Program) (a b : AlgId) : (P.without a).def? b = match Nat.beq a b with | true => none | false => P.def? b := by
  show defIn (P.defs.modify (fun ds => ds.filter fun d => !Nat.beq a d.1) (ownerOf 8 a)) b = match Nat.beq a b with | true => none | false => defIn P.defs b
  unfold defIn
  cases ho : Nat.beq (ownerOf 8 b) (ownerOf 8 a) with
  | false =>
    rw [find?_modify_other _ ho]
    cases hb : Nat.beq a b with
    | false => rfl
    | true => obtain rfl := Nat.eq_of_beq_eq_true hb; rw [Nat.beq_refl] at ho; cases ho
  | true =>
    rw [Nat.eq_of_beq_eq_true ho, find?_modify_self]
    cases P.defs.find? (ownerOf 8 a) with
    | none => cases Nat.beq a b <;> rfl
    | some ds => exact find?_filter a b ds

/-- Whether an algorithm of a program makes no difference to anybody who doesn't call it (`IsApart`). -/
def isApart (P : Machine.Program) (a : AlgId) : Bool :=
  match P.def? a with
  | some (.proc q) => (match q.kind with | .operation => true | .builtin => false) && !q.isConstructor && q.node.isNone && (q.names.findIdx? (Nat.beq n%"catchEnv")).isNone && askedFor.all fun b => !Nat.beq a b
  | _ => false

/-- A program stands for every one that has the same algorithms, and any steps for the one that it leaves open. Nothing in them is known without the steps. -/
theorem stands_without {P Q : Machine.Program} {a : AlgId} (rest : ∃ defs index, Q = P.having defs index) (same : ∀ b, Nat.beq a b = false → Q.def? b = P.def? b) (apart : isApart Q a = true)
    (plain : IsPlain P) : Stands (P.without a) Q where
  rest := by obtain ⟨defs, index, rfl⟩ := rest; exact ⟨defs, index, rfl⟩
  has {b d} h := by
    rw [def?_without] at h
    cases hb : Nat.beq a b with
    | true => rw [hb] at h; cases h
    | false => rw [hb] at h; rw [same b hb]; exact h
  more {b q} h h' := by
    rw [def?_without] at h
    cases hb : Nat.beq a b with
    | false =>
      rw [hb] at h
      have h : P.def? b = none := h
      rw [same b hb, h] at h'; cases h'
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true hb
      unfold isApart at apart
      rw [h'] at apart
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at apart
      obtain ⟨⟨⟨⟨kind, constructor_⟩, node⟩, names⟩, asked⟩ := apart
      have operation : q.kind = .operation := by
        cases hk : q.kind with
        | operation => rfl
        | builtin => rw [hk] at kind; cases kind
      exact ⟨operation, constructor_, node, names, fun b hb => by simpa only [Bool.not_eq_true'] using List.all_eq_true.1 asked b hb⟩
  known {M b q} h cx ag vs σ := by
    rw [def?_without] at h
    cases hb : Nat.beq a b with
    | true => rw [hb] at h; cases h
    | false =>
      rw [hb] at h
      unfold Proc.known
      rw [plain b q h]

/-! ## What two lists of activations say -/

/-- The activations `gs` of the program `Q` answer a question as `fs` of the program `P` do. Where `fs` has no Parse Node that is being evaluated, `gs` can have one. Of garbage nobody can say
it. -/
def Sees (P : Machine.Program) (fs : List (Frame M.toSorts)) (Q : Machine.Program) (gs : List (Frame M.toSorts)) : Asked → Prop
  | .node => ∀ v, Prim.nodeOfFrames P fs = some v → Prim.nodeOfFrames Q gs = some v
  | .operator => ∀ cx ag, Prim.isOperator ⟨Q, gs, cx, ag⟩ = Prim.isOperator ⟨P, fs, cx, ag⟩
  | .strictEval => isStrictEval Q gs = isStrictEval P fs
  | .directEval => isDirectEval Q gs = isDirectEval P fs
  | .json => isRunning n%"ParseJSON" gs = isRunning n%"ParseJSON" fs
  | .joined => ∀ o, isBeingJoined Q o gs = isBeingJoined P o fs
  | .sorted => isSortingTypedArray gs = isSortingTypedArray fs
  | .copied => isSortingFor (Nat.beq n%"%Array.prototype.toSorted%") gs = isSortingFor (Nat.beq n%"%Array.prototype.toSorted%") fs
  | .caught => ∀ env : Ref, (gs.any fun f => match aliasOf Q n%"catchEnv" f with | .record r => Nat.beq r env | _ => false) =
      fs.any fun f => match aliasOf P n%"catchEnv" f with | .record r => Nat.beq r env | _ => false
  | .garbage => False

/-- The same activations say the same in both programs. -/
theorem Stands.sees {Q : Machine.Program} (stands : Stands P Q) (fs : List (Frame M.toSorts)) : ∀ {q : Asked}, q ≠ .garbage → Sees P fs Q fs q
  | .node, _ => fun v => by
    induction fs with
    | nil => exact id
    | cons f fs ih => cases f with
      | resumed => exact ih
      | alg a pc L d =>
        unfold Prim.nodeOfFrames
        cases hp : P.def? a with
        | some df => rw [stands.has hp]; cases df with
          | host => exact ih
          | proc p => simp only; cases p.node with
            | some => exact id
            | none => exact ih
        | none =>
          cases hq : Q.def? a with
          | none => exact ih
          | some df => cases df with
            | host => exact ih
            | proc q => simp only [(stands.more hp hq).node]; exact ih
  | .operator, _ => fun cx ag => by
    rcases fs with _ | ⟨f, fs⟩
    · rfl
    · cases f with
      | resumed => rfl
      | alg a pc L d =>
        unfold Prim.isOperator
        simp only
        cases h : Nat.beq a n%"ApplyStringOrNumericBinaryOperator" with
        | false => rfl
        | true =>
          obtain rfl := Nat.eq_of_beq_eq_true h
          simp only [stands.alias (x := n%"opText") (a := n%"ApplyStringOrNumericBinaryOperator") (.inr (.inr (by decide))) pc L d]
  | .strictEval, _ => by
    cases fs with
    | nil => rfl
    | cons f _ => exact stands.says _ _ f
  | .directEval, _ => by
    show isDirectEval Q fs = isDirectEval P fs
    rcases fs with _ | ⟨f, _ | ⟨g, fs⟩⟩
    · rfl
    · cases f <;> rfl
    · cases f with
      | resumed => rfl
      | alg a pc L d => unfold isDirectEval; simp only [stands.says]
  | .json, _ | .sorted, _ | .copied, _ => rfl
  | .joined, _ => fun o => by
    show fs.any _ = fs.any _
    congr 1
    funext f
    cases f with
    | resumed => rfl
    | alg a pc L d =>
      simp only
      cases h : Nat.beq a n%"%Array.prototype.join%" with
      | true => obtain rfl := Nat.eq_of_beq_eq_true h; simp only [stands.alias (x := n%"O") (a := n%"%Array.prototype.join%") (.inr (.inr (by decide))) pc L d]
      | false => cases h' : Nat.beq a n%"%Array.prototype.toLocaleString%" with
        | true => obtain rfl := Nat.eq_of_beq_eq_true h'; simp only [stands.alias (x := n%"array") (a := n%"%Array.prototype.toLocaleString%") (.inr (.inr (by decide))) pc L d]
        | false => rfl
  | .caught, _ => fun env => by
    congr 1
    funext f
    cases f with
    | resumed => rfl
    | alg a pc L d => rw [stands.alias (.inr (.inl (Nat.beq_refl _))) pc L d]
  | .garbage, h => absurd rfl h

theorem sees_over (fs : List (Frame M.toSorts)) : ∀ {q : Asked}, quietAbout P below q = true → Sees P fs P (fs ++ below) q
  | .node, _ => fun _ h => node_over h
  | .operator, h => fun cx ag => operator_over h cx ag fs
  | .strictEval, h => strictEval_over h fs
  | .directEval, h => directEval_over h fs
  | .json, h => running_over h fs
  | .joined, h => fun o => joined_over h o fs
  | .sorted, h => sorted_over h fs
  | .copied, h => copied_over h fs
  | .caught, h => fun env => caught_over h env fs

/-- The same activation, which returns its value into the local `d`. -/
def into (d : Nat) : Frame M.toSorts → Frame M.toSorts
  | .alg a pc L _ => .alg a pc L d
  | .resumed c _ => .resumed c d

/-- Where an activation returns its value that has `fs` below it: into the local `to` when it is the last one. -/
def toward (to : Nat) : List (Frame M.toSorts) → (d : Nat) → Nat
  | [], _ => to
  | _ :: _, d => d

/-- The same activations, where the last one returns its value into the local `to`, and these below it. -/
def onto (to : Nat) (below : List (Frame M.toSorts)) : List (Frame M.toSorts) → List (Frame M.toSorts)
  | [] => below
  | .alg a pc L d :: fs => .alg a pc L (toward to fs d) :: onto to below fs
  | .resumed c d :: fs => .resumed c (toward to fs d) :: onto to below fs

/-- It makes no difference to any question into which local one returns. -/
inductive ButInto : List (Frame M.toSorts) → List (Frame M.toSorts) → Prop where
  | nil : ButInto [] []
  | cons {f : Frame M.toSorts} {fs gs : List (Frame M.toSorts)} (d : Nat) (h : ButInto fs gs) : ButInto (f :: fs) (into d f :: gs)

theorem into_same (f : Frame M.toSorts) : ∃ d, into d f = f := by cases f <;> exact ⟨_, rfl⟩

theorem ButInto.refl : ∀ fs : List (Frame M.toSorts), ButInto fs fs
  | [] => .nil
  | f :: fs => by obtain ⟨d, h⟩ := into_same f; have := ButInto.cons (f := f) d (.refl fs); rwa [h] at this

theorem onto_eq (to : Nat) (below : List (Frame M.toSorts)) : ∀ fs : List (Frame M.toSorts), ∃ gs, ButInto fs gs ∧ onto to below fs = gs ++ below
  | [] => ⟨[], .nil, rfl⟩
  | .alg a pc L d :: fs => by
    obtain ⟨gs, h, e⟩ := onto_eq to below fs
    exact ⟨_, .cons (f := .alg a pc L d) (toward to fs d) h, congrArg (Frame.alg a pc L (toward to fs d) :: ·) e⟩
  | .resumed c d :: fs => by
    obtain ⟨gs, h, e⟩ := onto_eq to below fs
    exact ⟨_, .cons (f := .resumed c d) (toward to fs d) h, congrArg (Frame.resumed c (toward to fs d) :: ·) e⟩

theorem onto_append (to : Nat) (below : List (Frame M.toSorts)) (f : Frame M.toSorts) (gs : List (Frame M.toSorts)) : ∀ fs : List (Frame M.toSorts),
    onto to below (fs ++ f :: gs) = fs ++ onto to below (f :: gs)
  | [] => rfl
  | .alg a pc L d :: fs | .resumed c d :: fs => by
    have := onto_append to below f gs fs
    cases fs <;> simp only [List.cons_append, List.nil_append, onto, toward] at this ⊢ <;> rw [this]

theorem aliasOf_into (x : Name) (d : Nat) (f : Frame M.toSorts) : aliasOf P x (into d f) = aliasOf P x f := by cases f <;> rfl

theorem says_into (alg x : Name) (name : Option Name) (d : Nat) (f : Frame M.toSorts) : says P alg x name (into d f) = says P alg x name f := by
  cases f with
  | resumed => rfl
  | alg a pc L d' =>
    have := aliasOf_into (P := P) x d (.alg a pc L d')
    simp only [into] at this
    simp only [into, says, this]

theorem ButInto.sorting {fs gs : List (Frame M.toSorts)} (h : ButInto fs gs) (of : Name → Bool) : isSortingFor of gs = isSortingFor of fs := by
  induction h with
  | nil => rfl
  | @cons f _ _ d h ih =>
    unfold isSortingFor
    rw [ih]
    cases h with
    | nil => cases f <;> rfl
    | @cons g _ _ d' _ => cases f <;> cases g <;> rfl

theorem ButInto.sees {fs gs : List (Frame M.toSorts)} (h : ButInto fs gs) : ∀ {q : Asked}, q ≠ .garbage → Sees P fs P gs q
  | .node, _ => fun v => by
    induction h with
    | nil => exact id
    | @cons f fs gs d _ ih => cases f with
      | resumed => exact ih
      | alg a pc L d' =>
        intro hv
        simp only [into]
        unfold Prim.nodeOfFrames at hv ⊢
        split at hv
        · split at hv
          · exact hv
          · exact ih hv
        · exact ih hv
  | .operator, _ => fun cx ag => by
    cases h with
    | nil => rfl
    | @cons f _ _ d _ => cases f with
      | resumed => rfl
      | alg a pc L d' =>
        have := aliasOf_into (P := P) n%"opText" d (.alg a pc L d')
        simp only [into] at this
        simp only [Prim.isOperator, into, this]
  | .strictEval, _ => by
    cases h with
    | nil => rfl
    | cons d _ => exact says_into ..
  | .directEval, _ => by
    cases h with
    | nil => rfl
    | @cons f _ _ d h => cases h with
      | nil => cases f <;> rfl
      | @cons g _ _ d' _ => cases f with
        | resumed => rfl
        | alg a pc L d'' =>
          show (match Nat.beq a n%"ParseText" with | true => says P n%"PerformEval" n%"direct" (some n%"direct-eval") (into d' g) | false => false) = _
          rw [says_into]; rfl
  | .json, _ => by
    show isRunning _ gs = isRunning _ fs
    induction h with
    | nil => rfl
    | @cons f _ _ d _ ih => cases f with
      | resumed => exact ih
      | alg a pc L d' => simp only [into]; unfold isRunning; rw [ih]
  | .joined, _ => fun o => by
    show gs.any _ = fs.any _
    induction h with
    | nil => rfl
    | @cons f _ _ d _ ih =>
      rw [List.any_cons, List.any_cons, ih]
      cases f with
      | resumed => rfl
      | alg a pc L d' =>
        have h₁ := aliasOf_into (P := P) n%"O" d (.alg a pc L d')
        have h₂ := aliasOf_into (P := P) n%"array" d (.alg a pc L d')
        simp only [into] at h₁ h₂
        simp only [into, h₁, h₂]
  | .sorted, _ | .copied, _ => h.sorting _
  | .caught, _ => fun env => by
    induction h with
    | nil => rfl
    | @cons f _ _ d _ ih => rw [List.any_cons, List.any_cons, ih, aliasOf_into]
  | .garbage, h => absurd rfl h

theorem Sees.trans {Q R : Machine.Program} {fs gs hs : List (Frame M.toSorts)} : ∀ {q : Asked}, Sees P fs Q gs q → Sees Q gs R hs q → Sees P fs R hs q
  | .node, h, h' => fun v hv => h' v (h v hv)
  | .operator, h, h' => fun cx ag => (h' cx ag).trans (h cx ag)
  | .strictEval, h, h' | .directEval, h, h' | .json, h, h' | .sorted, h, h' | .copied, h, h' => Eq.trans h' h
  | .joined, h, h' | .caught, h, h' => fun o => (h' o).trans (h o)
  | .garbage, h, _ => h

/-- Activations below that make no difference to a question make none when the last one above them returns somewhere else, either. -/
theorem sees_onto {Q : Machine.Program} (stands : Stands P Q) (d : Nat) (fs : List (Frame M.toSorts)) {q : Asked} (h : quietAbout Q below q = true) : Sees P fs Q (onto d below fs) q := by
  obtain ⟨gs, hi, e⟩ := onto_eq d below fs
  rw [e]
  have ne : q ≠ .garbage := fun e => by subst e; cases h
  exact (stands.sees fs ne).trans ((hi.sees ne).trans (sees_over gs h))

end

end Facts
