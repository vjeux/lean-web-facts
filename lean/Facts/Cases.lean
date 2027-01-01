import Facts.Terms

/-!
# Cases

What a program does next can depend on an unknown: whether the count is more than 10. One run doesn't say it then, but a run that knows the answer does, and the answer is only one thing
more that is known (`Knowledge.assume`). So a run is done once for each answer. A tree of `Cases` says which questions are asked on the way, and which terms are computed, and has
something at each leaf. What a check finds right at every leaf, with what is known there, is so whatever the unknowns are: their values lead to one of the leaves
(`Cases.goTo_sound`, spec 025 FR6). Whoever makes the tree is not trusted.
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model}

/-! ## Questions -/

/-- Whether an operation gives a Boolean for values of these shapes. -/
def Op.asks : Op → List Shape → Bool
  | .isNaN, [a] | .isWhole, [a] => a.isNumber
  | .less, [.string _, .string _] | .less, [.integer _ _, .integer _ _] | .same _, [_, _] | .truth, [.string _] => true
  | .less, [a, b] => a.isNumber && b.isNumber
  | .truth, [a] => a.isNumber
  | _, _ => false

theorem Op.asks_sound {op : Op} {ss : List Shape} {vs : List (Value M)} (h : HaveShapes ss vs) (hs : op.asks ss = true) : ∃ b, op.value vs = some (.bool b) := by
  cases h with
  | nil => cases op <;> cases hs
  | cons h₁ h => cases h with
    | nil => cases h₁ <;> cases op <;> first | (cases hs; done) | exact ⟨_, rfl⟩
    | cons h₂ h => cases h with
      | nil => cases h₁ <;> cases h₂ <;> cases op <;> first | (cases hs; done) | exact ⟨_, rfl⟩
      | cons h₃ h => cases h₁ <;> cases h₂ <;> cases op <;> cases hs

section
variable [DecidableEq (Value M)]

/-- The same, and the answer to a question. Where that says of an unknown that it is the same as another value, this one is used in its place from then on. What is said of an integer is a
bound of it, and the last one is always the closest, since nobody asks what the bounds say. -/
def Knowledge.assume (K : Knowledge M.toSorts) (op : Op) (args : List (Value M)) (b : Bool) : Knowledge M.toSorts :=
  { K with
    make := fun o vs => if o = op ∧ vs = args then some (.bool b) else K.make o vs
    is := match op, args, b with
      | .same .value, [.sym s, w], true => fun r => if (r : Nat) = s then some w else K.is r
      | _, _, _ => K.is
    near := match op, args with
      | .less, [v, w] => match integerOf w with
        | some c => fun u => match decide (u = v), b with
          | true, true => ((K.near u).1, some c)
          | true, false => (some c, (K.near u).2)
          | false, _ => K.near u
        | none => K.near
      | _, _ => K.near }

variable {F G : Filling M.toSorts} {K : Knowledge M.toSorts}

theorem shapesOf_assume {op : Op} {args : List (Value M)} {b : Bool} : ∀ vs : List (Value M), (K.assume op args b).shapesOf vs = K.shapesOf vs
  | [] => rfl
  | v :: vs => by
    have hv : (K.assume op args b).shapeOf v = K.shapeOf v := by cases v <;> rfl
    simp only [Knowledge.shapesOf, hv, shapesOf_assume vs]

theorem settled_assume {op : Op} {args : List (Value M)} {b : Bool} (v : Value M) : (K.assume op args b).settled v = K.settled v := by cases v <;> rfl

/-- spec 025 FR6: with the right answer to a question, what is known is still so. -/
theorem Filling.Knows.assume (hF : F.Knows K) (nb : F.both = false) (hK : K.Closed) {op : Op} {args : List (Value M)} {b : Bool} (hs : (K.shapesOf args).isSome = true)
    (hv : op.value (args.map F.val) = some (.bool b)) : F.Knows (K.assume op args b) ∧ (K.assume op args b).Closed := by
  have cases_ {o : Op} {vs : List (Value M)} {v : Value M} (h : (K.assume op args b).make o vs = some v) : (o = op ∧ vs = args ∧ v = .bool b) ∨ K.make o vs = some v := by
    have h : (if o = op ∧ vs = args then some (.bool b) else K.make o vs) = some v := h
    split at h
    · next e => cases h; exact .inl ⟨e.1, e.2, rfl⟩
    · exact .inr h
  refine ⟨⟨hF.known, hF.has, fun o vs v w hm hw => ?_, hF.marks, hF.unsaid, hF.shared, hF.stays, hF.secret, fun both => by rw [nb] at both; cases both⟩, fun o vs v hm => ?_⟩
  · rcases cases_ hm with ⟨rfl, rfl, rfl⟩ | hm
    · rw [hv] at hw; cases hw; rfl
    · exact hF.made o vs v w hm hw
  · rw [shapesOf_assume, settled_assume]
    rcases cases_ hm with ⟨rfl, rfl, rfl⟩ | hm
    · exact ⟨hs, rfl⟩
    · exact hK o vs v hm

end

/-! ## The tree -/

/-- A tree of cases. On the way to a leaf there are terms, and questions about what is known there. -/
inductive Cases (S : Sorts) (α : Type) where
  | leaf (a : α)
  | term (t : Term S) (rest : Cases S α)
  | ask (op : Op) (args : List (Val S)) (yes no : Cases S α)

variable {α : Type}

/-- All terms of the tree. -/
def Cases.terms {S : Sorts} : Cases S α → List (Term S)
  | .leaf _ => []
  | .term t rest => t :: rest.terms
  | .ask _ _ yes no => yes.terms ++ no.terms

/-- What is at a leaf, what is known there, and a filling with the values of the terms on the way. -/
structure Arrival (S : Sorts) (α : Type) where
  leaf : α
  known : Knowledge S
  filling : Filling S

section
variable [DecidableEq (Value M)]

/-- Whether each term fits, each question is one, and the test says yes at each leaf, with what is known there. -/
def Cases.check (test : Knowledge M.toSorts → α → Bool) : Cases M.toSorts α → Knowledge M.toSorts → Bool
  | .leaf a, K => test K a
  | .term t rest, K => t.fits K && rest.check test (K.also t)
  | .ask op args yes no, K => (match K.shapesOf args with | some ss => op.asks ss | none => false) &&
      yes.check test (K.assume op args true) && no.check test (K.assume op args false)

/-- Where the values of the unknowns lead. -/
noncomputable def Cases.goTo (F : Filling M.toSorts) : Cases M.toSorts α → Knowledge M.toSorts → Arrival M.toSorts α
  | .leaf a, K => ⟨a, K, F⟩
  | .term t rest, K => rest.goTo (F.also t) (K.also t)
  | .ask op args yes no, K => match op.value (args.map F.val) with
    | some (.bool true) => yes.goTo F (K.assume op args true)
    | _ => no.goTo F (K.assume op args false)

variable {F G : Filling M.toSorts} {K : Knowledge M.toSorts} {test : Knowledge M.toSorts → α → Bool}

/-- What a question comes to: its answer, and the leaves of that branch. -/
theorem Cases.goTo_ask (hF : F.Knows K) (nb : F.both = false) (hK : K.Closed) {op : Op} {args : List (Value M)} {yes no : Cases M.toSorts α} (h : (Cases.ask op args yes no).check test K = true) :
    (K.shapesOf args).isSome = true ∧ ∃ b, op.value (args.map F.val) = some (.bool b) ∧ F.Knows (K.assume op args b) ∧ (K.assume op args b).Closed ∧
      (match b with | true => yes | false => no).check test (K.assume op args b) = true ∧
      (Cases.ask op args yes no).goTo F K = (match b with | true => yes | false => no).goTo F (K.assume op args b) := by
  simp only [Cases.check, Bool.and_eq_true] at h
  obtain ⟨⟨hq, hy⟩, hn⟩ := h
  split at hq
  case h_2 => cases hq
  next ss hss =>
  obtain ⟨b, hb⟩ := Op.asks_sound (shapesOf_have hF hss) hq
  have hs : (K.shapesOf args).isSome = true := by rw [hss]; rfl
  obtain ⟨h₁, h₂⟩ := hF.assume nb hK hs hb
  refine ⟨hs, b, hb, h₁, h₂, ?_, ?_⟩
  · cases b with
    | true => exact hy
    | false => exact hn
  · simp only [Cases.goTo, hb]
    cases b <;> rfl

/-- spec 025 FR6: what is right at every leaf is right at the one that the values of the unknowns lead to, and what is known there is so. -/
theorem Cases.goTo_sound : ∀ {c : Cases M.toSorts α} {F : Filling M.toSorts} {K : Knowledge M.toSorts}, F.Knows K → F.both = false → K.Closed → c.check test K = true →
    (c.goTo F K).filling.Knows (c.goTo F K).known ∧ (c.goTo F K).known.Closed ∧ test (c.goTo F K).known (c.goTo F K).leaf = true
  | .leaf _, _, _, hF, _, hK, h => ⟨hF, hK, h⟩
  | .term t rest, F, K, hF, _, hK, h => by
    simp only [Cases.check, Bool.and_eq_true] at h
    have next := hF.also hK h.1
    exact Cases.goTo_sound (c := rest) (F := F.also t) next.1 rfl next.2 h.2
  | .ask op args yes no, F, K, hF, nb, hK, h => by
    obtain ⟨_, b, _, h₁, h₂, hc, e⟩ := Cases.goTo_ask hF nb hK h
    rw [e]
    cases b with
    | true => exact Cases.goTo_sound (c := yes) h₁ nb h₂ hc
    | false => exact Cases.goTo_sound (c := no) h₁ nb h₂ hc

/-- Nobody asks on the way that both runs fail alike. -/
theorem Cases.goTo_both : ∀ (c : Cases M.toSorts α) (F : Filling M.toSorts) (K : Knowledge M.toSorts), F.both = false → (c.goTo F K).filling.both = false
  | .leaf _, _, _, nb => nb
  | .term t rest, F, K, _ => Cases.goTo_both rest (F.also t) (K.also t) rfl
  | .ask op args yes no, F, K, nb => by
    unfold Cases.goTo
    split
    · exact Cases.goTo_both yes F _ nb
    · exact Cases.goTo_both no F _ nb

/-- Two fillings that say the same of the unknowns lead to the same leaf, and say the same of the terms on the way, of the marks, too. -/
theorem Cases.goTo_alike : ∀ {c : Cases M.toSorts α} {F G : Filling M.toSorts} {K : Knowledge M.toSorts}, F.Knows K → F.both = false → K.Closed → c.check test K = true → F.unknown = G.unknown →
    (∀ r, (K.marks r).isKnown = true → F.marks r = G.marks r) →
      (c.goTo F K).leaf = (c.goTo G K).leaf ∧ (c.goTo F K).known = (c.goTo G K).known ∧ (c.goTo F K).filling.unknown = (c.goTo G K).filling.unknown ∧
        ∀ r, ((c.goTo F K).known.marks r).isKnown = true → (c.goTo F K).filling.marks r = (c.goTo G K).filling.marks r
  | .leaf _, _, _, _, _, _, _, _, hu, hm => ⟨rfl, rfl, hu, hm⟩
  | .term t rest, F, G, K, hF, _, hK, h, hu, hm => by
    simp only [Cases.check, Bool.and_eq_true] at h
    have next := hF.also hK h.1
    have same := also_same hF h.1 hu hm
    exact Cases.goTo_alike (c := rest) (F := F.also t) (G := G.also t) next.1 rfl next.2 h.2 same.1 same.2
  | .ask op args yes no, F, G, K, hF, nb, hK, h, hu, hm => by
    obtain ⟨hs, b, hb, h₁, h₂, hc, e⟩ := Cases.goTo_ask hF nb hK h
    have hb' : op.value (args.map G.val) = some (.bool b) := by rw [← hb, shapesOf_map (fun r _ => congrFun hu r) hF.unknown_ne hm hs]
    rw [e]
    simp only [Cases.goTo, hb']
    cases b with
    | true => exact Cases.goTo_alike (c := yes) h₁ nb h₂ hc hu hm
    | false => exact Cases.goTo_alike (c := no) h₁ nb h₂ hc hu hm

/-- The same for what stands for values of the language. -/
theorem Cases.goTo_same {c : Cases M.toSorts α} {F G : Filling M.toSorts} {K : Knowledge M.toSorts} (hF : F.Knows K) (nb : F.both = false) (hK : K.Closed) (h : c.check test K = true)
    (hu : F.unknown = G.unknown) (hm : ∀ r, (K.marks r).isKnown = true → F.marks r = G.marks r := by exact fun _ h => Bool.noConfusion h) :
    (c.goTo F K).leaf = (c.goTo G K).leaf ∧ (c.goTo F K).known = (c.goTo G K).known ∧ (c.goTo F K).filling.unknown = (c.goTo G K).filling.unknown :=
  have same := Cases.goTo_alike hF nb hK h hu hm
  ⟨same.1, same.2.1, same.2.2.1⟩

/-- The cells are where they were. -/
theorem Cases.goTo_addr : ∀ (c : Cases M.toSorts α) (F : Filling M.toSorts) (K : Knowledge M.toSorts), (c.goTo F K).filling.addr = F.addr
  | .leaf _, _, _ => rfl
  | .term t rest, F, K => Cases.goTo_addr rest (F.also t) (K.also t)
  | .ask op args yes no, F, K => by
    unfold Cases.goTo
    split
    · exact Cases.goTo_addr yes F _
    · exact Cases.goTo_addr no F _

/-- Nothing is said of the same names as before. -/
theorem Cases.goTo_unsaid : ∀ (c : Cases M.toSorts α) (F : Filling M.toSorts) (K : Knowledge M.toSorts), (c.goTo F K).filling.unsaid = F.unsaid
  | .leaf _, _, _ => rfl
  | .term t rest, F, K => Cases.goTo_unsaid rest (F.also t) (K.also t)
  | .ask op args yes no, F, K => by
    unfold Cases.goTo
    split
    · exact Cases.goTo_unsaid yes F _
    · exact Cases.goTo_unsaid no F _

/-- The same cells keep fields to themselves. -/
theorem Cases.goTo_secret : ∀ (c : Cases M.toSorts α) (F : Filling M.toSorts) (K : Knowledge M.toSorts), (c.goTo F K).filling.secret = F.secret
  | .leaf _, _, _ => rfl
  | .term t rest, F, K => Cases.goTo_secret rest (F.also t) (K.also t)
  | .ask op args yes no, F, K => by
    unfold Cases.goTo
    split
    · exact Cases.goTo_secret yes F _
    · exact Cases.goTo_secret no F _

/-- The same cells may change. -/
theorem Cases.goTo_fixed : ∀ (c : Cases M.toSorts α) (F : Filling M.toSorts) (K : Knowledge M.toSorts), (c.goTo F K).filling.fixed = F.fixed
  | .leaf _, _, _ => rfl
  | .term t rest, F, K => Cases.goTo_fixed rest (F.also t) (K.also t)
  | .ask op args yes no, F, K => by
    unfold Cases.goTo
    split
    · exact Cases.goTo_fixed yes F _
    · exact Cases.goTo_fixed no F _

/-- On the way nothing changes but what the Symbols of the terms are. -/
theorem Cases.goTo_unknown : ∀ (c : Cases M.toSorts α) (F : Filling M.toSorts) (K : Knowledge M.toSorts) {r : Ref}, (∀ t ∈ c.terms, (r : Nat) ≠ t.ref) →
    (c.goTo F K).filling.unknown r = F.unknown r
  | .leaf _, _, _, _, _ => rfl
  | .term t rest, F, K, r, h => (Cases.goTo_unknown rest (F.also t) (K.also t) fun t ht => h t (List.mem_cons_of_mem _ ht)).trans (ite_eq_right fun c => h t List.mem_cons_self c.1)
  | .ask op args yes no, F, K, r, h => by
    unfold Cases.goTo
    split
    · exact Cases.goTo_unknown yes F _ fun t ht => h t (List.mem_append_left _ ht)
    · exact Cases.goTo_unknown no F _ fun t ht => h t (List.mem_append_right _ ht)

/-- And what the marks of the terms are. -/
theorem Cases.goTo_marks : ∀ (c : Cases M.toSorts α) (F : Filling M.toSorts) (K : Knowledge M.toSorts) {r : Nat}, (∀ t ∈ c.terms, r ≠ t.ref) → (c.goTo F K).filling.marks r = F.marks r
  | .leaf _, _, _, _, _ => rfl
  | .term t rest, F, K, r, h => (Cases.goTo_marks rest (F.also t) (K.also t) fun t ht => h t (List.mem_cons_of_mem _ ht)).trans (ite_eq_right fun c => h t List.mem_cons_self c.1)
  | .ask op args yes no, F, K, r, h => by
    unfold Cases.goTo
    split
    · exact Cases.goTo_marks yes F _ fun t ht => h t (List.mem_append_left _ ht)
    · exact Cases.goTo_marks no F _ fun t ht => h t (List.mem_append_right _ ht)

end

end Facts
