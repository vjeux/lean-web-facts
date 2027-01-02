import EcmaEngine.DateSteps
import EcmaEngine.PropertyCorrect
import Facts.Grows

/-!
# A call of a built-in function

What [[Call]] of a built-in function (§10.3.1) does besides the function's own steps: it puts an execution context on the stack, and takes it away again at the end. So a theorem about the steps of a
function, such as `hasOwnProperty`, `push` or `exec`, is one about its call, too (`built_in`, spec 025 FR5).
-/

namespace Facts.BuiltIn

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Dates
open EcmaEngine.ShortcutCorrect.Properties (eval_slot kept_field)

/-- The algorithms of such a call. -/
def calling : List AlgId := [n%"Call", n%"IsCallable", n%"built-in function object.[[Call]]", n%"BuiltinCallOrConstruct"]

literal_program Steps := lower Ecma.Gen.Es2026.program parser for calling

/-- A program has these steps as the standard has them. -/
def HasCalls (P : Machine.Program) : Prop := ∀ a ∈ calling, P.def? a = (Steps.def? a).map Def.plain

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' σ'' : M.Store} {cx : List Ref} {ag : Ref}

theorem HasCalls.fetch (has : HasCalls P) {a : AlgId} (ha : a ∈ calling) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Steps a pc := fetch_same (has a ha) pc

/-! ## Steps that change the stack of contexts -/

/-- The activation returns a value to whoever called it, and from the stack `cx'` it comes to the stack `cx`. -/
def EndsOn (P : Machine.Program) (H : HostOps M) (cx' cx : List Ref) (ag : Ref) (σ : M.Store) (a : AlgId) (pc : Nat) (L : Locals M) (Q : Value M → M.Store → Prop) : Prop :=
  ∀ dst a' pc' L' dst' below, ∃ k v σ', Comes P H ag k cx' (.alg a pc L dst :: .alg a' pc' L' dst' :: below) σ cx (.alg a' pc' (setLocal L' dst v) dst' :: below) σ' ∧ Q v σ'

section
variable {cx' cx₁ : List Ref} {a : AlgId} {pc d : Nat} {L : Locals M} {p : Notation.StepPath} {Q Q₁ : Value M → M.Store → Prop}

/-- When the stack is the same at the end, that's what `Ends` says. -/
theorem EndsOn.ends (h : EndsOn P H cx cx ag σ a pc L Q) : Ends P H cx ag anywhere σ a pc L Q := fun dst a' pc' L' dst' below _ => h dst a' pc' L' dst' below

theorem EndsOn.goes {k pc₁ : Nat} {L₁ : Locals M} (hg : ∀ dst below, GoesTo P H cx' ag k (.alg a pc L dst :: below) σ (.alg a pc₁ L₁ dst :: below) σ') (next : EndsOn P H cx' cx ag σ' a pc₁ L₁ Q) :
    EndsOn P H cx' cx ag σ a pc L Q := fun dst a' pc' L' dst' below => by
  obtain ⟨j, v, σ₁, hj, hq⟩ := next dst a' pc' L' dst' below
  exact ⟨k + j, v, σ₁, (hg dst _).comes.trans hj, hq⟩

theorem EndsOn.eval {e : Exp} {v : Value M} (hf : Machine.fetch P a pc = some ⟨p, .eval d e⟩) (he : ∀ E : Env M, E.prog = P → E.context = cx' → Machine.eval E L e σ = .ok v σ')
    (next : EndsOn P H cx' cx ag σ' a (pc + 1) (setLocal L d v) Q) : EndsOn P H cx' cx ag σ a pc L Q := .goes (fun _ _ => goes_eval hf (he _ rfl rfl)) next

theorem EndsOn.no {t : Test} {skip : Nat} (hf : Machine.fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E : Env M, E.prog = P → E.context = cx' → test E L t σ = .ok false σ)
    (next : EndsOn P H cx' cx ag σ a (pc + 1 + skip) L Q) : EndsOn P H cx' cx ag σ a pc L Q := .goes (fun _ _ => goes_no hf (ht _ rfl rfl)) next

theorem EndsOn.yes {t : Test} {skip : Nat} (hf : Machine.fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E : Env M, E.prog = P → E.context = cx' → test E L t σ = .ok true σ)
    (next : EndsOn P H cx' cx ag σ a (pc + 1) L Q) : EndsOn P H cx' cx ag σ a pc L Q := .goes (fun _ _ => goes_yes hf (ht _ rfl rfl)) next

/-- An action, which can change the stack. -/
theorem EndsOn.act {act : Notation.Action} {args : List Exp} {vs : List (Value M)} (hf : Machine.fetch P a pc = some ⟨p, .act act args⟩)
    (he : ∀ E : Env M, E.prog = P → E.context = cx' → evalArgs E L args σ = .ok vs σ) (ha : ∀ E : Env M, E.prog = P → E.context = cx' → Act.run act E vs σ cx' = .ok σ' cx₁)
    (next : EndsOn P H cx₁ cx ag σ' a (pc + 1) L Q) : EndsOn P H cx' cx ag σ a pc L Q := fun dst a' pc' L' dst' below => by
  obtain ⟨j, v, σ₁, hj, hq⟩ := next dst a' pc' L' dst' below
  exact ⟨1 + j, v, σ₁, (goes_act hf (he _ rfl rfl) (ha _ rfl rfl)).trans hj, hq⟩

theorem EndsOn.ret {e : Exp} {v : Value M} (hf : Machine.fetch P a pc = some ⟨p, .ret e⟩) (he : ∀ E : Env M, E.prog = P → E.context = cx → Machine.eval E L e σ = .ok v σ') (hq : Q v σ') :
    EndsOn P H cx cx ag σ a pc L Q := fun _ _ _ _ _ _ => ⟨1, v, σ', (goes_ret hf (he _ rfl rfl)).comes, hq⟩

/-- `?` of a normal completion in a local. -/
theorem EndsOn.unwrap {x : Nat} {v : Value M} (hf : Machine.fetch P a pc = some ⟨p, .returnIfAbrupt d (.var x)⟩) (hx : local? L x = .normal v)
    (next : EndsOn P H cx' cx ag σ a (pc + 1) (setLocal L d v) Q) : EndsOn P H cx' cx ag σ a pc L Q :=
  .goes (fun _ _ => goes_unwrap hf (by show readLocal (local? L x) σ = _; rw [hx]; rfl)) next

/-- A call, when it is known which steps it runs, and what their parameters have. -/
theorem EndsOn.calls {f : Callee} {args : List Exp} {vs vs' vs'' : List (Value M)} {b : AlgId} {lenient : Bool} {q : Proc} (hf : Machine.fetch P a pc = some ⟨p, .call d f args⟩)
    (ha : ∀ E : Env M, E.prog = P → E.context = cx' → evalArgs E L args σ = .ok vs σ) (hm : tooMuch σ cx' f vs = none)
    (hr : ∀ E : Env M, E.prog = P → resolve E σ f vs = .ok ⟨b, vs', lenient⟩) (hd : P.def? b = some (.proc q)) (hs : q.shortcut = none) (hb : bindArgs lenient q.params vs' σ = .ok vs'' σ'')
    (inner : Ends P H cx' ag anywhere σ'' q.id 0 (initialLocals vs'' q.size) Q₁) (next : ∀ v σ', Q₁ v σ' → EndsOn P H cx' cx ag σ' a (pc + 1) (setLocal L d v) Q) :
    EndsOn P H cx' cx ag σ a pc L Q := fun dst a' pc' L' dst' below => by
  obtain ⟨j, v, σ₁, hj, hq₁⟩ := inner d a (pc + 1) L dst (.alg a' pc' L' dst' :: below) trivial
  obtain ⟨k, w, σ₂, hk, hq⟩ := next v σ₁ hq₁ dst a' pc' L' dst' below
  exact ⟨1 + j + k, w, σ₂, ((goes_to hf (ha _ rfl rfl) hm (hr _ rfl) hd hb (known_plain hs ..)).trans hj).comes.trans hk, hq⟩

end

/-! ## The call -/

/-- A built-in function that isn't asynchronous, whose steps are those of `b`. -/
structure IsBuiltIn (σ : M.Store) (f : Ref) (b : AlgId) (realm : Ref) : Prop where
  realm : M.field σ f n%"Realm" = .record realm
  async : M.field σ f n%"Async" = .bool false
  behaviour : M.field σ f n%"Behaviour" = .alg b

theorem IsBuiltIn.keeps {f b realm : Ref} (h : IsBuiltIn σ f b realm) (hk : Keeps σ σ') : IsBuiltIn σ' f b realm :=
  ⟨hk.field h.realm nofun, hk.field h.async nofun, hk.field h.behaviour nofun⟩

theorem depth_at (σ : M.Store) (c : Ref) (cx : List Ref) : Act.depth? σ (c :: cx) = match M.field σ c n%"depth" with
    | .math (.int (.ofNat n)) => some n
    | _ => none := rfl

/-- What the steps of a function find at their beginning: on the top of the stack is a new context with the function's realm, and one more context counts for the limit on nested calls. -/
structure Begun (σ τ : M.Store) (c top : Ref) (cx : List Ref) (realm : Ref) : Prop where
  adds : Adds σ τ
  new : M.contents σ c = .none M.toSorts
  there : M.kind τ c ≠ none
  realm : M.field τ c n%"Realm" = .record realm
  depth : Act.contextDepth τ (c :: top :: cx) = Act.contextDepth σ (top :: cx) + 1

/-- A field of something in the store gets a value. -/
theorem field_put {τ : M.Store} {c : Ref} (there : M.kind τ c ≠ none) (f : Name) (v : Value M) :
    M.kind (M.setField τ c f v) c ≠ none ∧ ∀ g, M.field (M.setField τ c f v) c g = if g = f then v else M.field τ c g := by
  have at_ : M.contents (M.setField τ c f v) c = { M.contents τ c with fields := setIn f v (M.fields τ c) } := (M.laws.setField_eq τ c f v there c).trans (ite_eq_left rfl)
  refine ⟨by rw [show M.kind (M.setField τ c f v) c = M.kind τ c from congrArg Contents.kind at_]; exact there, fun g => ?_⟩
  rw [M.laws.fields_eq, M.laws.fields_eq, show M.fields (M.setField τ c f v) c = setIn f v (M.fields τ c) from congrArg Contents.fields at_, find?_setIn]

section
variable (has : HasCalls P)
include has

/-- BuiltinCallOrConstruct (§10.3.3) for a call: a context for the function goes onto the stack, its steps run with that on the top, and then the context goes away. `after` says what the steps come to,
wherever something new was made before them; the values of their parameters are `vs`. -/
theorem built_in {f l realm top : Ref} {b : AlgId} {this : Value M} {ws : List (Value M)} {Q : Value M → M.Store → Prop} (is : IsBuiltIn σ f b realm) (hl : IsList σ l ws) (hrun : M.kind σ top ≠ none)
    (after : ∀ (c : Ref) (τ : M.Store), Begun σ τ c top cx realm → ∃ vs τ₁, (∀ q, P.def? b = some (.proc q) → bindArgs true q.params (this :: .undefined :: ws) τ = .ok vs τ₁) ∧
      EndsIn P H (c :: top :: cx) ag τ₁ b vs fun w τ' => ∃ v : LanguageValue M.toSorts, w = .normal v.val ∧ M.kind τ' c ≠ none ∧ Q w τ')
    (holds : ∀ {τ' : M.Store} {c : Ref} {w : Value M}, M.contents σ c = .none M.toSorts → M.kind τ' c ≠ none → Q w τ' → Q w (M.setField τ' c n%"depth" .absent)) :
    EndsIn P H (top :: cx) ag σ n%"BuiltinCallOrConstruct" [.obj f, this, .list l, .undefined] Q := by
  have at_ := has.fetch (a := n%"BuiltinCallOrConstruct") (by decide)
  refine ⟨_, has n%"BuiltinCallOrConstruct" (by decide), rfl, rfl, EndsOn.ends ?_⟩
  refine .eval (at_ 0) (v := .record top) (σ' := σ) (fun E _ hc => ?_) (.yes (at_ 1) (fun E _ _ => rfl) (.act (at_ 2) (fun E _ _ => rfl) (fun E _ _ => rfl) ?_))
  · show Prim.runningContext E [] σ = _
    unfold Prim.runningContext; rw [hc]; rfl
  -- a new context
  generalize hm : M.alloc σ n%"execution context" [] = made
  obtain ⟨c, τ₀⟩ := made
  have new : M.contents σ c = .none M.toSorts := by have := M.laws.alloc_new σ n%"execution context" []; rw [hm] at this; exact this
  have a₀ : Adds σ τ₀ := by have := Adds.record (σ := σ) .none n%"execution context" []; rw [hm] at this; exact this
  have here := M.laws.alloc_contents σ n%"execution context" [] c
  rw [hm, ite_eq_left rfl] at here
  have t₀ : M.kind τ₀ c ≠ none := by rw [show M.kind τ₀ c = some n%"execution context" from congrArg Contents.kind here]; exact nofun
  have f₀ (g : Name) : M.field τ₀ c g = .absent := by rw [M.laws.fields_eq, show M.fields τ₀ c = [] from congrArg Contents.fields here]; rfl
  refine .eval (at_ 3) (v := .record c) (σ' := τ₀) (fun E _ _ => ?_) ?_
  · show (match M.alloc σ n%"execution context" [] with | (r, σ) => (.ok (.record r) σ : Res M (Value M))) = _
    rw [hm]
  -- with its function, its realm, and no script
  have t₁ := field_put t₀ n%"Function" (.obj f)
  have a₁ := a₀.field new t₀ n%"Function" (.obj f)
  have t₂ := field_put t₁.1 n%"Realm" (.record realm)
  have a₂ := a₁.field new t₁.1 n%"Realm" (.record realm)
  have t₃ := field_put t₂.1 n%"ScriptOrModule" .null
  have a₃ := a₂.field new t₂.1 n%"ScriptOrModule" .null
  have is₁ := is.keeps a₁.keeps
  refine .act (at_ 4) (vs := [.record c, .enum n%"Function", .obj f]) (fun E _ _ => rfl) (fun E _ _ => rfl) (.eval (at_ 5) (v := .record realm) (σ' := M.setField τ₀ c n%"Function" (.obj f))
    (fun E _ _ => eval_slot rfl is₁.realm nofun) (.act (at_ 6) (vs := [.record c, .enum n%"Realm", .record realm]) (fun E _ _ => rfl) (fun E _ _ => rfl)
    (.act (at_ 7) (vs := [.record c, .enum n%"ScriptOrModule", .null]) (fun E _ _ => rfl) (fun E _ _ => rfl) (.act (at_ 8) (vs := [.record c]) (fun E _ _ => rfl) (fun E _ _ => rfl) ?_))))
  have realm₁ : M.field (M.setField (M.setField (M.setField τ₀ c n%"Function" (.obj f)) c n%"Realm" (.record realm)) c n%"ScriptOrModule" .null) c n%"Realm" = .record realm := by
    rw [t₃.2, ite_eq_right (by decide), t₂.2, ite_eq_left rfl]
  have depth₁ : M.field (M.setField (M.setField (M.setField τ₀ c n%"Function" (.obj f)) c n%"Realm" (.record realm)) c n%"ScriptOrModule" .null) c n%"depth" = .absent := by
    rw [t₃.2, ite_eq_right (by decide), t₂.2, ite_eq_right (by decide), t₁.2, ite_eq_right (by decide), f₀]
  generalize M.setField (M.setField (M.setField τ₀ c n%"Function" (.obj f)) c n%"Realm" (.record realm)) c n%"ScriptOrModule" .null = τ₁ at t₃ a₃ realm₁ depth₁
  -- it goes onto the stack, and counts
  have ne : top ≠ c := by rintro rfl; exact (there_of_kind hrun) new
  have top₁ : Act.depth? τ₁ (top :: cx) = Act.depth? σ (top :: cx) := by
    rw [depth_at, depth_at, kept_field a₃.keeps (there_of_kind hrun)]
  have pushed : ∃ τ₂, (∀ E : Env M, Act.pushContext E [.record c] τ₁ (top :: cx) = .ok τ₂ (c :: top :: cx)) ∧ Begun σ τ₂ c top cx realm := by
    cases hd : Act.depth? σ (top :: cx) with
    | none =>
      refine ⟨τ₁, fun E => ?_, a₃, new, t₃.1, realm₁, ?_⟩
      · unfold Act.pushContext; rw [top₁, hd]
      · unfold Act.contextDepth
        rw [hd, show Act.depth? τ₁ (c :: top :: cx) = none by rw [depth_at, depth₁]]; rfl
    | some n =>
      have t₄ := field_put t₃.1 n%"depth" (.math (.int (.ofNat (n + 1))))
      refine ⟨M.setField τ₁ c n%"depth" (.math (.int (.ofNat (n + 1)))), fun E => ?_, a₃.field new t₃.1 _ _, new, t₄.1, (t₄.2 _).trans ((ite_eq_right (by decide)).trans realm₁), ?_⟩
      · unfold Act.pushContext; rw [top₁, hd]
      · unfold Act.contextDepth
        rw [hd, show Act.depth? (M.setField τ₁ c n%"depth" (.math (.int (.ofNat (n + 1))))) (c :: top :: cx) = some (n + 1) by
          rw [depth_at, (t₄.2 _).trans (ite_eq_left rfl)]]
  obtain ⟨τ₂, pushed, begun⟩ := pushed
  have is₂ := is.keeps begun.adds.keeps
  have hl₂ := hl.keeps begun.adds.keeps
  refine .act (at_ 9) (vs := [.record c]) (fun E _ _ => rfl) (fun E _ _ => pushed E) (.no (at_ 10) (fun E _ _ => ?_) ?_)
  · exact (test_is (v := .bool false) (w := .bool true) (eval_slot rfl is₂.async nofun) rfl).trans rfl
  obtain ⟨vs, τ₃, binds, q, hd, hs, -, inner⟩ := after c τ₂ begun
  refine .calls (at_ 17) (vs := [.obj f, this, .list l, .undefined]) (fun E _ _ => rfl) rfl (fun E _ => ?_) hd hs (binds q hd) inner fun w τ' ⟨v, e, there, hq⟩ => ?_
  · show (match M.field τ₂ f n%"Behaviour" with
      | .alg a => Except.ok (⟨a, this :: .undefined :: M.elems τ₂ l, true⟩ : Target M)
      | .closure a caps => _
      | _ => _) = _
    rw [is₂.behaviour, hl₂.2]
  subst e
  -- the context goes away again
  have forgotten : ∃ τ'', (∀ E : Env M, Act.restoreContext E [.record c, .record top] τ' (c :: top :: cx) = .ok τ'' (top :: cx)) ∧ Q (.normal v.val) τ'' := by
    have restores (E : Env M) : Act.restoreContext E [.record c, .record top] τ' (c :: top :: cx) = .ok (Act.forgetDepth τ' (c :: top :: cx)) (top :: cx) := by
      show (match Nat.beq c c && Nat.beq top top with | true => _ | false => _) = _
      rw [Nat.beq_refl, Nat.beq_refl]; rfl
    cases hd : Act.depth? τ' (c :: top :: cx) with
    | none =>
      refine ⟨τ', fun E => (restores E).trans ?_, hq⟩
      unfold Act.forgetDepth; rw [hd]
    | some n =>
      refine ⟨M.setField τ' c n%"depth" .absent, fun E => (restores E).trans ?_, holds new there hq⟩
      unfold Act.forgetDepth; rw [hd]
  obtain ⟨τ'', restores, hq⟩ := forgotten
  refine .eval (at_ 18) (v := .normal v.val) (σ' := τ') (fun E _ _ => ?_) (.act (at_ 19) (vs := [.record c, .record top]) (fun E _ _ => rfl) (fun E _ _ => restores E)
    (.unwrap (at_ 20) rfl (.ret (at_ 21) (v := .normal v.val) (σ' := τ'') (fun E _ _ => ?_) hq)))
  · rfl
  · show toCompletion (readLocal (local? _ 10) τ'') = _
    rw [local?_same _ (show 10 < 11 by decide)]
    have := v.isLanguageValue
    cases hv : v.val <;> first | rfl | (rw [hv] at this; cases this)

end

end Facts.BuiltIn
