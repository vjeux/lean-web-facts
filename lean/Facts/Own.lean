import EcmaEngine.PropertyCorrect
import Facts.Grows

/-!
# Whether an object has a property itself

`hasOwnProperty.call(o, k)` (§20.1.3.2) for a String or a Symbol `k` and an object `o` with the ordinary internal methods, whatever properties it has. It returns whether the object has one with that key, and
leaves nothing behind but new Records (spec 025 FR5). The String can be any one, also one that nobody knows.

What is asked of the program is that it has these algorithms as ES2026 has them, and nothing of any others.
-/

namespace Facts.Own

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_var evalAll_two test_is test_not)

/-- The algorithms that read an own property of an ordinary object. -/
def owning : List AlgId := [n%"ordinary object.[[GetOwnProperty]]", n%"OrdinaryGetOwnProperty"]

/-- A program has them as ES2026 has them, and its ordinary objects have the internal methods of ES2026. -/
structure HasOwning (P : Machine.Program) : Prop where
  steps : ∀ a ∈ owning, P.def? a = (Es2026.def? a).map Def.plain
  objects : P.objects.find? n%"ordinary object" = Es2026.objects.find? n%"ordinary object"

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ τ : M.Store}

theorem HasOwning.fetch (has : HasOwning P) {a : AlgId} (ha : a ∈ owning) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

/-- A new Record that gets its fields one after the other. -/
structure Filling (σ τ : M.Store) (d : Ref) (k : Name) : Prop where
  adds : Adds σ τ
  new : M.contents σ d = .none M.toSorts
  kind : M.kind τ d = some k

theorem Filling.field {d : Ref} {k : Name} (h : Filling σ τ d k) (f : Name) (v : Value M) : Filling σ (M.setField τ d f v) d k where
  adds := .field h.adds h.new (by rw [h.kind]; exact nofun) f v
  new := h.new
  kind := (kind_setField (by rw [h.kind]; exact nofun) f v d).trans h.kind

/-- Every property has these attributes. -/
theorem attribute_of (p : Property M.toSorts) : ∃ e c : Bool, Prim.attributeOf p n%"Enumerable" = some (.bool e) ∧ Prim.attributeOf p n%"Configurable" = some (.bool c) := by
  cases p with
  | data v w e c => exact ⟨e, c, rfl, rfl⟩
  | accessor g s e c => exact ⟨e, c, rfl, rfl⟩

/-- Whether a property can be seen in a loop over the properties. -/
def isEnumerable : Property M.toSorts → Bool
  | .data _ _ e _ | .accessor _ _ e _ => e

/-- The fields of the Property Descriptor of a property (§6.2.6), in the order in which OrdinaryGetOwnProperty sets them. -/
def describing : Property M.toSorts → List (Name × Value M)
  | .data v w e c => [(n%"Value", v.val), (n%"Writable", .bool w), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)]
  | .accessor g s e c => [(n%"Get", g.val), (n%"Set", s.val), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)]

/-- A new Property Descriptor that says all of a property. -/
structure Describes (σ τ : M.Store) (d : Ref) (p : Property M.toSorts) : Prop where
  new : M.contents σ d = .none M.toSorts
  kind : M.kind τ d = some n%"Property Descriptor"
  fields : M.fields τ d = describing p

/-- What [[GetOwnProperty]] returns for a property, or for none: the store only got a new Record. -/
def OwnIs (σ : M.Store) : Option (Property M.toSorts) → Value M → M.Store → Prop
  | none, x, σ' => Adds σ σ' ∧ x = .normal .undefined
  | some p, x, σ' => Adds σ σ' ∧ ∃ d, x = .normal (.record d) ∧ Describes σ σ' d p

/-- An internal method of an object that is the one of ordinary objects. -/
theorem ordinary_is (objects : P.objects.find? n%"ordinary object" = Es2026.objects.find? n%"ordinary object") {o : Ref} {m : Name} {a : AlgId} (h : hasOrdinary σ o m = true)
    (hm : (Es2026.objects.find? n%"ordinary object").bind (find? m) = some a) (E : Env M) (hE : E.prog = P) : internalMethodOf E σ o m = .alg a := by
  unfold hasOrdinary at h
  split at h
  case h_2 => cases h
  next hf =>
  unfold internalMethodOf Prim.methodOf
  rw [hf, hE, objects]
  cases ho : Es2026.objects.find? n%"ordinary object" with
  | none => rw [ho] at hm; cases hm
  | some ms => rw [ho] at hm; simp only; rw [show find? m ms = some a from hm]

section
variable (has : HasOwning P)
include has

/-- §10.1.5.1, when the object has no such property. -/
theorem ordinary_none {o : Ref} {k : Key M.toSorts} (h : M.prop σ o k = none) :
    EndsIn P H cx ag σ n%"OrdinaryGetOwnProperty" [.obj o, k.val] fun v σ' => v = .undefined ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"OrdinaryGetOwnProperty") (by decide)
  refine ⟨_, has.steps n%"OrdinaryGetOwnProperty" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => test_not (b := false) (test_pred (evalAll_two rfl (eval_var rfl (key_there k))) ?_))
    (.ret (at_ 1) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩
  show (match k.val.key? with | some k => Except.ok (M.prop σ o k).isSome | none => _) = _
  rw [key_key]; show Except.ok (M.prop σ o k).isSome = _; rw [h]; rfl

/-- §10.1.5.1, when it has one, of any kind: the Property Descriptor is new, and nothing else has changed. -/
theorem ordinary_some {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (there : There σ o) (h : M.prop σ o k = some p) :
    EndsIn P H cx ag σ n%"OrdinaryGetOwnProperty" [.obj o, k.val] fun x σ' => Adds σ σ' ∧ ∃ d, x = .record d ∧ Describes σ σ' d p := by
  have at_ := has.fetch (a := n%"OrdinaryGetOwnProperty") (by decide)
  let d := (M.alloc σ n%"Property Descriptor" []).1
  let σ₁ := (M.alloc σ n%"Property Descriptor" []).2
  have new : M.contents σ d = .none M.toSorts := M.laws.alloc_new ..
  have made : M.contents σ₁ d = { Contents.none M.toSorts with kind := some n%"Property Descriptor" } := (M.laws.alloc_contents ..).trans (ite_eq_left rfl)
  have f₁ : Filling σ σ₁ d n%"Property Descriptor" := ⟨.record .none _ _, new, congrArg Contents.kind made⟩
  have set {τ : M.Store} (hd : Filling σ τ d n%"Property Descriptor") (f : Name) (x : Value M) : M.fields (M.setField τ d f x) d = setIn f x (M.fields τ d) := by
    show (M.contents _ d).fields = _
    rw [M.laws.setField_eq τ d f x (by rw [hd.kind]; exact nofun) d, ite_eq_left rfl]
  have says {τ : M.Store} (hk : Filling σ τ d n%"Property Descriptor") {E : Env M} {L : Locals M} {a : Name} {x : Value M} (h2 : local? L 2 = .record d) (h3 : local? L 3 = .prop o k.val)
      (ha : Prim.attributeOf p a = some x) : evalAll E L [.var 2, .prim .attribute [.var 3, .lit (.field a)]] τ = .ok [.record d, x] τ := by
    refine evalAll_two (eval_var h2 nofun) ?_
    show runPrim .attribute E (prependTo (local? L 3) (.ok [.enum a] τ)) = _
    rw [h3]
    show (match Prim.propertyOf τ o k.val with | some p => _ | none => _) = _
    rw [property_of ((kept_prop hk.adds.keeps there k).trans h)]
    show (match Prim.attributeOf p a with | some v => Prim.pure v τ | none => _) = _
    rw [ha]; rfl
  have kind {τ : M.Store} (hk : Filling σ τ d n%"Property Descriptor") (E : Env M) (L : Locals M) (q : Notation.Pred) (b : Bool) (h3 : local? L 3 = .prop o k.val)
      (hq : predicate E τ q [.prop o k.val] = .ok b) : test E L (.pred q [.var 3]) τ = .ok b τ := by
    refine test_pred (vs := [.prop o k.val]) ?_ hq
    show andThen (evalAll E L []) (readLocal (local? L 3) τ) = _
    rw [h3]; rfl
  refine ⟨_, has.steps n%"OrdinaryGetOwnProperty" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_not (b := true) (test_pred (evalAll_two rfl (eval_var rfl (key_there k))) ?_)) ?_⟩
  · show (match k.val.key? with | some k => Except.ok (M.prop σ o k).isSome | none => _) = _
    rw [key_key]; show Except.ok (M.prop σ o k).isSome = _; rw [h]; rfl
  refine .eval (at_ 2) (v := .record d) (σ' := σ₁) (fun E _ => rfl) (.eval (at_ 3) (v := .prop o k.val) (fun E _ => rfl) ?_)
  have at₁ := property_of ((kept_prop f₁.adds.keeps there k).trans h)
  have last {τ : M.Store} (hk : Filling σ τ d n%"Property Descriptor") (fs : List (Name × Value M)) (hf : M.fields τ d = fs) {L : Locals M} (h2 : local? L 2 = .record d) (h3 : local? L 3 = .prop o k.val)
      (he : ∀ e c, Prim.attributeOf p n%"Enumerable" = some (.bool e) → Prim.attributeOf p n%"Configurable" = some (.bool c) → setIn n%"Configurable" (.bool c) (setIn n%"Enumerable" (.bool e) fs) = describing p) :
      Ends P H cx ag anywhere τ n%"OrdinaryGetOwnProperty" 11 L fun x σ' => Adds σ σ' ∧ ∃ d, x = .record d ∧ Describes σ σ' d p := by
    obtain ⟨e, c, ha, hb⟩ := attribute_of p
    have k₂ := hk.field n%"Enumerable" (.bool e)
    have k₃ := k₂.field n%"Configurable" (.bool c)
    refine .put (at_ 11) (fun E _ => says hk h2 h3 ha) (.put (at_ 12) (fun E _ => says k₂ h2 h3 hb) (.ret (at_ 13) (fun E _ => eval_var h2 nofun) ⟨k₃.adds, d, rfl, new, k₃.kind, ?_⟩))
    rw [set k₂, set hk, hf]; exact he e c ha hb
  cases p with
  | data v w e c =>
    have f₂ := f₁.field n%"Value" v.val
    have f₃ := f₂.field n%"Writable" (.bool w)
    refine .yes (at_ 4) (fun E _ => kind f₁ E _ _ true rfl ?_) (.put (at_ 5) (fun E _ => says f₁ rfl rfl rfl) (.put (at_ 6) (fun E _ => says f₂ rfl rfl rfl) (.jump (at_ 7) (last f₃ _ rfl rfl rfl fun e' c' he hc => ?_))))
    · show (match Prim.propertyOf σ₁ o k.val with | some p => _ | none => _) = _
      rw [at₁]
    · cases he; cases hc
      rw [set f₂, set f₁, show M.fields σ₁ d = [] from congrArg Contents.fields made]
      have : setIn n%"Value" v.val [] = [(n%"Value", v.val)] := by
        have := v.isLanguageValue
        cases hv : v.val <;> first | rfl | (rw [hv] at this; cases this)
      rw [this]; rfl
  | accessor g s e c =>
    have f₂ := f₁.field n%"Get" g.val
    have f₃ := f₂.field n%"Set" s.val
    refine .no (at_ 4) (fun E _ => kind f₁ E _ _ false rfl ?_) (.assert (at_ 8) (fun E _ => kind f₁ E _ _ true rfl ?_) (.put (at_ 9) (fun E _ => says f₁ rfl rfl rfl) (.put (at_ 10) (fun E _ => says f₂ rfl rfl rfl)
      (last f₃ _ rfl rfl rfl fun e' c' he hc => ?_))))
    · show (match Prim.propertyOf σ₁ o k.val with | some p => _ | none => _) = _
      rw [at₁]
    · show (match Prim.propertyOf σ₁ o k.val with | some p => _ | none => _) = _
      rw [at₁]
    · cases he; cases hc
      rw [set f₂, set f₁, show M.fields σ₁ d = [] from congrArg Contents.fields made]
      have one : setIn n%"Get" g.val [] = [(n%"Get", g.val)] := by
        have := g.isLanguageValue
        cases hv : g.val <;> first | rfl | (rw [hv] at this; cases this)
      have two : setIn n%"Set" s.val [(n%"Get", g.val)] = [(n%"Get", g.val), (n%"Set", s.val)] := by
        have := s.isLanguageValue
        cases hv : s.val <;> first | rfl | (rw [hv] at this; cases this)
      rw [one, two]; rfl

/-- [[GetOwnProperty]] of an ordinary object (§10.1.5): *undefined*, or a new Property Descriptor of the property that it has. -/
theorem own {o : Ref} {k : Key M.toSorts} (there : There σ o) : EndsIn P H cx ag σ n%"ordinary object.[[GetOwnProperty]]" [.obj o, k.val] (OwnIs σ (M.prop σ o k)) := by
  have at_ := has.fetch (a := n%"ordinary object.[[GetOwnProperty]]") (by decide)
  refine ⟨_, has.steps n%"ordinary object.[[GetOwnProperty]]" (by decide), rfl, rfl, ?_⟩
  cases h : M.prop σ o k with
  | none =>
    refine .gives (at_ 0) (vs := [.obj o, k.val]) (fun E _ => rfl) (ordinary_none has h) fun v σ₁ ⟨e, k⟩ => ?_
    subst e; subst k
    exact .ret (at_ 1) (fun E _ => rfl) ⟨.none, rfl⟩
  | some p =>
    refine .gives (at_ 0) (vs := [.obj o, k.val]) (fun E _ => rfl) (ordinary_some has there h) fun x σ₁ ⟨hk, d, e, hd⟩ => ?_
    subst e
    exact .ret (at_ 1) (fun E _ => rfl) ⟨hk, d, rfl, hd⟩

end

/-! ## hasOwnProperty -/

/-- The algorithms between `hasOwnProperty` and the question to the object, as far as a String, a Symbol and an object come. -/
def asking : List AlgId := [n%"%Object.prototype.hasOwnProperty%", n%"ToPropertyKey", n%"ToPrimitive", n%"ToString", n%"ToObject"]

/-- How HasOwnProperty asks an object for its property: ES2026 calls [[GetOwnProperty]], and a page an algorithm that stops for some names first. This is what has to hold of the answer. -/
structure Asks (P : Machine.Program) (σ : M.Store) (H : HostOps M) (o : Ref) (k : Key M.toSorts) : Prop where
  steps : ∀ a ∈ asking, P.def? a = (Es2026.def? a).map Def.plain
  /-- Its own steps, when it is known what the question gives. -/
  asked : ∀ (cx : List Ref) (ag : Ref), EndsIn P H cx ag σ n%"HasOwnProperty" [.obj o, k.val] fun v σ' => v = .normal (.bool (M.prop σ o k).isSome) ∧ Adds σ σ'

/-- HasOwnProperty (§7.3.12) of ES2026. -/
theorem asks_of_steps (has : HasOwning P) (steps : ∀ a ∈ n%"HasOwnProperty" :: asking, P.def? a = (Es2026.def? a).map Def.plain) {o : Ref} {k : Key M.toSorts} (there : There σ o)
    (ordinary : hasOrdinary σ o n%"GetOwnProperty" = true) : Asks P σ H o k where
  steps a ha := steps a (.tail _ ha)
  asked cx ag := by
    have at_ (pc : Nat) := fetch_same (steps n%"HasOwnProperty" (.head _)) pc
    refine ⟨_, steps n%"HasOwnProperty" (.head _), rfl, rfl, .internal (at_ 0) (fun E _ => rfl) rfl (ordinary_is has.objects ordinary rfl) (own has there) fun x σ₁ hx => ?_⟩
    cases h : M.prop σ o k with
    | none =>
      rw [h] at hx
      obtain ⟨adds, rfl⟩ := hx
      exact .unwrap (at_ 1) rfl (.yes (at_ 2) (fun E _ => rfl) (.ret (at_ 3) (fun E _ => rfl) ⟨rfl, adds⟩))
    | some p =>
      rw [h] at hx
      obtain ⟨adds, d, rfl, hd⟩ := hx
      exact .unwrap (at_ 1) rfl (.no (at_ 2) (fun E _ => rfl) (.ret (at_ 4) (fun E _ => rfl) ⟨rfl, adds⟩))

/-! ### On a page

There HasOwnProperty asks by another algorithm (`Facts.BuiltIns.ownPropertyOf`). Engines have more properties on functions and on errors than the standard, and where a script asks for one of these the run stops.
Every other object is asked as in ES2026. -/

/-- The steps of an algorithm with two parameters, whatever the places in its text are that they come from. -/
def hasCode (P : Machine.Program) (a : AlgId) (size : Nat) (is : List Instr → Bool) : Bool := match P.def? a with
  | some (.proc q) => Nat.beq q.id a && Nat.beq q.size size && decide (q.params = [.required, .required]) && is (q.code.toList.map (·.instr))
  | _ => false

def isGuardedAsking : List Instr → Bool
  | [.call 3 (.alg a) [.var 0, .var 1], .returnIfAbrupt 2 (.var 3), .branch (.is (.var 2) (.lit .undefined)) 1, .ret (.asCompletion (.lit (.bool false))), .ret (.asCompletion (.lit (.bool true)))] =>
    Nat.beq a n%"BuiltIns.OwnPropertyOf"
  | _ => false

def isGuardedOwn : List Instr → Bool
  | [.branch (.and [.hasInternalMethod (.var 0) c, .or _]) 1, .call 3 (.alg _) [], .call 3 (.internalMethod m) [.var 0, .var 1], .returnIfAbrupt 2 (.var 3),
      .branch (.and [.is (.var 2) (.lit .undefined), .hasSlot (.var 0) e, .or _]) 1, .call 3 (.alg _) [], .ret (.asCompletion (.var 2))] =>
    Nat.beq c n%"Call" && Nat.beq m n%"GetOwnProperty" && Nat.beq e n%"ErrorData"
  | _ => false

/-- Whether a program asks an object for its own property as the pages do. -/
def isGuarded (P : Machine.Program) : Bool := hasCode P n%"HasOwnProperty" 4 isGuardedAsking && hasCode P n%"BuiltIns.OwnPropertyOf" 4 isGuardedOwn

theorem hasCode_spec {a : AlgId} {size : Nat} {is : List Instr → Bool} (h : hasCode P.plain a size is = true) : ∃ q, P.plain.def? a = some (.proc q) ∧ q.id = a ∧ q.size = size ∧ q.params = [.required, .required] ∧
    q.shortcut = none ∧ is (q.code.toList.map (·.instr)) = true ∧ ∀ pc i, (q.code.toList.map (·.instr))[pc]? = some i → ∃ p, fetch P.plain a pc = some ⟨p, i⟩ := by
  unfold hasCode at h
  split at h
  · next q hq =>
    simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
    refine ⟨q, hq, h.1.1.1, h.1.1.2, h.1.2, ?_, h.2, fun pc i hi => ?_⟩
    · rw [def?_plain] at hq
      cases hd : P.def? a with
      | none => rw [hd] at hq; cases hq
      | some d => rw [hd] at hq; cases d with
        | host => cases hq
        | proc q' => cases hq; rfl
    · rw [List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨l, hl, rfl⟩ := hi
      refine ⟨l.at, ?_⟩
      unfold fetch
      rw [hq]
      show item? q.code pc = _
      rw [item?_eq]
      show q.code[pc]? = _
      rw [← Array.getElem?_toList]; exact hl
  · cases h

/-- An object of which no engine has more properties than the standard says: no function, and no error. -/
structure IsCommon (P : Machine.Program) (σ : M.Store) (o : Ref) : Prop where
  ordinary : hasOrdinary σ o n%"GetOwnProperty" = true
  call : ∀ E : Env M, E.prog = P → Ecma.Machine.hasInternalMethod E σ n%"Call" (.obj o) = false
  error : M.field σ o n%"ErrorData" = .absent

/-- HasOwnProperty on a page. -/
theorem asks_guarded (has : HasOwning P.plain) (steps : ∀ a ∈ asking, P.plain.def? a = (Es2026.def? a).map Def.plain) (guarded : isGuarded P.plain = true) {o : Ref} {k : Key M.toSorts} (there : There σ o)
    (common : IsCommon P.plain σ o) : Asks P.plain σ H o k where
  steps := steps
  asked cx ag := by
    unfold isGuarded at guarded
    rw [Bool.and_eq_true] at guarded
    obtain ⟨q, hq, id, size, params, plain, is, at_⟩ := hasCode_spec guarded.1
    obtain ⟨q', hq', id', size', params', plain', is', at'⟩ := hasCode_spec guarded.2
    -- the algorithm that stops for some names asks the object, as it is none of those
    have own_ : EndsIn P.plain H cx ag σ n%"BuiltIns.OwnPropertyOf" [.obj o, k.val] (OwnIs σ (M.prop σ o k)) := by
      revert is' at'
      generalize q'.code.toList.map (·.instr) = code
      intro is' at'
      unfold isGuardedOwn at is'
      split at is'
      · next c ors a' m e ors' a'' =>
        simp only [Bool.and_eq_true, Nat.beq_eq] at is'
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := is'
        obtain ⟨_, l₀⟩ := at' 0 _ rfl
        obtain ⟨_, l₂⟩ := at' 2 _ rfl
        obtain ⟨_, l₃⟩ := at' 3 _ rfl
        obtain ⟨_, l₄⟩ := at' 4 _ rfl
        obtain ⟨_, l₆⟩ := at' 6 _ rfl
        refine ⟨q', hq', plain', by rw [params']; cases k <;> rfl, ?_⟩
        rw [id', size']
        refine .no l₀ (fun E hE => ?_) (.internal l₂ (vs := [k.val]) (fun E _ => by cases k <;> rfl) rfl (ordinary_is has.objects common.ordinary rfl) (own has there) fun x σ₁ hx => ?_)
        · show ifTrue _ (.ok (Ecma.Machine.hasInternalMethod E σ n%"Call" (.obj o)) σ) = _
          rw [common.call E hE.prog]; rfl
        cases h : M.prop σ o k with
        | none =>
          rw [h] at hx
          obtain ⟨adds, rfl⟩ := hx
          refine .unwrap l₃ rfl (.no l₄ (fun E _ => ?_) (.ret l₆ (fun E _ => rfl) ⟨adds, rfl⟩))
          show ifTrue _ (.ok (isThere (M.field σ₁ o n%"ErrorData")) σ₁) = _
          rw [kept_field adds.keeps there, common.error]; rfl
        | some p =>
          rw [h] at hx
          obtain ⟨adds, d, rfl, hd⟩ := hx
          exact .unwrap l₃ rfl (.no l₄ (fun E _ => rfl) (.ret l₆ (fun E _ => rfl) ⟨adds, d, rfl, hd⟩))
      · cases is'
    revert is at_
    generalize q.code.toList.map (·.instr) = code
    intro is at_
    unfold isGuardedAsking at is
    split at is
    · next a' =>
      rw [Nat.beq_eq] at is
      subst is
      obtain ⟨_, l₀⟩ := at_ 0 _ rfl
      obtain ⟨_, l₁⟩ := at_ 1 _ rfl
      obtain ⟨_, l₂⟩ := at_ 2 _ rfl
      obtain ⟨_, l₃⟩ := at_ 3 _ rfl
      obtain ⟨_, l₄⟩ := at_ 4 _ rfl
      refine ⟨q, hq, plain, by rw [params]; cases k <;> rfl, ?_⟩
      rw [id, size]
      refine .gives l₀ (fun E _ => by cases k <;> rfl) own_ fun x σ₁ hx => ?_
      cases h : M.prop σ o k with
      | none =>
        rw [h] at hx
        obtain ⟨adds, rfl⟩ := hx
        exact .unwrap l₁ rfl (.yes l₂ (fun E _ => rfl) (.ret l₃ (fun E _ => rfl) ⟨rfl, adds⟩))
      | some p =>
        rw [h] at hx
        obtain ⟨adds, d, rfl, hd⟩ := hx
        exact .unwrap l₁ rfl (.no l₂ (fun E _ => rfl) (.ret l₄ (fun E _ => rfl) ⟨rfl, adds⟩))
    · cases is

/-- spec 025 FR5 (§20.1.3.2): **`hasOwnProperty.call(o, k)` returns whether `o` has a property with the key `k` itself**, for every String and Symbol `k` and every object `o` that is asked as `Asks` says, whatever
properties it has. Nothing that was in the store has changed (`Adds`). -/
theorem hasOwnProperty {o : Ref} {k : Key M.toSorts} {new : Value M} (asks : Asks P σ H o k) :
    EndsIn P H cx ag σ n%"%Object.prototype.hasOwnProperty%" [.obj o, new, k.val] fun v σ' => v = .normal (.bool (M.prop σ o k).isSome) ∧ Adds σ σ' := by
  have at₀ (pc : Nat) := fetch_same (asks.steps n%"%Object.prototype.hasOwnProperty%" (by decide)) pc
  have at₁ (pc : Nat) := fetch_same (asks.steps n%"ToPropertyKey" (by decide)) pc
  have at₂ (pc : Nat) := fetch_same (asks.steps n%"ToPrimitive" (by decide)) pc
  have at₃ (pc : Nat) := fetch_same (asks.steps n%"ToString" (by decide)) pc
  have at₄ (pc : Nat) := fetch_same (asks.steps n%"ToObject" (by decide)) pc
  have primitive {σ : M.Store} : EndsIn P H cx ag σ n%"ToPrimitive" [k.val, .enum n%"string"] fun v σ' => v = .normal k.val ∧ σ' = σ := by
    cases k <;> exact ⟨_, asks.steps n%"ToPrimitive" (by decide), rfl, rfl, .no (at₂ 0) (fun E _ => rfl) (.ret (at₂ 22) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩
  have key {σ : M.Store} : EndsIn P H cx ag σ n%"ToPropertyKey" [k.val] fun v σ' => v = .normal k.val ∧ σ' = σ := by
    refine ⟨_, asks.steps n%"ToPropertyKey" (by decide), by cases k <;> rfl, by cases k <;> rfl, .gives (at₁ 0) (fun E _ => by cases k <;> rfl) primitive fun v σ₁ ⟨e, s⟩ => ?_⟩
    subst e; subst s
    cases k with
    | sym r => exact .unwrap (at₁ 1) rfl (.yes (at₁ 2) (fun E _ => rfl) (.ret (at₁ 3) (fun E _ => rfl) ⟨rfl, rfl⟩))
    | str s =>
      have text {σ : M.Store} : EndsIn P H cx ag σ n%"ToString" [.str s] fun v σ' => v = .normal (.str s) ∧ σ' = σ :=
        ⟨_, asks.steps n%"ToString" (by decide), rfl, rfl, .yes (at₃ 0) (fun E _ => rfl) (.ret (at₃ 1) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩
      refine .unwrap (at₁ 1) rfl (.no (at₁ 2) (fun E _ => rfl) (.gives (at₁ 4) (fun E _ => rfl) text fun v σ₁ ⟨e, s⟩ => ?_))
      subst e; subst s
      exact .must (at₁ 5) rfl (.ret (at₁ 6) (fun E _ => rfl) ⟨rfl, rfl⟩)
  have object {σ : M.Store} : EndsIn P H cx ag σ n%"ToObject" [.obj o] fun v σ' => v = .normal (.obj o) ∧ σ' = σ :=
    ⟨_, asks.steps n%"ToObject" (by decide), rfl, rfl, .no (at₄ 0) (fun E _ => rfl) (.no (at₄ 2) (fun E _ => rfl) (.no (at₄ 4) (fun E _ => rfl) (.no (at₄ 6) (fun E _ => rfl)
      (.no (at₄ 9) (fun E _ => rfl) (.no (at₄ 11) (fun E _ => rfl) (.assert (at₄ 13) (fun E _ => rfl) (.ret (at₄ 14) (fun E _ => rfl) ⟨rfl, rfl⟩)))))))⟩
  refine ⟨_, asks.steps n%"%Object.prototype.hasOwnProperty%" (by decide), rfl, rfl, .gives (at₀ 0) (vs := [k.val]) (fun E _ => args_var rfl rfl) key fun v σ₁ ⟨e, s⟩ => ?_⟩
  subst e; subst s
  refine .unwrap (at₀ 1) rfl (.gives (at₀ 2) (fun E _ => rfl) object fun v σ₁ ⟨e, s⟩ => ?_)
  subst e; subst s
  refine .unwrap (at₀ 3) rfl (.gives (at₀ 4) (vs := [.obj o, k.val]) (fun E _ => ?_) (asks.asked cx ag) fun v σ₁ ⟨e, adds⟩ => ?_)
  · cases k <;> rfl
  subst e
  exact .unwrap (at₀ 5) rfl (.ret (at₀ 6) (fun E _ => rfl) ⟨rfl, adds⟩)

end Facts.Own
