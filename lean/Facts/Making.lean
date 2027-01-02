import Ecma.Lower.Literal
import EcmaEngine.ArgumentsCorrect
import Facts.Setting

/-!
# New Lists and new objects

What an algorithm makes for itself: a List (`Mine`) and an object (`Object`), each with all that it has. OrdinaryObjectCreate (§10.1.12) with any prototype and any more slots, CreateDataPropertyOrThrow (§7.3.7) for a
new object, and CreateIteratorResultObject (§7.4.14), the `{value, done}` that the `next` of an iterator returns. Everything that was there is as it was, and only new cells came (spec 025 FR5).
-/

namespace Facts.Making

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties EcmaEngine.ShortcutCorrect.Arguments Facts.Own Facts.Setting
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_var evalAll_two evalArgs_one)

/-- The algorithms that make an object. -/
def making : List AlgId := [n%"OrdinaryObjectCreate", n%"MakeBasicObject", n%"CreateDataPropertyOrThrow", n%"CreateIteratorResultObject"]

-- ES2026 with literal code for these.
literal_program Steps := lower Ecma.Gen.Es2026.program parser for making

theorem steps_same : Es2026 = Steps := Es2026.eq_lower.symm.trans Steps.eq_lower

/-- A program has them as ES2026 has them, and those that they call. -/
structure HasMaking (P : Machine.Program) : Prop where
  steps : ∀ a ∈ making, P.def? a = (Es2026.def? a).map Def.plain
  writing : HasWriting P

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ₂ σ' τ : M.Store} {K : List (Frame M.toSorts) → Prop}

theorem HasMaking.def? (has : HasMaking P) {a : AlgId} (ha : a ∈ making) : P.def? a = (Steps.def? a).map Def.plain := steps_same ▸ has.steps a ha

theorem HasMaking.fetch (has : HasMaking P) {a : AlgId} (ha : a ∈ making) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Steps a pc := fetch_same (has.def? ha) pc

/-- A List that was made since `σ`, with these elements now, and nothing else. -/
structure Mine (σ τ : M.Store) (r : Ref) (vs : List (Value M)) : Prop where
  new : M.contents σ r = .none M.toSorts
  has : M.contents τ r = ShortcutCorrect.listOf vs

theorem Mine.kind {r : Ref} {vs : List (Value M)} (h : Mine σ τ r vs) : M.kind τ r = some n%"List" := congrArg Contents.kind h.has

theorem Mine.elems {r : Ref} {vs : List (Value M)} (h : Mine σ τ r vs) : M.elems τ r = vs := congrArg Contents.elems h.has

theorem Mine.there {r : Ref} {vs : List (Value M)} (h : Mine σ τ r vs) : M.kind τ r ≠ none := by rw [h.kind]; exact nofun

/-- One more element. -/
theorem Mine.push {r : Ref} {vs : List (Value M)} (h : Mine σ τ r vs) (v : Value M) : Mine σ (M.push τ r v) r (vs ++ [v]) where
  new := h.new
  has := by
    refine (((Write.push r v).contents h.there r).trans (ite_eq_left rfl)).trans ?_
    rw [h.has]; rfl

/-- A change of something else leaves it alone. -/
theorem Mine.write {r : Ref} {vs : List (Value M)} (h : Mine σ τ r vs) (w : Write M) (there : M.kind τ w.at_ ≠ none) (ne : r ≠ w.at_) : Mine σ (w.to τ) r vs := ⟨h.new, ((w.contents there r).trans (ite_eq_right ne)).trans h.has⟩

/-- Another store that has all that was there leaves it alone. -/
theorem Mine.keeps {r : Ref} {vs : List (Value M)} (h : Mine σ τ r vs) (hk : Keeps τ σ') : Mine σ σ' r vs :=
  ⟨h.new, (hk r (there_of_kind h.there)).trans h.has⟩

theorem Mine.before {r : Ref} {vs : List (Value M)} (h : Mine σ₁ τ r vs) (adds : Adds σ σ₁) : Mine σ τ r vs := ⟨adds.empty h.new, h.has⟩

/-- A new List. -/
theorem newList_mine (σ : M.Store) (vs : List (Value M)) : ∃ r τ, Prim.newList vs σ = .ok (.list r) τ ∧ Adds σ τ ∧ Mine σ τ r vs := by
  obtain ⟨r, τ, h, makes⟩ := newList_makes σ vs
  exact ⟨r, τ, h, .one h, makes.1, (makes.2 r).trans (ite_eq_left rfl)⟩

/-- An object that was made since `σ`, with these slots and properties. -/
structure Object (σ τ : M.Store) (o : Ref) (fs : List (Name × Value M)) (ps : List (Key M.toSorts × Property M.toSorts)) : Prop where
  new : M.contents σ o = .none M.toSorts
  has : M.contents τ o = objectOf fs ps

theorem Object.kind {o : Ref} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : Object σ τ o fs ps) : M.kind τ o = some n%"Object" := congrArg Contents.kind h.has

theorem Object.there {o : Ref} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : Object σ τ o fs ps) : M.kind τ o ≠ none := by rw [h.kind]; exact nofun

theorem Object.keeps {o : Ref} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : Object σ τ o fs ps) (hk : Keeps τ σ') : Object σ σ' o fs ps :=
  ⟨h.new, (hk o (there_of_kind h.there)).trans h.has⟩

theorem Object.before {o : Ref} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : Object σ₁ τ o fs ps) (adds : Adds σ σ₁) : Object σ τ o fs ps := ⟨adds.empty h.new, h.has⟩

theorem Object.field {o : Ref} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : Object σ τ o fs ps) (f : Name) : M.field τ o f = (find? f fs).getD .absent := field_objectOf h.has f

/-- A slot with another value. -/
theorem Object.put {o : Ref} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : Object σ τ o fs ps) (f : Name) (v : Value M) : Object σ (M.setField τ o f v) o (setIn f v fs) ps where
  new := h.new
  has := (changed_slot h.has f v o).trans (ite_eq_left rfl)

/-- The slots of a new object before its prototype is set: those that are named, all undefined but [[PrivateElements]] and [[Extensible]]. -/
abbrev slotsOf (fs : List Name) (elements : Ref) : List (Name × Value M) := basicFields fs elements

/-- The list-concatenation of two Lists is a new one. -/
theorem concatenates (σ : M.Store) (r s : Ref) : ∃ t τ, (∀ E : Env M, Prim.listConcat E [.list r, .list s] σ = .ok (.list t) τ) ∧ Adds σ τ ∧ Mine σ τ t (M.elems σ r ++ M.elems σ s) := by
  have made := (M.laws.alloc_contents σ n%"List" [] (M.alloc σ n%"List" []).1).trans (ite_eq_left rfl)
  have kind : M.kind (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 = some n%"List" := congrArg Contents.kind made
  have there : M.kind (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 ≠ none := by rw [kind]; exact nofun
  have at_ := (M.laws.extend_eq (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 r (M.elems σ s) there (M.alloc σ n%"List" []).1).trans (ite_eq_left rfl)
  have before : M.elems (M.alloc σ n%"List" []).2 r = M.elems σ r := by
    by_cases e : M.contents σ r = .none M.toSorts
    · by_cases e' : r = (M.alloc σ n%"List" []).1
      · rw [e']; exact (congrArg Contents.elems made).trans (congrArg Contents.elems (e' ▸ e)).symm
      · exact congrArg Contents.elems ((M.laws.alloc_contents σ n%"List" [] r).trans (ite_eq_right e'))
    · exact congrArg Contents.elems (Keeps.alloc σ n%"List" [] r e)
  refine ⟨_, _, fun E => ?_, .change (.record .none _ _) (.extend (M.alloc σ n%"List" []).1 r (M.elems σ s)) (M.laws.alloc_new ..) there, M.laws.alloc_new .., at_.trans ?_⟩
  · show (match Prim.allElems σ [(.list s : Value M)] with | some vs => Prim.extended r vs σ | none => Prim.badArgs σ) = _
    have all : Prim.allElems σ [(.list s : Value M)] = some (M.elems σ s) := by
      show some (M.elems σ s ++ []) = _; rw [List.append_nil]
    rw [all]; rfl
  · rw [made, before]; rfl

section
variable (has : HasMaking P)
include has

/-- MakeBasicObject (§7.3.1), for slots that have [[Extensible]] among them. -/
theorem basic {r : Ref} {fs : List Name} (kind : M.kind σ r ≠ none) (hr : M.elems σ r = fs.map .enum) (he : isAmong (M := M) (.enum n%"Extensible") ((fs ++ [n%"PrivateElements"]).map .enum) = true)
    (hp : isThere ((find? n%"PrivateElements" ((fs ++ [n%"PrivateElements"]).map fun f => (f, (Val.undefined : Value M)))).getD .absent) = true)
    (hx : ∀ el, isThere ((find? n%"Extensible" (setIn n%"PrivateElements" (Val.list el : Value M) ((fs ++ [n%"PrivateElements"]).map fun f => (f, .undefined)))).getD .absent) = true) :
    EndsIn P H cx ag σ n%"MakeBasicObject" [.list r] fun v σ' => Adds σ σ' ∧ ∃ o el, v = .obj o ∧ Mine σ σ' el [] ∧ Object σ σ' o (slotsOf fs el) [] := by
  have at_ := has.fetch (a := n%"MakeBasicObject") (by decide)
  obtain ⟨r₁, σ₁, h₁, a₁, m₁⟩ := newList_mine σ [(.enum n%"PrivateElements" : Value M)]
  have hr₁ : M.elems σ₁ r = fs.map .enum := (congrArg Contents.elems (a₁.keeps r (there_of_kind kind))).trans hr
  obtain ⟨r₂, σ₂, h₂, a₂, m₂⟩ := concatenates σ₁ r r₁
  rw [hr₁, m₁.elems, show fs.map (Val.enum : Name → Value M) ++ [.enum n%"PrivateElements"] = (fs ++ [n%"PrivateElements"]).map .enum by rw [List.map_append]; rfl] at m₂
  -- the object
  let gs : List (Name × Value M) := (fs ++ [n%"PrivateElements"]).map fun f => (f, .undefined)
  let o := (M.alloc σ₂ n%"Object" gs).1
  let σ₃ := (M.alloc σ₂ n%"Object" gs).2
  have a₃ : Adds σ σ₃ := .record (a₁.trans a₂) _ _
  have o₃ : Object σ σ₃ o gs [] := ⟨(a₁.trans a₂).empty (M.laws.alloc_new ..), (M.laws.alloc_contents ..).trans ((ite_eq_left rfl).trans (by rw [show present gs = gs from present_undefined _]; rfl))⟩
  obtain ⟨el, σ₄, h₄, a₄, m₄⟩ := newList_mine σ₃ ([] : List (Value M))
  have o₄ := o₃.keeps a₄.keeps
  have ne : el ≠ o := fun e => o₃.there (congrArg Contents.kind (e ▸ m₄.new))
  have a₅ : Adds σ (M.setField σ₄ o n%"PrivateElements" (.list el)) := (a₃.trans a₄).field o₄.new o₄.there _ _
  have o₅ := o₄.put n%"PrivateElements" (.list el)
  have a₆ := a₅.field o₅.new o₅.there n%"Extensible" (.bool true)
  have o₆ := o₅.put n%"Extensible" (.bool true)
  have list {τ : M.Store} (m : Mine σ τ el []) (there : M.kind τ o ≠ none) (f : Name) (v : Value M) : Mine σ (M.setField τ o f v) el [] := by
    exact m.write (.field o f v) there ne
  have m₆ := list (list (m₄.before a₃) o₄.there n%"PrivateElements" (.list el)) o₅.there n%"Extensible" (.bool true)
  have named : M.elems (M.setField σ₄ o n%"PrivateElements" (.list el)) r₂ = (fs ++ [n%"PrivateElements"]).map .enum := by
    have t₂ : There σ₂ r₂ := there_of_kind m₂.there
    have ne₂ : r₂ ≠ o := fun e => t₂ (e ▸ M.laws.alloc_new ..)
    have k₂ : M.contents σ₄ r₂ = M.contents σ₂ r₂ := ((Keeps.alloc σ₂ n%"Object" gs).trans a₄.keeps) r₂ t₂
    exact (congrArg Contents.elems ((((Write.field o n%"PrivateElements" (.list el)).contents o₄.there r₂).trans (ite_eq_right ne₂)).trans k₂)).trans m₂.elems
  refine ⟨_, has.def? (a := n%"MakeBasicObject") (by decide), rfl, rfl, .eval (at_ 0) (v := .list r₂) (σ' := σ₂) (fun E _ => ?_) (.eval (at_ 1) (v := .obj o) (σ' := σ₃) (fun E _ => ?_)
    (.slot (at_ 2) (v := .list el) (σ' := σ₄) (fun E _ => ?_) (by rw [o₄.field]; exact hp) (.act (at_ 3) (vs := [.obj o]) (fun E _ => rfl) (fun E _ => rfl)
      (.yes (at_ 4) (fun E _ => ?_) (.slot (at_ 5) (v := .bool true) (fun E _ => rfl) (by rw [o₅.field]; exact hx el) (.ret (at_ 6) (fun E _ => rfl) ⟨a₆, o, el, rfl, m₆, o₆⟩))))))⟩
  · show runPrim .listConcat E (prependTo (.list r) (andThen (.ok []) (makeList (.ok [.enum n%"PrivateElements"] σ)))) = _
    rw [show makeList (.ok [(.enum n%"PrivateElements" : Value M)] σ) = .ok (.list r₁) σ₁ from h₁]
    exact h₂ E
  · show (match Prim.slots (M.elems σ₂ r₂) with | some fs => _ | none => _) = _
    rw [m₂.elems, slots_enum]
  · show andThen (evalAll E _ [.list []]) (.ok (.obj o) σ₃) = _
    show prependTo (.obj o) (andThen (.ok []) (makeList (.ok [] σ₃))) = _
    rw [show makeList (.ok ([] : List (Value M)) σ₃) = .ok (.list el) σ₄ from h₄]; rfl
  · show Res.ofExcept _ (Except.ok (isAmong _ (M.elems _ r₂))) = _
    rw [named, he]; rfl

/-- The slots of an object that OrdinaryObjectCreate makes. -/
def created (fs : List Name) (elements : Ref) (proto : Value M) : List (Name × Value M) := setIn n%"Prototype" proto (slotsOf ([n%"Prototype", n%"Extensible"] ++ fs) elements)

/-- spec 025 FR5 (§10.1.12): **OrdinaryObjectCreate makes an object with this prototype, these slots more, and no property.** -/
theorem create {proto : Value M} (hv : proto ≠ .absent) {more : Value M} {fs : List Name} (given : (more = .absent ∧ fs = []) ∨ ∃ r, more = .list r ∧ M.kind σ r ≠ none ∧ M.elems σ r = fs.map .enum)
    (he : isAmong (M := M) (.enum n%"Extensible") ((([n%"Prototype", n%"Extensible"] ++ fs) ++ [n%"PrivateElements"]).map .enum) = true)
    (hp : isThere ((find? n%"PrivateElements" ((([n%"Prototype", n%"Extensible"] ++ fs) ++ [n%"PrivateElements"]).map fun f => (f, (Val.undefined : Value M)))).getD .absent) = true)
    (hx : ∀ el, isThere ((find? n%"Extensible" (setIn n%"PrivateElements" (Val.list el : Value M) ((([n%"Prototype", n%"Extensible"] ++ fs) ++ [n%"PrivateElements"]).map fun f => (f, .undefined)))).getD .absent) = true)
    (ho : ∀ el, isThere ((find? n%"Prototype" (slotsOf (M := M) ([n%"Prototype", n%"Extensible"] ++ fs) el)).getD .absent) = true) :
    EndsIn P H cx ag σ n%"OrdinaryObjectCreate" [proto, more] fun v σ' => Adds σ σ' ∧ ∃ o el, v = .obj o ∧ Mine σ σ' el [] ∧ Object σ σ' o (created fs el proto) [] := by
  have at_ := has.fetch (a := n%"OrdinaryObjectCreate") (by decide)
  obtain ⟨r, σ₁, h₁, a₁, m₁⟩ := newList_mine σ [(.enum n%"Prototype" : Value M), .enum n%"Extensible"]
  -- the slots that are asked for are in a List
  have rest {τ : M.Store} {L : Locals M} {l : Ref} (adds : Adds σ τ) (kind : M.kind τ l ≠ none) (elems : M.elems τ l = ([n%"Prototype", n%"Extensible"] ++ fs).map .enum) (hs : L.size = 5) (h0 : local? L 0 = proto)
      (h2 : local? L 2 = .list l) : Ends P H cx ag anywhere τ n%"OrdinaryObjectCreate" 3 L fun v σ' => Adds σ σ' ∧ ∃ o el, v = .obj o ∧ Mine σ σ' el [] ∧ Object σ σ' o (created fs el proto) [] := by
    refine .gives (at_ 3) (vs := [.list l]) (fun E _ => args_var h2 rfl) (basic has kind elems he hp hx) fun v τ₁ ⟨adds₁, o, el, e, mine, is⟩ => ?_
    subst e
    have a3 : local? (setLocal L 3 (.obj o)) 3 = .obj o := local?_same _ (by rw [hs]; decide)
    have a0 : local? (setLocal L 3 (.obj o)) 0 = proto := (local?_apart _ (by decide)).trans h0
    have new := is.before adds
    have ne : el ≠ o := fun e => is.there (by rw [← e]; exact absurd (mine.kind.symm.trans ((congrArg (M.kind τ₁) e).trans is.kind)) (by decide))
    refine .slot (at_ 4) (o := o) (v := proto) (fun E _ => evalAll_two (eval_var a3 nofun) (eval_var a0 hv)) (by rw [is.field]; exact ho el) (.ret (at_ 5) (fun E _ => eval_var a3 nofun)
      ⟨(adds.trans adds₁).field new.new new.there _ _, o, el, rfl, ?_, new.put _ _⟩)
    exact (mine.before adds).write (.field o n%"Prototype" proto) is.there ne
  refine ⟨_, has.def? (a := n%"OrdinaryObjectCreate") (by decide), rfl, ?_, .eval (at_ 0) (v := .list r) (σ' := σ₁) (fun E _ => h₁) ?_⟩
  · rcases given with ⟨rfl, _⟩ | ⟨r, rfl, _⟩ <;> rfl
  rcases given with ⟨rfl, rfl⟩ | ⟨s, rfl, kind, elems⟩
  · exact .no (at_ 1) (fun E _ => rfl) (rest a₁ m₁.there m₁.elems rfl rfl rfl)
  · obtain ⟨t, σ₂, h₂, a₂, m₂⟩ := concatenates σ₁ r s
    rw [m₁.elems, show M.elems σ₁ s = M.elems σ s from congrArg Contents.elems (a₁.keeps s (there_of_kind kind)), elems] at m₂
    exact .yes (at_ 1) (fun E _ => rfl) (.eval (at_ 2) (v := .list t) (σ' := σ₂) (fun E _ => h₂ E) (rest (a₁.trans a₂) m₂.there m₂.elems rfl rfl rfl))

end

/-- What an intrinsic object is for the algorithm that runs: that of the realm of the running execution context. -/
def IsIntrinsic (σ : M.Store) (cx : List Ref) (name : Name) (v : Value M) : Prop :=
  ∃ c others realm is, cx = c :: others ∧ M.field σ c n%"Realm" = .record realm ∧ M.field σ realm n%"Intrinsics" = .record is ∧ M.field σ is name = v ∧ isThere v = true

theorem not_absent {v : Value M} (h : isThere v = true) : v ≠ .absent := by rintro rfl; cases h

theorem IsIntrinsic.keeps {name : Name} {v : Value M} (h : IsIntrinsic σ cx name v) (adds : Keeps σ τ) : IsIntrinsic τ cx name v := by
  obtain ⟨c, others, realm, is, e, h₁, h₂, h₃, ht⟩ := h
  exact ⟨c, others, realm, is, e, adds.field h₁ nofun, adds.field h₂ nofun, adds.field h₃ (not_absent ht), ht⟩

theorem IsIntrinsic.is_there {name : Name} {v : Value M} (h : IsIntrinsic σ cx name v) : isThere v = true := by
  obtain ⟨_, _, _, _, _, _, _, _, ht⟩ := h; exact ht

theorem IsIntrinsic.eval {name : Name} {v : Value M} (h : IsIntrinsic σ cx name v) {E : Env M} {L : Locals M} (hE : In P cx ag K E) : eval E L (.lit (.intrinsic name)) σ = .ok v σ := by
  obtain ⟨c, others, realm, is, e, h₁, h₂, h₃, ht⟩ := h
  exact eval_intrinsic (hE.context.trans e) h₁ h₂ h₃ (not_absent ht)

/-- A property that an algorithm gives to a new object. -/
def given (v : LanguageValue M.toSorts) : Property M.toSorts := .data v true true true

/-- The keys "value" and "done". -/
def valueKey : Key M.toSorts := .str (M.strLit u%"value")
def doneKey : Key M.toSorts := .str (M.strLit u%"done")

/-- They are two different keys in every model. -/
theorem keys_apart : M.keyIs (doneKey (M := M)) valueKey = false := by
  cases h : M.keyIs (doneKey (M := M)) valueKey with
  | false => rfl
  | true =>
    have e := congrArg (fun k : Key M.toSorts => match k with | .str s => M.strUnits s | .sym _ => []) ((keyIs_eq_iff _ _).1 h)
    have e : M.strUnits (M.strLit u%"done") = M.strUnits (M.strLit u%"value") := e
    rw [M.laws.strUnits_lit, M.laws.strUnits_lit] at e
    exact absurd e (by decide)

/-- The object `{value: v, done: d}`, made since `σ`: this is all that it has. -/
def IsResult (σ τ : M.Store) (o : Ref) (proto : Value M) (v d : LanguageValue M.toSorts) : Prop := ∃ el, Mine σ τ el [] ∧ Object σ τ o (created [] el proto) [(valueKey, given v), (doneKey, given d)]

theorem IsResult.before {o : Ref} {proto : Value M} {v d : LanguageValue M.toSorts} (h : IsResult σ₁ τ o proto v d) (hs : ∀ r, M.contents σ₁ r = .none M.toSorts → M.contents σ r = .none M.toSorts) : IsResult σ τ o proto v d :=
  let ⟨el, list, is⟩ := h
  ⟨el, ⟨hs _ list.new, list.has⟩, ⟨hs _ is.new, is.has⟩⟩

section
variable (has : HasMaking P)
include has

/-- CreateDataPropertyOrThrow (§7.3.7) for a new object, and a property that it doesn't have. -/
theorem property_made {o el : Ref} {proto : Value M} {ps : List (Key M.toSorts × Property M.toSorts)} {k : Key M.toSorts} {v : LanguageValue M.toSorts} (is : Object σ τ o (created [] el proto) ps) (list : Mine σ τ el []) (adds : Adds σ τ)
    (new : ∀ q ∈ ps, M.keyIs k q.1 = false) :
    EndsIn P H cx ag τ n%"CreateDataPropertyOrThrow" [.obj o, k.val, v.val] fun x τ' => x = .normal (.enum n%"unused") ∧ Adds σ τ' ∧ Mine σ τ' el [] ∧ Object σ τ' o (created [] el proto) (ps ++ [(k, given v)]) := by
  have at_ := has.fetch (a := n%"CreateDataPropertyOrThrow") (by decide)
  have field (f : Name) : M.field τ o f = (find? f (created [] el proto)).getD .absent := is.field f
  have slots : ∀ f ∈ [n%"GetOwnProperty", n%"DefineOwnProperty", n%"IsExtensible"], hasOrdinary τ o f = true := by
    intro f hf
    unfold hasOrdinary
    rw [field f]
    have : find? f (created [] el proto) = none := by
      rcases List.mem_cons.1 hf with rfl | hf
      · cases proto <;> rfl
      rcases List.mem_cons.1 hf with rfl | hf
      · cases proto <;> rfl
      · cases List.mem_singleton.1 hf; cases proto <;> rfl
    rw [this]; rfl
  have takes : Takes τ o true := ⟨⟨is.there, slots _ (.head _), slots _ (.tail _ (.tail _ (.head _))), by rw [field]; cases proto <;> rfl⟩, slots _ (.tail _ (.head _))⟩
  have none_ : M.prop τ o k = none := (prop_objectOf is.has k).trans (propertyIn_none new)
  refine ⟨_, has.def? (a := n%"CreateDataPropertyOrThrow") (by decide), rfl, by cases k <;> rfl, .gives (at_ 0) (vs := [.obj o, k.val, v.val]) (fun E _ => by cases k <;> rfl)
    (creates has.writing takes.toIsPlain (takes_defines has.writing takes) none_) fun x τ₁ ⟨e, wrote⟩ => ?_⟩
  subst e
  have made := changed_prop is.has new (given v)
  have keeps : Keeps (M.setProp τ o k (given v)) τ₁ := wrote.keeps (by intro w hw; cases List.mem_singleton.1 hw; exact is.there) (by intro w hw; cases List.mem_singleton.1 hw; rfl)
  have after : Object σ (M.setProp τ o k (given v)) o (created [] el proto) (ps ++ [(k, given v)]) := ⟨is.new, (made o).trans (ite_eq_left rfl)⟩
  have ne : el ≠ o := fun e => absurd (list.kind.symm.trans ((congrArg (M.kind τ) e).trans is.kind)) (by decide)
  have list' : Mine σ (M.setProp τ o k (given v)) el [] := list.write (.prop o k (given v)) is.there ne
  have adds' : Adds σ τ₁ := adds.wrote wrote (by intro w hw; cases List.mem_singleton.1 hw; exact is.new)
  exact .unwrap (at_ 1) rfl (.no (at_ 2) (fun E _ => rfl) (.ret (at_ 4) (fun E _ => rfl) ⟨rfl, adds', list'.keeps keeps, after.keeps keeps⟩))

/-- spec 025 FR5 (§7.4.14): **CreateIteratorResultObject makes an object with the properties "value" and "done", and nothing else.** -/
theorem result_made {v d : LanguageValue M.toSorts} {proto : Value M} (intrinsic : IsIntrinsic σ cx n%"Object.prototype" proto) :
    EndsIn P H cx ag σ n%"CreateIteratorResultObject" [v.val, d.val] fun x τ => Adds σ τ ∧ ∃ o, x = .obj o ∧ IsResult σ τ o proto v d := by
  have at_ := has.fetch (a := n%"CreateIteratorResultObject") (by decide)
  have bind : bindArgs (M := M) false [.required, .optional] [proto] σ = .ok [proto, .absent] σ := rfl
  refine ⟨_, has.def? (a := n%"CreateIteratorResultObject") (by decide), rfl, rfl, .makes (at_ 0) (σ₁ := σ) (vs := [proto]) (vs' := [proto, .absent]) (fun E hE => ?_) (fun q hq => ?_)
    (create (σ := σ) has (fs := []) (not_absent intrinsic.is_there) (.inl ⟨rfl, rfl⟩) rfl rfl (fun _ => rfl) fun _ => rfl) fun x σ₁ ⟨adds, o, el, e, list, is⟩ => ?_⟩
  · show evalArgs E _ [.lit (.intrinsic n%"Object.prototype")] σ = _
    exact evalArgs_one (intrinsic.eval hE) rfl
  · rw [has.def? (a := n%"OrdinaryObjectCreate") (by decide)] at hq; cases hq; exact bind
  subst e
  refine .gives (at_ 1) (vs := [.obj o, (valueKey (M := M)).val, v.val]) (fun E _ => rfl) (property_made has is list adds nofun) fun x σ₂ ⟨e, adds₂, list₂, is₂⟩ => ?_
  subst e
  refine .must (at_ 2) rfl (.gives (at_ 3) (vs := [.obj o, (doneKey (M := M)).val, d.val]) (fun E _ => rfl) (property_made has is₂ list₂ adds₂ fun q hq => by cases List.mem_singleton.1 hq; exact keys_apart)
    fun x σ₃ ⟨e, adds₃, list₃, is₃⟩ => ?_)
  subst e
  exact .must (at_ 4) rfl (.ret (at_ 5) (fun E _ => rfl) ⟨adds₃, o, rfl, el, list₃, is₃⟩)

end

end Facts.Making
