import EcmaEngine.VariableCorrect
import Facts.Looking

/-!
# A property by a Reference Record

`o[k]` in an expression becomes a Reference Record with the base `o` and the name `k`, and GetValue (§6.2.5.5) or PutValue (§6.2.5.6) does the rest. Here they are for an object with the ordinary internal methods
and any properties, and for every String or Symbol `k`, also one that nobody knows (spec 025 FR5).

Pages change both algorithms: before a ReferenceError they ask whether the name may be that of an element. `o[k]` never comes there. So `Moved` asks that an algorithm begins as in ES2026, and goes on as there from
another line on.
-/

namespace Facts.Referring

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties Facts.Own Facts.Setting Facts.Looking
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field evalAll_two eval_var test_is test_not test_and evalArgs_one)

/-- The algorithms that tell what a Reference Record is about. -/
def referring : List AlgId := [n%"IsUnresolvableReference", n%"IsPropertyReference", n%"IsPrivateReference", n%"GetThisValue", n%"IsSuperReference", n%"ToObject"]

/-- An algorithm has the first lines that it has in ES2026, and its line `n` and those after it are the line `m` there and those after that. What is between them comes after a branch to `n`, when the local `x` is
not *true*. -/
structure Moved (P : Machine.Program) (a : AlgId) (x m n : Nat) : Prop where
  proc : ∃ q q', P.def? a = some (.proc q) ∧ Es2026.def? a = some (.proc q') ∧ q.shortcut = none ∧ q.id = a ∧ q.size = q'.size ∧ q.params = q'.params
  first : ∀ pc, pc < 3 → fetch P a pc = fetch Es2026 a pc
  branch : ∃ p skip, fetch P a 3 = some ⟨p, .branch (.is (.var x) (.lit (.bool true))) skip⟩ ∧ 3 + 1 + skip = n
  rest : ∀ pc, fetch P a (n + pc) = fetch Es2026 a (m + pc)

/-- The lines of an algorithm, and how it takes its arguments. -/
def linesOf (P : Machine.Program) (a : AlgId) : Option (AlgId × Nat × List Notation.ParamMode × List Line) := match P.def? a with
  | some (.proc q) => some (q.id, q.size, q.params, q.code.toList)
  | _ => none

/-- What `Moved` asks for, as something that the kernel can compute: the algorithm without its first three lines and the branch, and the line `n` and those after it. -/
def movedOf (P : Machine.Program) (a : AlgId) (n : Nat) : Option (AlgId × Nat × List Notation.ParamMode × List Line × Option Instr × List Line) := match linesOf P a with
  | some (id, size, params, is) => some (id, size, params, is.take 3, (is[3]?).map (·.instr), is.drop n)
  | none => none

theorem fetch_lines {P : Machine.Program} {a id : AlgId} {size : Nat} {params : List Notation.ParamMode} {is : List Line} (h : linesOf P a = some (id, size, params, is)) (pc : Nat) : fetch P.plain a pc = is[pc]? := by
  unfold linesOf at h
  unfold fetch
  rw [def?_plain]
  cases hd : P.def? a with
  | none => rw [hd] at h; cases h
  | some d => rw [hd] at h; cases d with
    | host => cases h
    | proc q =>
      cases h
      show item? q.code pc = _
      rw [item?_eq]
      show q.code[pc]? = _
      rw [Array.getElem?_toList]

theorem moved_of {P : Machine.Program} {a : AlgId} {x m n skip : Nat} {size : Nat} {params : List Notation.ParamMode} {is js : List Line} (h : movedOf P a n = some (a, size, params, is, some (.branch (.is (.var x) (.lit (.bool true))) skip), js))
    (h' : (movedOf Es2026 a m).map (fun p => (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2)) = some (size, params, is, js)) (hn : 3 + 1 + skip = n) : Moved P.plain a x m n := by
  unfold movedOf at h h'
  cases hl : linesOf P a with
  | none => rw [hl] at h; cases h
  | some r =>
  cases hl' : linesOf Es2026 a with
  | none => rw [hl'] at h'; cases h'
  | some r' =>
  obtain ⟨id, size₁, params₁, ls⟩ := r
  obtain ⟨id', size₂, params₂, ls'⟩ := r'
  rw [hl] at h; rw [hl'] at h'
  simp only [Option.some.injEq, Prod.mk.injEq, Option.map_some] at h h'
  obtain ⟨hid, rfl, rfl, rfl, hb, rfl⟩ := h
  obtain ⟨rfl, rfl, first, rest⟩ := h'
  have at_ (pc : Nat) := fetch_lines hl pc
  have at' (pc : Nat) : fetch Es2026 a pc = ls'[pc]? := by
    rw [← fetch_lines hl' pc]; exact (fetch_same (def?_plain Es2026 a) pc).symm
  refine ⟨?_, fun pc hpc => ?_, ?_, fun pc => ?_⟩
  · unfold linesOf at hl hl'
    cases hd : P.def? a with
    | none => rw [hd] at hl; cases hl
    | some d => rw [hd] at hl; cases d with
      | host => cases hl
      | proc q =>
        cases hd' : Es2026.def? a with
        | none => rw [hd'] at hl'; cases hl'
        | some d => rw [hd'] at hl'; cases d with
          | host => cases hl'
          | proc q' =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hl hl'
            obtain ⟨e₁, e₂, e₃, _⟩ := hl
            obtain ⟨_, e₂', e₃', _⟩ := hl'
            exact ⟨{ q with shortcut := none }, q', by rw [def?_plain, hd]; rfl, rfl, rfl, e₁.trans hid, e₂.trans e₂'.symm, e₃.trans e₃'.symm⟩
  · rw [at_, at', ← List.getElem?_take_of_lt hpc, ← first, List.getElem?_take_of_lt hpc]
  · cases hb' : ls[3]? with
    | none => rw [hb'] at hb; cases hb
    | some l =>
      rw [hb'] at hb
      obtain ⟨p, i⟩ := l
      cases hb
      exact ⟨p, skip, by rw [at_, hb'], hn⟩
  · rw [at_, at', ← List.getElem?_drop, ← List.getElem?_drop, rest]

/-- A program reads and writes a property by a Reference Record as ES2026 does, but for what it does before a ReferenceError. -/
structure HasReferring (P : Machine.Program) : Prop where
  looking : HasLooking P
  steps : ∀ a ∈ referring, P.def? a = (Es2026.def? a).map Def.plain
  get : ∃ n, Moved P n%"GetValue" 3 5 n
  put : ∃ n, Moved P n%"PutValue" 6 10 n

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ σ₂ σ' : M.Store}

theorem HasReferring.fetch (has : HasReferring P) {a : AlgId} (ha : a ∈ referring) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

/-- The Reference Record of `o[k]`. -/
structure Refers (σ : M.Store) (ref o : Ref) (k : Key M.toSorts) : Prop where
  kind : M.kind σ ref = some n%"Reference Record"
  base : M.field σ ref n%"Base" = .obj o
  this : M.field σ ref n%"ThisValue" = .enum n%"empty"
  name : M.field σ ref n%"ReferencedName" = k.val

section
variable (has : HasReferring P)
include has

/-- §6.2.5.1 to §6.2.5.4 and §7.1.18, of such a reference -/
theorem resolvable {ref o : Ref} (hb : M.field σ ref n%"Base" = .obj o) : EndsIn P H cx ag σ n%"IsUnresolvableReference" [.record ref] fun v σ' => v = .bool false ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsUnresolvableReference") (by decide)
  exact ⟨_, has.steps n%"IsUnresolvableReference" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_is (v := .obj o) (w := .enum n%"unresolvable") (eval_field rfl hb nofun) rfl)
    (.ret (at_ 2) (fun _ _ => rfl) ⟨rfl, rfl⟩)⟩

theorem is_property {ref o : Ref} (hb : M.field σ ref n%"Base" = .obj o) : EndsIn P H cx ag σ n%"IsPropertyReference" [.record ref] fun v σ' => v = .bool true ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsPropertyReference") (by decide)
  exact ⟨_, has.steps n%"IsPropertyReference" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_is (v := .obj o) (w := .enum n%"unresolvable") (eval_field rfl hb nofun) rfl)
    (.no (at_ 2) (fun E _ => test_isA (eval_field rfl hb nofun) rfl) (.ret (at_ 4) (fun _ _ => rfl) ⟨rfl, rfl⟩))⟩

theorem is_not_private {ref : Ref} {k : Key M.toSorts} (hn : M.field σ ref n%"ReferencedName" = k.val) : EndsIn P H cx ag σ n%"IsPrivateReference" [.record ref] fun v σ' => v = .bool false ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsPrivateReference") (by decide)
  exact ⟨_, has.steps n%"IsPrivateReference" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_isA (eval_field rfl hn (key_there k)) (by cases k <;> rfl)) (.ret (at_ 2) (fun _ _ => rfl) ⟨rfl, rfl⟩)⟩

theorem to_object {o : Ref} : EndsIn P H cx ag σ n%"ToObject" [.obj o] fun v σ' => v = .normal (.obj o) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"ToObject") (by decide)
  exact ⟨_, has.steps n%"ToObject" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => rfl) (.no (at_ 2) (fun E _ => rfl) (.no (at_ 4) (fun E _ => rfl) (.no (at_ 6) (fun E _ => rfl)
    (.no (at_ 9) (fun E _ => rfl) (.no (at_ 11) (fun E _ => rfl) (.assert (at_ 13) (fun E _ => rfl) (.ret (at_ 14) (fun E _ => rfl) ⟨rfl, rfl⟩)))))))⟩

theorem this_value {ref o : Ref} (hb : M.field σ ref n%"Base" = .obj o) (ht : M.field σ ref n%"ThisValue" = .enum n%"empty") :
    EndsIn P H cx ag σ n%"GetThisValue" [.record ref] fun v σ' => v = .obj o ∧ σ' = σ := by
  have at₁ := has.fetch (a := n%"GetThisValue") (by decide)
  have at₂ := has.fetch (a := n%"IsSuperReference") (by decide)
  refine ⟨_, has.steps n%"GetThisValue" (by decide), rfl, rfl, .gives (at₁ 0) (fun E _ => rfl) (is_property has hb) fun v σ₁ ⟨e, k'⟩ => ?_⟩
  subst e; subst k'
  refine .assert (at₁ 1) (fun E _ => rfl) (.gives (at₁ 2) (vs := [.record ref]) (Q₁ := fun v σ' => v = .bool false ∧ σ' = σ₁) (fun E _ => rfl)
    ⟨_, has.steps n%"IsSuperReference" (by decide), rfl, rfl, .yes (at₂ 0) (fun E _ => test_is (v := .enum n%"empty") (w := .enum n%"empty") (eval_field rfl ht nofun) rfl)
      (.ret (at₂ 1) (fun _ _ => rfl) ⟨rfl, rfl⟩)⟩ fun v σ₂ ⟨e, k'⟩ => ?_)
  subst e; subst k'
  exact .no (at₁ 3) (fun E _ => rfl) (.ret (at₁ 5) (fun E _ => eval_field rfl hb nofun) ⟨rfl, rfl⟩)

/-- spec 025 FR5 (§6.2.5.5): **`o[k]` is the value that `found` says**: that of the object's own property, or of the nearest one above it, or *undefined*, for every String and Symbol `k`, whatever properties the
objects have. Only new Records are left behind. -/
theorem get_value {ref o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {fuel : Nat} (refers : Refers σ ref o k) (h : found σ k fuel (.obj o) = some v) :
    EndsIn P H cx ag σ n%"GetValue" [.record ref] fun x σ' => x = .normal v.val ∧ Adds σ σ' := by
  obtain ⟨n, moved⟩ := has.get
  obtain ⟨q, q', hq, hq', plain, id, size, params⟩ := moved.proc
  obtain ⟨p, skip, branch, to⟩ := moved.branch
  have at₀ (pc : Nat) (h : pc < 3) := moved.first pc h
  have at_ := moved.rest
  cases hq'
  have method : hasOrdinary σ o n%"Get" = true := by
    cases fuel with
    | zero => cases h
    | succ n =>
      unfold found at h
      split at h
      · next hm => rw [Bool.and_eq_true] at hm; exact hm.1
      · cases h
  refine ⟨q, hq, plain, by rw [params]; rfl, ?_⟩
  rw [id, size]
  refine .no (at₀ 0 (by decide)) (fun E _ => test_not (b := true) (Variables.test_record rfl (Variables.isReference refers.kind))) (.gives (at₀ 2 (by decide)) (fun _ _ => rfl) (resolvable has refers.base) fun x σ₁ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  refine .no branch (fun E _ => rfl) ?_
  rw [to]
  refine .gives (pc := n + 0) (at_ 0) (fun _ _ => rfl) (is_property has refers.base) fun x σ₁ ⟨e, s⟩ => ?_
  subst e; replace s := s.symm; subst s
  refine .yes (at_ 1) (fun E _ => rfl) (.gives (at_ 2) (vs := [.obj o]) (fun E _ => evalArgs_one (eval_field rfl refers.base nofun) rfl) (to_object has) fun x σ₁ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  refine .unwrap (at_ 3) rfl (.gives (at_ 4) (vs := [.record ref]) (fun E _ => rfl) (is_not_private has refers.name) fun x σ₁ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  refine .no (at_ 5) (fun E _ => rfl) (.no (at_ 9) (fun E _ => test_not (b := true) (test_isA (eval_field rfl refers.name (key_there k)) (by cases k <;> rfl)))
    (.eval (at_ 13) (v := k.val) (fun E _ => eval_field rfl refers.name (key_there k)) (.gives (at_ 14) (vs := [.record ref]) (fun E _ => rfl) (this_value has refers.base refers.this) fun x σ₁ ⟨e, s⟩ => ?_)))
  subst e; replace s := s.symm; subst s
  refine .internal (at_ 15) (vs := [k.val, .obj o]) (fun E _ => args_var rfl (args_var rfl (args_var rfl rfl))) rfl (ordinary_is has.looking.writing.objects method rfl) (gets has.looking fuel o h) fun x σ₂ ⟨e, adds⟩ => ?_
  subst e
  exact .unwrap (at_ 16) rfl (.ret (at_ 17) (fun E _ => Entries.completion_value v (eval_var rfl (value_there v))) ⟨rfl, adds⟩)

/-- spec 025 FR5 (§6.2.5.6): **`o[k] = v` makes the changes that the [[DefineOwnProperty]] of `o` makes for one property, and everything else is as it was**, for every String and Symbol `k` and every value `v`,
whatever properties the objects have. `p` is the property that `o` has then: the one that was there with this value, or a new one. Nothing above `o` may keep it from being written (`isFreeAbove`). -/
theorem put_value_of {ref o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {p : Property M.toSorts} {b : Bool} {ws : List (Write M)} {fuel : Nat} (refers : Refers σ ref o k) (plain_ : IsPlain σ o b)
    (defining : Defines P H σ o k b p ws) (h : Sets σ o k v b p) (free : isFreeAbove σ k fuel (.obj o) = true) :
    EndsIn P H cx ag σ n%"PutValue" [.record ref, v.val] fun x σ' => x = .normal (.enum n%"unused") ∧ Wrote ws σ σ' := by
  obtain ⟨n, moved⟩ := has.put
  obtain ⟨q, q', hq, hq', plain, id, size, params⟩ := moved.proc
  obtain ⟨p', skip, branch, to⟩ := moved.branch
  have at₀ (pc : Nat) (h : pc < 3) := moved.first pc h
  have at_ := moved.rest
  cases hq'
  have method : hasOrdinary σ o n%"Set" = true := by
    cases fuel with
    | zero => cases free
    | succ n =>
      unfold isFreeAbove at free
      split at free
      · next hm => rw [Bool.and_eq_true] at hm; exact hm.1
      · cases free
  refine ⟨q, hq, plain, by rw [params]; rfl, ?_⟩
  rw [id, size]
  refine .no (at₀ 0 (by decide)) (fun E _ => test_not (b := true) (Variables.test_record rfl (Variables.isReference refers.kind))) (.gives (at₀ 2 (by decide)) (fun _ _ => rfl) (resolvable has refers.base) fun x σ₁ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  refine .no branch (fun E _ => rfl) ?_
  rw [to]
  refine .gives (pc := n + 0) (at_ 0) (fun _ _ => rfl) (is_property has refers.base) fun x σ₁ ⟨e, s⟩ => ?_
  subst e; replace s := s.symm; subst s
  refine .yes (at_ 1) (fun E _ => rfl) (.gives (at_ 2) (vs := [.obj o]) (fun E _ => evalArgs_one (eval_field rfl refers.base nofun) rfl) (to_object has) fun x σ₁ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  refine .unwrap (at_ 3) rfl (.gives (at_ 4) (vs := [.record ref]) (fun E _ => rfl) (is_not_private has refers.name) fun x σ₁ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  refine .no (at_ 5) (fun E _ => rfl) (.no (at_ 9) (fun E _ => test_not (b := true) (test_isA (eval_field rfl refers.name (key_there k)) (by cases k <;> rfl)))
    (.eval (at_ 13) (v := k.val) (fun E _ => eval_field rfl refers.name (key_there k)) (.gives (at_ 14) (vs := [.record ref]) (fun E _ => rfl) (this_value has refers.base refers.this) fun x σ₁ ⟨e, s⟩ => ?_)))
  subst e; replace s := s.symm; subst s
  refine .internal (at_ 15) (vs := [k.val, v.val, .obj o]) (fun E _ => args_var rfl (args_var rfl (args_var rfl (args_var rfl rfl)))) rfl (ordinary_is has.looking.writing.objects method rfl)
    (sets has.looking.writing fuel o plain_ defining h free) fun x σ₂ ⟨e, wrote⟩ => ?_
  subst e
  exact .unwrap (at_ 16) rfl (.no (at_ 17) (fun E _ => test_and (b := false) (b' := false) rfl nofun fun _ => rfl) (.ret (at_ 19) (fun E _ => rfl) ⟨rfl, wrote⟩))

/-- spec 025 FR5: **for an ordinary object `o[k] = v` writes that one property, and everything else is as it was.** -/
theorem put_value {ref o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {p : Property M.toSorts} {b : Bool} {fuel : Nat} (refers : Refers σ ref o k) (takes : Takes σ o b) (h : Sets σ o k v b p)
    (free : isFreeAbove σ k fuel (.obj o) = true) : EndsIn P H cx ag σ n%"PutValue" [.record ref, v.val] fun x σ' => x = .normal (.enum n%"unused") ∧ Wrote [.prop o k p] σ σ' :=
  put_value_of has refers takes.toIsPlain (takes_defines has.looking.writing takes) h free

end

end Facts.Referring
