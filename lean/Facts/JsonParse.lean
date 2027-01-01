import Facts.JsonFill

/-!
# What `JSON.parse` gives for a text that nobody knows

`ParsesJson` says what ParseJSON (§25.5.2.1) does for every text: it returns a JSON value that is made of new objects, or it throws a new SyntaxError, and nothing that
was there changes. Which of the two, and which value, depends on the text alone. That isn't proved yet. So whoever needs it has it as a hypothesis, and has to say so.

`value_after` and `error_after`: where a run with unknowns calls ParseJSON with a text that it doesn't know, the store after the call is that of the run with unknowns
with more cells, those of a form that the value has, or those of the error. `Facts.Answers.At.parse` makes of it that the real run gets past the call (spec 027 FR5).
-/

namespace Facts.Json

open Ecma Ecma.Machine EcmaEngine Facts.Exact
open EcmaEngine.ShortcutCorrect (EndsIn)

/-! ## What ParseJSON does -/

/-- What a new error of the language has in its slots. -/
def errorFields (proto list : Ref) : List (Name × Val sorts) :=
  [(n%"Prototype", .obj proto), (n%"Extensible", .bool true), (n%"ErrorData", .undefined), (n%"PrivateElements", .list list)]

/-- What ParseJSON returns for a text that is this JSON value, or none, in the store `τ` that was `σ` before. -/
inductive Gives (σ τ : Store) (B : Base) (error : Ref) : Option Value → Val sorts → Prop where
  /-- the value, in a Record beside the Parse Node that it comes from -/
  | value {v : Value} {w : Lang} {rs : List Ref} {r : Ref} {node : Thing sorts} (is : IsAt τ B v w rs)
      (record : ∃ c, τ.cell? r = some c ∧ Only c n%"Record" [(n%"ParseNode", node.val), (n%"Value", w.val)] []) (apart : (r :: rs).Nodup) (new : ∀ x ∈ r :: rs, σ.size ≤ x ∧ x < τ.size) :
      Gives σ τ B error (some v) (.normal (.record r))
  | error {e l : Ref} (is : IsObject τ e l (errorFields error l) []) (ne : e ≠ l) (new : ∀ x ∈ [e, l], σ.size ≤ x ∧ x < τ.size) : Gives σ τ B error none (.throw (.obj e))

section
variable {p : Profile} {answers : Answers}

/-- Where an intrinsic object of the running realm is. -/
def protoIs (cx : List Ref) (σ : Store) (name : Name) (r : Ref) : Prop :=
  Prim.intrinsic (M := withAnswers p answers) ⟨{ parser := ⟨fun _ _ _ _ => .error .limit⟩ }, [], cx, 0⟩ name σ = some (.obj r)

/-- ParseJSON of any text that leaves room for three code units more returns the JSON value that `read` says, whose Strings are no longer than the text, or throws a
SyntaxError where it says none. All of it is new, and nothing that was there is changed. -/
def ParsesAs (read : Text → Option Value) (P : Machine.Program) (H : HostOps (withAnswers p answers)) : Prop :=
  ∀ (cx : List Ref) (ag : Ref) (σ : Store) (s : Text) (object array error : Ref), s.length + 3 ≤ (withAnswers p answers).limits.stringLength →
    protoIs (p := p) (answers := answers) cx σ n%"Object.prototype" object → protoIs (p := p) (answers := answers) cx σ n%"Array.prototype" array →
    protoIs (p := p) (answers := answers) cx σ n%"SyntaxError.prototype" error →
    EndsIn (M := withAnswers p answers) P H cx ag σ n%"ParseJSON" [.str s] fun w τ => Grows σ τ ∧ Gives σ τ { object, array, most := s.length } error (read s) w

/-- What a text is as JSON depends on the text alone, whenever and wherever it is read. This is taken for granted until it is proved. -/
def ParsesJson (P : Machine.Program) (H : HostOps (withAnswers p answers)) : Prop := ∃ read : Text → Option Value, ParsesAs (p := p) (answers := answers) read P H

theorem IsAt.more {τ : Store} {object array : Ref} {n m : Nat} (h : n ≤ m) {v : Value} {w : Lang} {rs : List Ref} (is : IsAt τ { object, array, most := n } v w rs) :
    IsAt τ { object, array, most := m } v w rs := by
  generalize hB : ({ object, array, most := n } : Base) = B at is
  induction is with
  | null => exact .null
  | bool b => exact .bool b
  | number x => exact .number x
  | string s hs => subst hB; exact .string s (Nat.le_trans hs h)
  | array is few size owned _ ih => subst hB; exact .array is few size owned fun i v w rs h₁ h₂ h₃ => ih i v w rs h₁ h₂ h₃
  | object is size owned _ ih => subst hB; exact .object is size owned fun i s v w rs h₁ h₂ h₃ => ih i s v w rs h₁ h₂ h₃

/-! ## The cells that stand for it -/

/-- The Record, when it is at `n`. What its Parse Node is stays open. -/
def recordCell (n : Nat) (v : Lang) : Cell := { kind := n%"Record", fields := [(n%"ParseNode", mark n), (n%"Value", v.val)] }

/-- The cells for a form, from `n` on. -/
def valueCells (B : Base) (n k : Nat) (f : Answer) : List Open := let s := small B (n + 1) k f; { cell := recordCell n s.val } :: s.cells

/-- The cells for the error. -/
def errorCells (error n : Nat) : List Open := [{ cell := objectCell (errorFields error (n + 1)) [] }, listCell]

variable {F : Filling sorts} {K : Knowledge sorts} {σ τ τ' : Store} {B : Base} {error k : Nat}

theorem places_tail {sym : Nat → Nat} {G : Filling sorts} {n : Nat} {c : Open} {cs : List Open} {r : Ref} {to : List Ref} {us : List Lang} (h : Places sym G n k (c :: cs) (r :: to) us) :
    Places sym G (n + 1) k cs to us where
  addr i x hx := by rw [Nat.add_assoc, Nat.add_comm 1]; exact h.addr (i + 1) x hx
  unknown := h.unknown
  unsaid i o ho := by rw [Nat.add_assoc, Nat.add_comm 1]; exact h.unsaid (i + 1) o ho
  secret i hi := by rw [Nat.add_assoc, Nat.add_comm 1]; exact h.secret (i + 1) (by simp only [List.length_cons]; omega)

/-- What is needed of the run with unknowns where it calls ParseJSON. -/
structure Ready (F : Filling sorts) (K : Knowledge sorts) (σ τ : Store) (B : Base) (error k : Nat) : Prop where
  knows : Filling.Knows (M := withAnswers p answers) F K
  closed : Knowledge.Closed (M := withAnswers p answers) K
  plain : Plain F σ.size
  filled : Filled F σ τ
  within : withinStore K σ.size σ = true
  below : ∀ r : Nat, (K.shape r).isSome = true ∨ r < σ.size → r < k
  marks : K.marks σ.size = .anything
  object : B.object < σ.size
  array : B.array < σ.size
  error : error < σ.size

/-- What holds of the filling afterwards, where the store has these cells more, and this many unknowns are new. -/
structure After (F G : Filling sorts) (K K' : Knowledge sorts) (σ τ' : Store) (cells : List Open) : Prop where
  knows : Filling.Knows (M := withAnswers p answers) G K'
  closed : Knowledge.Closed (M := withAnswers p answers) K'
  plain : Plain G (σ.size + cells.length)
  filled : Filled G (grown σ (cells.map (·.cell))) τ'
  agree : Agree K σ.size F G

theorem more_plain {n size size' : Nat} {to : List Ref} {us : List Lang} {cells : List Open} {m : Marked} (h : Fresh F n size size' to) (hp : Plain F n) :
    Plain (F.more h k us cells m) (n + cells.length) where
  both := rfl
  shared _ := rfl
  stays _ := rfl
  secret _ := rfl
  unsaid r hr s := by
    show (F.unsaid r s || match atFrom n cells r with | some o => o.isUnsaid s | none => false) = false
    rw [hp.unsaid r (by omega)]
    unfold atFrom
    rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega)]; rfl

theorem mark_val {G : Filling sorts} {n : Nat} {t : Thing sorts} (h : G.marks n = some t) : G.val (mark n) = t.val := G.val_mark h

/-- spec 027 FR5: after a value that has a form, the store with unknowns gets the cells for that form. Each unknown has a Symbol of its own, or one that stands for the
same value already, since the text was read before. -/
theorem value_after (h : Ready (p := p) (answers := answers) F K σ τ B error k) (hg : Grows τ τ') {v : Value} {w : Lang} {rs : List Ref} {r : Ref} {node : Thing sorts}
    (is : IsAt τ' { object := F.addr B.object, array := F.addr B.array, most := B.most } v w rs) (record : ∃ c, τ'.cell? r = some c ∧ Only c n%"Record" [(n%"ParseNode", node.val), (n%"Value", w.val)] [])
    (apart : (r :: rs).Nodup) (new : ∀ x ∈ r :: rs, τ.size ≤ x ∧ x < τ'.size) {f : Answer} (hp : f.isPlain = true) (hf : Has f v)
    (own : ∀ i : Nat, (unknownsOf f v)[i]? = some none → B.sym (k + i) = k + i)
    (old : ∀ (i : Nat) (u : Lang), (unknownsOf f v)[i]? = some (some u) → B.sym (k + i) = k + i ∨ ((K.shape (B.sym (k + i))).isSome = true ∧ F.val (.sym (B.sym (k + i))) = u.val)) :
    ∃ G, After (p := p) (answers := answers) F G K (K.more σ.size k (valueCells B σ.size k f) (small B (σ.size + 1) k f).shapes) σ τ' (valueCells B σ.size k f) ∧
      G.addr σ.size = r ∧ G.both = false ∧ ∀ (i : Nat) (u : Lang), (unknownsOf f v)[i]? = some (some u) →
        (((K.more σ.size k (valueCells B σ.size k f) (small B (σ.size + 1) k f).shapes).shape (B.sym (k + i))).isSome = true ∧ G.val (.sym (B.sym (k + i))) = u.val) := by
  obtain ⟨hr, nd⟩ := List.nodup_cons.1 apart
  obtain ⟨to, us, size, apart', inside, fit, has, stands⟩ :=
    small_stands (τ := τ') (B := B) (B' := { object := F.addr B.object, array := F.addr B.array, most := B.most }) f (n := σ.size + 1) (k := k) hp hf is nd rfl
  have fresh : Fresh F σ.size τ.size τ'.size (r :: to) := {
    grows := hg.size
    old := fun r hr => h.filled.addr_lt hr
    new := fun x hx => new x ((List.mem_cons.1 hx).elim (fun e => e ▸ List.mem_cons_self) fun hx => List.mem_cons_of_mem _ (inside x hx))
    apart := List.nodup_cons.2 ⟨fun hx => hr (inside r hx), apart'⟩
    alone := h.plain.shared }
  let cells := valueCells B σ.size k f
  obtain ⟨m, hm⟩ : ∃ m : Marked, m = some (σ.size, node) := ⟨_, rfl⟩
  have agree : Agree K σ.size F (F.more fresh k us cells m) := more_agree fresh h.plain h.below (fun i t e => by
    rw [hm] at e; cases e; rw [h.marks]; show Nat.blt σ.size σ.size = false; rw [Bool.eq_false_iff]; intro lt; exact Nat.lt_irrefl _ (Nat.blt_eq.mp lt)) h.knows.unknown_ne
  have places := more_places (sym := B.sym) (us := us) (cells := cells) (m := m) (k := k) fresh h.plain fun i u hu => by
    obtain ⟨d, hd⟩ : ∃ d, (unknownsOf f v)[i]? = some d := ⟨_, List.getElem?_eq_getElem (by rw [fit.said_size, ← fit.size]; exact (List.getElem?_eq_some_iff.1 hu).1)⟩
    cases d with
    | none => exact .inl (own i hd)
    | some u' =>
      obtain rfl : u' = u := Option.some.inj ((fit.at i u' hd).symm.trans hu)
      exact (old i u' hd).imp_right fun ⟨hk, hv⟩ => (agree.sym _ (.inl hk)).symm.trans hv
  have on : B.On { object := F.addr B.object, array := F.addr B.array, most := B.most } (F.more fresh k us cells m) := ⟨more_old fresh h.object, more_old fresh h.array⟩
  obtain ⟨val, all⟩ := stands _ on (places_tail places)
  have knows := more_knows (m := m) (cells := cells) fresh h.plain h.knows h.closed (fun r hr => h.below r (.inl hr)) (fun i t e => by rw [hm] at e; cases e; exact h.marks) fit.size has
  refine ⟨F.more fresh k us cells m, ⟨knows.1, knows.2, more_plain fresh h.plain, ?_, agree⟩, places.addr 0 r rfl, rfl, fun i u hd => ⟨?_, places.unknown i u (fit.at i u hd)⟩⟩
  rotate_left
  · show ((atFrom k _ (B.sym (k + i))).or (K.shape (B.sym (k + i)))).isSome = true
    rcases old i u hd with e | ⟨hk, _⟩
    · rw [e, atFrom_add, List.getElem?_eq_getElem (by rw [← fit.said_size]; exact (List.getElem?_eq_some_iff.1 hd).1)]; rfl
    · cases atFrom k (small B (σ.size + 1) k f).shapes (B.sym (k + i)) with
      | none => exact hk
      | some => rfl
  refine more_filled h.filled hg h.within fresh agree (by show to.length + 1 = (small B (σ.size + 1) k f).cells.length + 1; rw [size]) fun i o ho => ?_
  cases i with
  | zero =>
    cases ho
    obtain ⟨c, hc, only⟩ := record
    have at_ : (F.more fresh k us cells m).addr σ.size = r := places.addr 0 r rfl
    rw [Nat.add_zero, at_, hc]
    refine .some { kind := only.kind, fields := ?_, elems := only.elems, props := by rw [only.props]; exact .none, bindings := by rw [only.bindings]; rfl, suspended := only.suspended, keys := fun _ hp => by cases hp }
    rw [others_none (Filling.hidden_none (F := F.more fresh k us cells m) rfl), others_none (Filling.hidden_none (F := F.more fresh k us cells m) rfl), only.fields]
    have hm : (F.more fresh k us cells m).marks σ.size = some node := by
      show (match m with | some (i, t) => if σ.size = i then some t else F.marks σ.size | none => F.marks σ.size) = _
      rw [hm]; exact ite_eq_left rfl
    simp only [recordCell, Filling.fields, List.map_cons, List.map_nil, mark_val hm]
    exact congrArg (fun x => [(n%"ParseNode", node.val), (n%"Value", x)]) (congrArg LanguageValue.val val).symm
  | succ i => rw [Nat.add_comm i, ← Nat.add_assoc]; exact all i o ho

/-- The same after an error. -/
theorem error_after (h : Ready (p := p) (answers := answers) F K σ τ B error k) (hg : Grows τ τ') {e l : Ref} (is : IsObject τ' e l (errorFields (F.addr error) l) []) (ne : e ≠ l)
    (new : ∀ x ∈ [e, l], τ.size ≤ x ∧ x < τ'.size) :
    ∃ G, After (p := p) (answers := answers) F G K (K.more σ.size k (errorCells error σ.size) []) σ τ' (errorCells error σ.size) ∧ G.addr σ.size = e ∧ G.both = false := by
  have fresh : Fresh F σ.size τ.size τ'.size [e, l] := {
    grows := hg.size
    old := fun r hr => h.filled.addr_lt hr
    new := new
    apart := List.nodup_cons.2 ⟨fun h => ne (List.mem_singleton.1 h), List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩⟩
    alone := h.plain.shared }
  let cells := errorCells error σ.size
  have agree : Agree K σ.size F (F.more fresh k [] cells none) := more_agree fresh h.plain h.below (fun _ _ e => by cases e) h.knows.unknown_ne
  have places := more_places (sym := id) (us := []) (cells := cells) (m := none) (k := k) fresh h.plain fun _ _ h => by cases h
  have knows := more_knows (m := none) (shapes := []) (us := []) (cells := cells) fresh h.plain h.knows h.closed (fun r hr => h.below r (.inl hr)) (fun _ _ e => by cases e) rfl (fun _ _ _ h => by cases h)
  have a₀ : (F.more fresh k [] cells none).addr σ.size = e := places.addr 0 e rfl
  have a₁ : (F.more fresh k [] cells none).addr (σ.size + 1) = l := places.addr 1 l rfl
  refine ⟨F.more fresh k [] cells none, ⟨knows.1, knows.2, more_plain fresh h.plain, ?_, agree⟩, a₀, rfl⟩
  refine more_filled h.filled hg h.within fresh agree rfl fun i o ho => ?_
  obtain ⟨⟨c, hc, is₁⟩, ⟨d, hd, is₂⟩⟩ := is
  match i, ho with
  | 0, ho =>
    cases ho
    rw [Nat.add_zero, a₀, hc]
    refine .some (object_filled is₁ rfl ?_ .none fun _ h => absurd h List.not_mem_nil)
    simp only [errorFields, Filling.fields, List.map_cons, List.map_nil, Filling.val, a₁]
    rw [show (F.more fresh k [] cells none).addr error = F.addr error from more_old fresh h.error]
  | 1, ho => cases ho; rw [a₁, hd]; exact .some (list_filled is₂)
  | _ + 2, ho => cases ho

end

end Facts.Json
