import Facts.ArrayCells
import Facts.Pushing

/-!
# `push` on an Array that is given by its cell

What `Facts.Pushing` says in any model is said here of the exact store: after `xs.push(…)` the cell of the Array has the elements `ws ++ vs`, every other cell that was there is as it was, and new
ones are behind them (spec 031 FR10).
-/

namespace Facts.Elements

open Ecma Ecma.Machine EcmaEngine EcmaEngine.Pairs EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties Facts.Exact Facts.Json Facts.Setting Facts.Looking

variable {p : Profile} {answers : Answers}

/-- The model of an engine. -/
local notation "Js" => withAnswers p answers

/-! ## The cell after that -/

theorem write_new {k : Key sorts} {a : Property sorts} : ∀ {ps : Props}, lookup Hashed.same k ps = none → write Hashed.same k a ps = ps ++ [(k, a)]
  | [], _ => rfl
  | (k', b) :: ps, h => by
    unfold lookup at h
    unfold write
    split at h
    · cases h
    · next hs => exact congrArg _ (write_new h)

theorem indexed_append (v : Lang) : ∀ (ws : List Lang) (i : Nat), indexed i (ws ++ [v]) = indexed i ws ++ [(.str (Json.indexText (i + ws.length)), plain v)]
  | [], i => rfl
  | w :: ws, i => by
    show (_ :: indexed (i + 1) (ws ++ [v])) = _ :: (indexed (i + 1) ws ++ _)
    rw [indexed_append v ws (i + 1), List.length_cons, show i + 1 + ws.length = i + (ws.length + 1) by omega]

/-- The properties after one more element: it comes last, and the length is at its place. -/
theorem elements_push {ws : List Lang} (v : Lang) (less : ws.length < mostLength) :
    write Hashed.same (.str lengthText) (lengthOf (ws.length + 1)) (write Hashed.same (Key.str (Json.indexText ws.length)) (plain v) (elements ws)) = elements (ws ++ [v]) := by
  have index := index_of_name (p := .v8) (answers := fun _ _ _ => none) less
  have ne := index_ne index
  have new : lookup Hashed.same (Key.str (Json.indexText ws.length)) (elements ws) = none := by
    rw [lookup_elements ne, lookup_indexed index ws 0 (by omega) (Nat.zero_le _), Nat.sub_zero, List.getElem?_eq_none (Nat.le_refl _)]; rfl
  rw [write_new new]
  unfold elements
  rw [List.cons_append]
  unfold write
  rw [show Hashed.same (Key.str lengthText : Key sorts) (.str lengthText) = true from (Hashed.same_iff _ _).2 rfl]
  simp only
  rw [indexed_append v ws 0, Nat.zero_add, List.length_append]; rfl

/-- The length once more, as it is. -/
theorem elements_length (ws : List Lang) : write Hashed.same (.str lengthText) (lengthOf ws.length) (elements ws) = elements ws := by
  unfold elements write
  rw [show Hashed.same (Key.str lengthText : Key sorts) (.str lengthText) = true from (Hashed.same_iff _ _).2 rfl]

section
variable {σ τ : (withAnswers p answers).Store} {o proto : Ref} {ws : List Lang}

/-- The store `τ` is `σ` with other elements in the Array at `o`, and more cells behind. -/
structure Fills (σ : Store) (o proto : Ref) (ws : List Lang) (τ : Store) : Prop where
  size : σ.size ≤ τ.size
  here : IsArrayAt τ o proto ws
  /-- The Array's other cell, the List of its private elements, is the same one. -/
  slots : ∀ c, σ.cell? o = some c → ∃ c', τ.cell? o = some c' ∧ c'.fields = c.fields
  others : ∀ r : Nat, r < σ.size → r ≠ o → τ.cell? r = σ.cell? r

theorem Fills.trans {υ : Store} {vs : List Lang} (h : Fills σ o proto ws τ) (h' : Fills τ o proto vs υ) : Fills σ o proto vs υ where
  size := Nat.le_trans h.size h'.size
  here := h'.here
  slots c hc := by
    obtain ⟨c₁, hc₁, e₁⟩ := h.slots c hc
    obtain ⟨c₂, hc₂, e₂⟩ := h'.slots c₁ hc₁
    exact ⟨c₂, hc₂, e₂.trans e₁⟩
  others r hr ne := (h'.others r (Nat.lt_of_lt_of_le hr h.size) ne).trans (h.others r hr ne)

/-- One more property in the cell. -/
theorem put_cell {σ : Store} {c : Cell} (hc : σ.cell? o = some c) (k : Key sorts) (a : Property sorts) : (σ.setProp o k a).cell? o = some { c with props := c.props.set k a } := by
  unfold Store.setProp
  rw [Store.cell?_change, ite_eq_left rfl, hc]; rfl

theorem put_other {σ : Store} (k : Key sorts) (a : Property sorts) {r : Ref} (ne : r ≠ o) : (σ.setProp o k a).cell? r = σ.cell? r := by
  unfold Store.setProp
  rw [Store.cell?_change, ite_eq_right ne]

/-- The length that an algorithm writes is the one in the cell. The kernel must not compare the two numbers by computing them. -/
theorem length_is (n : Nat) : lengthIs Js n = lengthOf n := congrArg (fun x : (Js).Number => Property.data (S := (Js).toSorts) (.num x) true false false) (EscapeRound.num_eq Js n)

/-- The store after the changes of one more element. -/
theorem onePushed_to (σ : Store) (o : Ref) (n : Nat) (v : Lang) :
    (onePushed (M := Js) o n v).foldl (Write.to (M := Js)) σ = (σ.setProp o (.str (Json.indexText n)) (Json.plain v)).setProp o (.str lengthText) (lengthOf (n + 1)) := by
  unfold onePushed
  rw [length_is]; rfl

/-- The same properties at the cell, as the list of them has them. -/
theorem IsArrayAt.put {σ : Store} {us : List Lang} (h : IsArrayAt σ o proto ws) (ps : List (Key sorts × Property sorts)) (few : us.length ≤ mostLength)
    (same : ps.foldl (fun qs p => write Hashed.same p.1 p.2 qs) (elements ws) = elements us) : Fills σ o proto us (ps.foldl (fun σ p => σ.setProp o p.1 p.2) σ) := by
  obtain ⟨c, l, hc, only⟩ := h.cell
  have all : ∀ (ps : List (Key sorts × Property sorts)) {σ : Store} {c : Cell}, σ.cell? o = some c → (ps.foldl (fun σ p => σ.setProp o p.1 p.2) σ).size = σ.size ∧
      (∃ c', (ps.foldl (fun σ p => σ.setProp o p.1 p.2) σ).cell? o = some c' ∧ c'.kind = c.kind ∧ c'.fields = c.fields ∧ c'.elems = c.elems ∧ c'.bindings = c.bindings ∧ c'.suspended = c.suspended ∧
        c'.props.toList = ps.foldl (fun qs p => write Hashed.same p.1 p.2 qs) c.props.toList) ∧ ∀ r, r ≠ o → (ps.foldl (fun σ p => σ.setProp o p.1 p.2) σ).cell? r = σ.cell? r := by
    intro ps
    induction ps with
    | nil => intro σ c hc; exact ⟨rfl, ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
    | cons p ps ih =>
      intro σ c hc
      obtain ⟨size, ⟨c', hc', k, f, e, b, s, ps'⟩, others⟩ := ih (put_cell hc p.1 p.2)
      refine ⟨size.trans rfl, ⟨c', hc', k, f, e, b, s, ps'.trans ?_⟩, fun r ne => (others r ne).trans (put_other _ _ ne)⟩
      show List.foldl _ ((c.props.set p.1 p.2).toList) ps = List.foldl _ (write Hashed.same p.1 p.2 c.props.toList) ps
      rw [Pairs.toList_set]
  obtain ⟨size, ⟨c', hc', k, f, e, b, s, ps'⟩, others⟩ := all ps hc
  refine ⟨Nat.le_of_eq size.symm, ⟨⟨c', l, hc', ⟨k.trans only.kind, f.trans only.fields, (congrArg _ e).trans only.elems, ?_, (congrArg _ b).trans only.bindings, s.trans only.suspended⟩⟩, few⟩, fun c₀ hc₀ => ?_, fun r _ ne => others r ne⟩
  · rw [ps', only.props]; exact same
  · rw [hc] at hc₀; cases hc₀
    exact ⟨c', hc', f⟩

/-- The properties that are written, when these values are pushed. -/
def puts : (n : Nat) → List Lang → List (Key sorts × Property sorts)
  | _, [] => []
  | n, v :: vs => (.str (Json.indexText n), Json.plain v) :: (.str lengthText, lengthOf (n + 1)) :: puts (n + 1) vs

theorem puts_elements : ∀ (vs ws : List Lang), ws.length + vs.length ≤ mostLength → (puts ws.length vs).foldl (fun qs p => write Hashed.same p.1 p.2 qs) (elements ws) = elements (ws ++ vs)
  | [], ws, _ => by rw [List.append_nil]; rfl
  | v :: vs, ws, few => by
    rw [List.length_cons] at few
    show (puts (ws.length + 1) vs).foldl _ (write Hashed.same (.str lengthText) (lengthOf (ws.length + 1)) (write Hashed.same (Key.str (Json.indexText ws.length)) (Json.plain v) (elements ws))) = _
    have size : (ws ++ [v]).length = ws.length + 1 := by rw [List.length_append]; rfl
    rw [elements_push v (by omega), ← size, puts_elements vs (ws ++ [v]) (by rw [size]; omega), List.append_assoc]; rfl

/-- And the length once more. -/
def allPuts (n : Nat) (vs : List Lang) : List (Key sorts × Property sorts) := puts n vs ++ [(.str lengthText, lengthOf (n + vs.length))]

theorem eachPushed_to (o : Ref) : ∀ (vs : List Lang) (n : Nat) (σ : Store),
    (eachPushed (M := Js) o n vs).foldl (Write.to (M := Js)) σ = (puts n vs).foldl (fun σ p => σ.setProp o p.1 p.2) σ
  | [], _, _ => rfl
  | v :: vs, n, σ => by
    have step := onePushed_to (p := p) (answers := answers) σ o n v
    have parts : (eachPushed (M := Js) o n (v :: vs)).foldl (Write.to (M := Js)) σ = (eachPushed (M := Js) o (n + 1) vs).foldl (Write.to (M := Js)) ((onePushed (M := Js) o n v).foldl (Write.to (M := Js)) σ) :=
      List.foldl_append (l := onePushed (M := Js) o n v) (l' := eachPushed (M := Js) o (n + 1) vs)
    exact parts.trans ((congrArg (fun σ => (eachPushed (M := Js) o (n + 1) vs).foldl (Write.to (M := Js)) σ) step).trans (eachPushed_to o vs (n + 1) _))

/-- All that `push` writes. -/
theorem allPushed_to (o : Ref) (n : Nat) (vs : List Lang) (σ : Store) : (allPushed (M := Js) o n vs).foldl (Write.to (M := Js)) σ =
    (allPuts n vs).foldl (fun σ p => σ.setProp o p.1 p.2) σ := by
  have parts : (allPushed (M := Js) o n vs).foldl (Write.to (M := Js)) σ = Store.setProp ((eachPushed (M := Js) o n vs).foldl (Write.to (M := Js)) σ) o (.str lengthText) (lengthIs Js (n + vs.length)) :=
    List.foldl_append (l := eachPushed (M := Js) o n vs) (l' := [.prop o (lengthKey (M := Js)) (lengthIs Js (n + vs.length))])
  refine parts.trans (((congrArg (fun a => Store.setProp ((eachPushed (M := Js) o n vs).foldl (Write.to (M := Js)) σ) o (.str lengthText) a) (length_is (p := p) (answers := answers) (n + vs.length)))).trans ?_)
  unfold allPuts
  rw [List.foldl_append]
  exact congrArg (fun σ : Store => σ.setProp o (.str lengthText) (lengthOf (n + vs.length))) (eachPushed_to o vs n σ)

/-- The Array after all of them. -/
theorem IsArrayAt.pushed (h : IsArrayAt σ o proto ws) (vs : List Lang) (few : ws.length + vs.length ≤ mostLength) :
    Fills σ o proto (ws ++ vs) ((allPushed (M := Js) o ws.length vs).foldl (Write.to (M := Js)) σ) := by
  have size : (ws ++ vs).length = ws.length + vs.length := List.length_append
  have same : (allPuts ws.length vs).foldl (fun qs p => write Hashed.same p.1 p.2 qs) (elements ws) = elements (ws ++ vs) := by
    unfold allPuts
    rw [List.foldl_append, puts_elements vs ws few, ← size]; exact elements_length (ws ++ vs)
  exact (allPushed_to (p := p) (answers := answers) o ws.length vs σ) ▸ h.put _ (by rw [size]; exact few) same

/-- What came after the changes is behind everything that was there. -/
theorem Fills.grows {υ : Store} (h : Fills σ o proto ws τ) (there : ∃ c, σ.cell? o = some c) (g : Grows τ υ) : Fills σ o proto ws υ := by
  obtain ⟨c₀, h₀⟩ := there
  have ho : (o : Nat) < σ.size := Nat.lt_of_not_le fun le => by rw [show σ.cell? o = none from Memory.get?_none _ le] at h₀; cases h₀
  have same := g.same o (Nat.lt_of_lt_of_le ho h.size)
  refine ⟨Nat.le_trans h.size g.size, ⟨?_, h.here.few⟩, fun c hc => ?_, fun r hr ne => (g.same r (Nat.lt_of_lt_of_le hr h.size)).trans (h.others r hr ne)⟩
  · obtain ⟨c, l, hc, only⟩ := h.here.cell
    exact ⟨c, l, same.trans hc, only⟩
  · obtain ⟨c', hc', e⟩ := h.slots c hc
    exact ⟨c', same.trans hc', e⟩

/-- It can be pushed to when nothing above it has an index as a name, in a store in which that can be computed (`isClear`). -/
theorem IsArrayAt.isOpen (h : IsArrayAt σ o proto ws) {fuel : Nat} (clear : isClear (M := Js) σ fuel (.obj proto) = true) : IsOpen (M := Js) σ o ws.length (fuel + 1) := by
  have nothing (s : (Js).Str) (i : Nat) (hs : Prim.arrayIndex? (M := Js) s = some i) (le : ws.length ≤ i) : (Js).prop σ o (.str s) = none :=
    (h.element hs).trans (by rw [List.getElem?_eq_none le]; rfl)
  refine ⟨h.array, h.ordinary fun _ => rfl, h.ordinary fun _ => rfl, nothing, fun s i hs le => ?_⟩
  unfold isFreeAbove
  rw [h.ordinary fun _ => rfl, h.ordinary fun _ => rfl, h.ordinary fun _ => rfl, nothing s i hs le, h.above]
  exact free_of_clear hs fuel _ clear

end

/-! ## push -/

section
variable {P : Machine.Program} {H : HostOps (withAnswers p answers)} {cx : List Ref} {ag : Ref} {σ : (withAnswers p answers).Store} {o proto args : Ref} {ws vs : List Lang} {new : Value (withAnswers p answers)}

/-- spec 031 FR10 (§23.1.3.23): **`xs.push(v₁, …)` puts these values behind the elements and returns the new length**, for every list of elements and every list of values. The Array's cell has the elements
`ws ++ vs` then, every other cell that was there is as it was, and new ones are behind them. `args` is the List in which a built-in function gets its arguments. Nothing above the Array may have an index as a name
(`isClear`): a script could have put a setter there. -/
theorem push_gives (has : HasPush P) (bits : 64 ≤ p.limits.bigIntBits) (room : 100 ≤ p.limits.stringLength) (h : IsArrayAt σ o proto ws) {fuel : Nat} (clear : isClear (M := Js) σ fuel (.obj proto) = true)
    (few : ws.length + vs.length ≤ mostLength) (there : There (M := Js) σ args) (are : (Js).elems σ args = vs.map (·.val)) :
    Called P H cx ag σ n%"%Array.prototype.push%" [.obj o, new, .list args] fun x τ => x = .normal (.num ((Js).numOf (.int (ws.length + vs.length : Nat)))) ∧ Fills σ o proto (ws ++ vs) τ := by
  refine (pushes (M := Js) has bits room (h.isOpen clear) (by unfold mostLength at few; exact few) there are).imp fun x τ ⟨e, wrote⟩ => ⟨e.trans ?_, ?_⟩
  · exact congrArg (fun x : (Js).Number => (Val.normal (.num x) : Value Js)) (EscapeRound.num_eq Js _)
  · obtain ⟨c, l, hc, _⟩ := h.cell
    refine (h.pushed (p := p) (answers := answers) vs few).grows ⟨c, hc⟩ (wrote.grows fun w hw => ?_)
    -- each of the changes is of a property
    have all : ∀ (vs : List Lang) (n : Nat), ∀ w ∈ eachPushed (M := Js) o n vs, w.isOfOne = true := by
      intro vs
      induction vs with
      | nil => intro n w hw; cases hw
      | cons v vs ih =>
        intro n w hw
        rcases List.mem_append.1 hw with hw | hw
        · simp only [onePushed, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> rfl
        · exact ih (n + 1) w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact all vs _ w hw
    · cases List.mem_singleton.1 hw; rfl

end

end Facts.Elements
