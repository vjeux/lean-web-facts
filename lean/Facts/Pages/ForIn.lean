import Facts.Pages.ForInStart
import Facts.PlainObjects
import Facts.Said

/-!
# `for (k in o)` over an object with any names

The theorems of `Facts.Pages.ForInStart` and `Facts.Pages.ForInNext` are about any model and any chain of objects. Here they are for the store of an engine and for an object by its cell, with any names and values `ps`
(`IsPlainAt`), when nothing above it has an enumerable property with a String key, as nothing in a new realm has. Then the loop gives the names of `o`, in the order `inOrder`: those that are array indices first, by
size, and then the others as they are in `ps` (spec 025 FR5).
-/

namespace Facts.ForIn

open Ecma Ecma.Machine EcmaEngine EcmaEngine.Pairs EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties EcmaEngine.ShortcutCorrect.Arguments Facts.Json Facts.Exact Facts.Own Facts.Setting Facts.Making Facts.Walking Facts.PlainObjects

variable {p : Profile} {answers : Answers}

/-- The model of an engine. -/
local notation "Js" => withAnswers p answers

variable {P : Machine.Program} {H : HostOps (withAnswers p answers)} {cx : List Ref} {ag : Ref} {σ τ : (withAnswers p answers).Store}

/-! ## The order of the names -/

/-- Puts an array index among others, which are in increasing order. -/
def insert (n : Nat) (s : Text) : List (Nat × Text) → List (Nat × Text)
  | [] => [(n, s)]
  | (m, t) :: ps => match Nat.ble m n with
    | true => (m, t) :: insert n s ps
    | false => (n, s) :: (m, t) :: ps

/-- The number of a name that is an array index (§6.1.7): "0", "7" and "4294967294", and not "07", "-1" or "4294967295". -/
def indexOf (s : Text) : Option Nat := Prim.arrayIndex? (M := model .v8) s

/-- The array indices among some names, by size, and `others` that were found before. -/
def indices : List Text → (others : List (Nat × Text)) → List (Nat × Text)
  | [], others => others
  | s :: ss, others => match indexOf s with
    | some n => indices ss (insert n s others)
    | none => indices ss others

/-- spec 025 FR5 (§10.1.11.1): **the order in which a loop gives some names**: the array indices by size, and then the others as they are. -/
def inOrder (ss : List Text) : List Text := (indices ss []).map (·.2) ++ ss.filter fun s => (indexOf s).isNone

theorem indices_none : ∀ {ss : List Text} {others : List (Nat × Text)}, (∀ s ∈ ss, indexOf s = none) → indices ss others = others
  | [], _, _ => rfl
  | s :: ss, _, h => by
    unfold indices
    rw [h s (.head _)]; exact indices_none fun t ht => h t (.tail _ ht)

/-- Names of which none is an array index stay as they are, as those of props and of styles. -/
theorem inOrder_eq {ss : List Text} (h : ∀ s ∈ ss, indexOf s = none) : inOrder ss = ss := by
  unfold inOrder
  rw [indices_none h]
  exact List.filter_eq_self.2 fun s hs => by rw [h s hs]; rfl

theorem insert_perm (n : Nat) (s : Text) : ∀ ps : List (Nat × Text), (insert n s ps).Perm ((n, s) :: ps)
  | [] => .refl _
  | (m, t) :: ps => by
    unfold insert
    split
    · exact ((insert_perm n s ps).cons _).trans (.swap ..)
    · exact .refl _

theorem indices_perm : ∀ (ss : List Text) (others : List (Nat × Text)), ((indices ss others).map (·.2)).Perm (others.map (·.2) ++ ss.filter fun s => !(indexOf s).isNone)
  | [], others => by rw [List.filter_nil, List.append_nil]; exact .refl _
  | s :: ss, others => by
    unfold indices
    cases h : indexOf s with
    | some n =>
      rw [List.filter_cons_of_pos (by rw [h]; rfl)]
      refine (indices_perm ss _).trans ?_
      exact (((insert_perm n s others).map (·.2)).append_right _).trans List.perm_middle.symm
    | none =>
      rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true)]
      exact indices_perm ss others

/-- Each name comes as often as it's there. -/
theorem inOrder_perm (ss : List Text) : (inOrder ss).Perm ss := by
  unfold inOrder
  refine ((indices_perm ss []).append_right _).trans ?_
  rw [List.map_nil, List.nil_append]
  exact List.perm_append_comm.trans (List.filter_append_perm _ ss)

/-- In increasing order. -/
def Increasing (ps : List (Nat × Text)) : Prop := ps.Pairwise fun a b => a.1 ≤ b.1

theorem Increasing.insert {n : Nat} {s : Text} : ∀ {ps : List (Nat × Text)}, Increasing ps → Increasing (insert n s ps)
  | [], _ => List.pairwise_singleton _ _
  | (m, t) :: ps, h => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
    unfold Increasing ForIn.insert
    split
    · next le =>
      refine List.pairwise_cons.2 ⟨fun q hq => ?_, Increasing.insert h₂⟩
      rcases List.mem_cons.1 ((insert_perm n s ps).mem_iff.1 hq) with rfl | hq
      · exact Nat.le_of_ble_eq_true le
      · exact h₁ q hq
    · next le =>
      have less : n < m := Nat.lt_of_not_le fun h => by rw [Nat.ble_eq_true_of_le h] at le; cases le
      refine List.pairwise_cons.2 ⟨fun q hq => ?_, h⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Nat.le_of_lt less
      · exact Nat.le_trans (Nat.le_of_lt less) (h₁ q hq)

/-- The array indices really come by size. -/
theorem indices_increasing : ∀ (ss : List Text) {others : List (Nat × Text)}, Increasing others → Increasing (indices ss others)
  | [], _, h => h
  | s :: ss, _, h => by
    unfold indices
    split
    · exact indices_increasing ss h.insert
    · exact indices_increasing ss h

/-! ## The machine puts them in this order -/

theorem reverseKeys_eq {M : Model} : ∀ (ks : List (Nat × Value M)) (acc : List (Value M)), Prim.reverseKeys ks acc = (ks.map (·.2)).reverse ++ acc
  | [], _ => rfl
  | (_, k) :: ks, acc => by
    unfold Prim.reverseKeys
    rw [reverseKeys_eq ks (k :: acc), List.map_cons, List.reverse_cons, List.append_assoc]; rfl

/-- The names as the machine has them. -/
def valued (ps : List (Nat × Text)) : List (Nat × Val sorts) := ps.map fun q => (q.1, .str q.2)

theorem insert_last {n : Nat} {s : Text} : ∀ {ps : List (Nat × Text)}, (∀ q ∈ ps, q.1 ≤ n) → insert n s ps = ps ++ [(n, s)]
  | [], _ => rfl
  | (m, t) :: ps, h => by
    unfold insert
    rw [Nat.ble_eq_true_of_le (h (m, t) (.head _)), insert_last fun q hq => h q (.tail _ hq)]; rfl

theorem insert_before {n m : Nat} {s t : Text} (less : n < m) : ∀ ps : List (Nat × Text), insert n s (ps ++ [(m, t)]) = insert n s ps ++ [(m, t)]
  | [] => by
    have : Nat.ble m n = false := by cases h : Nat.ble m n <;> first | rfl | exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_le.2 less)
    show (match Nat.ble m n with | true => _ | false => _) = _
    rw [this]; rfl
  | (k, u) :: ps => by
    have ih := insert_before (s := s) (t := t) less ps
    show (match Nat.ble k n with | true => (k, u) :: insert n s (ps ++ [(m, t)]) | false => (n, s) :: (k, u) :: (ps ++ [(m, t)])) = (match Nat.ble k n with | true => (k, u) :: insert n s ps | false => (n, s) :: (k, u) :: ps) ++ [(m, t)]
    rw [ih]
    cases Nat.ble k n <;> rfl

/-- The machine has the array indices in decreasing order while it looks for more. -/
theorem insertIndex_eq (n : Nat) (s : Text) : ∀ {ps : List (Nat × Text)}, (ps.Pairwise fun a b => b.1 ≤ a.1) → Prim.insertIndex (M := Js) n (.str s) (valued ps) = valued (insert n s ps.reverse).reverse
  | [], _ => rfl
  | (m, t) :: ps, h => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
    show (match Nat.ble m n with | true => (n, (.str s : Val sorts)) :: valued ((m, t) :: ps) | false => (m, (.str t : Val sorts)) :: Prim.insertIndex (M := Js) n (.str s) (valued ps)) = _
    rw [List.reverse_cons]
    cases le : Nat.ble m n with
    | true =>
      have le := Nat.le_of_ble_eq_true le
      rw [insert_last fun q hq => ?_, List.reverse_append, List.reverse_append, List.reverse_reverse]; · rfl
      rcases List.mem_append.1 hq with hq | hq
      · exact Nat.le_trans (h₁ q (List.mem_reverse.1 hq)) le
      · cases List.mem_singleton.1 hq; exact le
    | false =>
      have less : n < m := Nat.lt_of_not_le fun h => by rw [Nat.ble_eq_true_of_le h] at le; cases le
      rw [insert_before less, List.reverse_append, insertIndex_eq n s h₂]; rfl

theorem indexKeys_eq : ∀ (ss : List Text) {ps : List (Nat × Text)}, (ps.Pairwise fun a b => b.1 ≤ a.1) → Prim.indexKeys (M := Js) (ss.map Key.str) (valued ps) = valued (indices ss ps.reverse).reverse
  | [], ps, _ => by show valued ps = valued ps.reverse.reverse; rw [List.reverse_reverse]
  | s :: ss, ps, h => by
    show (match indexOf s with | some n => Prim.indexKeys (M := Js) (ss.map Key.str) (Prim.insertIndex (M := Js) n (.str s) (valued ps)) | none => Prim.indexKeys (M := Js) (ss.map Key.str) (valued ps)) = _
    unfold indices
    cases indexOf s with
    | none => exact indexKeys_eq ss h
    | some n =>
      have next : (insert n s ps.reverse).reverse.Pairwise fun a b => b.1 ≤ a.1 := List.pairwise_reverse.2 (Increasing.insert (List.pairwise_reverse.2 h))
      show Prim.indexKeys (M := Js) (ss.map Key.str) (Prim.insertIndex (M := Js) n (.str s) (valued ps)) = valued (indices ss (insert n s ps.reverse)).reverse
      rw [insertIndex_eq n s h, indexKeys_eq ss next, List.reverse_reverse]

theorem stringKeys_eq : ∀ ss : List Text, Prim.stringKeys (M := Js) (ss.map Key.str) = (ss.filter fun s => (indexOf s).isNone).map (Val.str (S := sorts))
  | [] => rfl
  | s :: ss => by
    show (match indexOf s with | some _ => Prim.stringKeys (M := Js) (ss.map Key.str) | none => .str s :: Prim.stringKeys (M := Js) (ss.map Key.str)) = _
    cases h : indexOf s with
    | some n => rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true)]; exact stringKeys_eq ss
    | none => rw [List.filter_cons_of_pos (by rw [h]; rfl)]; exact congrArg _ (stringKeys_eq ss)

theorem symbolKeys_eq : ∀ ss : List Text, Prim.symbolKeys (M := Js) (ss.map Key.str) = []
  | [] => rfl
  | _ :: ss => symbolKeys_eq ss

theorem valued_reverse (ps : List (Nat × Text)) : ((valued ps.reverse).map (·.2)).reverse = (ps.map (·.2)).map (Val.str (S := sorts)) := by
  unfold valued
  rw [List.map_map, ← List.map_reverse, List.reverse_reverse, List.map_map]; rfl

/-- An object with these names has them as its keys in the order of `inOrder`. -/
theorem names_eq (ss : List Text) : names (M := Js) (ss.map Key.str) = (inOrder ss).map (Val.str (S := sorts)) := by
  have index : Prim.reverseKeys (M := Js) (Prim.indexKeys (M := Js) (ss.map Key.str) []) [] = ((indices ss []).map (·.2)).map (Val.str (S := sorts)) := by
    exact (congrArg (Prim.reverseKeys (M := Js) · []) (indexKeys_eq (ps := []) ss .nil)).trans ((reverseKeys_eq (M := Js) _ []).trans ((List.append_nil _).trans (valued_reverse _)))
  have own : ownKeys (M := Js) (ss.map Key.str) = (inOrder ss).map (Val.str (S := sorts)) := by
    unfold ownKeys inOrder
    rw [index, stringKeys_eq, symbolKeys_eq, List.map_append]
    exact List.append_nil _
  unfold names
  rw [own]
  exact List.filter_eq_self.2 fun v hv => by obtain ⟨s, _, rfl⟩ := List.mem_map.1 hv; rfl

/-! ## Which of them come -/

/-- Keys that are all hidden give nothing. -/
theorem coming_none {M : Model} : ∀ {keys : List (Value M × Bool)} {visited : List (Value M)}, (∀ q ∈ keys, q.2 = false) → coming visited keys = []
  | [], _, _ => rfl
  | (k, b) :: keys, visited, h => by
    have rest {visited : List (Value M)} := coming_none (keys := keys) (visited := visited) fun q hq => h q (.tail _ hq)
    cases hk : isAmong k visited with
    | true => rw [coming_old hk]; exact rest
    | false => rw [coming_hidden hk (h _ (.head _))]; exact rest

/-- Names that are all different and can all be seen come as they are, and what is hidden behind them doesn't. -/
theorem coming_all {M : Model} : ∀ {ks : List (Value M)} {visited : List (Value M)} {above : List (Value M × Bool)}, (∀ k ∈ ks, isText k = true) → ks.Nodup → (∀ k ∈ ks, k ∉ visited) → (∀ q ∈ above, q.2 = false) →
    coming visited (ks.map (·, true) ++ above) = ks
  | [], _, _, _, _, _, h => coming_none h
  | k :: ks, visited, above, text, nodup, fresh, h => by
    obtain ⟨n₁, n₂⟩ := List.nodup_cons.1 nodup
    have new : isAmong k visited = false := by
      cases hk : isAmong k visited with
      | false => rfl
      | true => exact absurd ((isAmong_mem (strings_same (text k (.head _)))).1 hk) (fresh k (.head _))
    show coming visited ((k, true) :: (ks.map (·, true) ++ above)) = _
    rw [coming_shown new rfl, coming_all (fun k hk => text k (.tail _ hk)) n₂ (fun k' hk' m => ?_) h]
    rcases List.mem_append.1 m with m | m
    · exact fresh k' (.tail _ hk') m
    · exact n₁ (List.mem_singleton.1 m ▸ hk')

/-! ## An object by its cell -/

/-- An object of which a loop sees nothing: it has the ordinary internal methods, and no enumerable property with a String key. So are `Object.prototype` and the prototypes of classes. -/
structure IsHidden {M : Model} (σ : M.Store) (o : Ref) : Prop where
  is : IsLoopable σ o
  hides : ∀ s p, M.prop σ o (.str s) = some p → isEnumerable p = false

theorem IsHidden.keys {M : Model} {σ : M.Store} {o : Ref} (h : IsHidden σ o) : ∀ q ∈ keysOf σ o, q.2 = false := fun q hq => by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq
  obtain ⟨s, rfl, there⟩ := names_keys hv
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 there
  exact (names_shown hp).trans (h.hides s p hp)

theorem isLoopable {o proto : Ref} {ps : List (Text × Lang)} (h : IsPlainAt σ o proto ps) : IsLoopable (M := Js) σ o := by
  obtain ⟨l, field⟩ := h.field (p := p) (answers := answers)
  exact ⟨by rw [h.kind]; exact nofun, field _, field _, field _, h.ordinary fun _ => rfl, h.ordinary fun _ => rfl, h.ordinary fun _ => rfl⟩

theorem named_keys (ps : List (Text × Lang)) : (named ps).map Prod.fst = (namesOf ps).map (Key.str (S := sorts)) := by
  unfold named namesOf; rw [List.map_map, List.map_map]; rfl

theorem propKeys_of {o proto : Ref} {ps : List (Text × Lang)} (h : IsPlainAt σ o proto ps) : (Js).propKeys σ o = (namesOf ps).map Key.str := by
  obtain ⟨c, l, hc, only⟩ := h.cell
  show ((Store.props σ o).toList).map Prod.fst = _
  unfold Store.props
  rw [show Store.cell? σ o = some c from hc]
  show c.props.toList.map Prod.fst = _
  exact (congrArg (List.map Prod.fst) only.props).trans (named_keys ps)

/-- Its keys, each enumerable. -/
theorem keysOf_plain {o proto : Ref} {ps : List (Text × Lang)} (h : IsPlainAt σ o proto ps) : keysOf (M := Js) σ o = ((inOrder (namesOf ps)).map (Val.str (S := sorts))).map (·, true) := by
  refine (congrArg (List.map fun k => (k, isShown (M := Js) σ o k)) ((congrArg (names (M := Js)) (propKeys_of h)).trans (names_eq _))).trans ?_
  refine (List.map_map (l := inOrder (namesOf ps))).trans (.trans ?_ (List.map_map (l := inOrder (namesOf ps))).symm)
  refine List.map_congr_left fun s hs => ?_
  have mem : s ∈ namesOf ps := (inOrder_perm _).mem_iff.1 hs
  have there : ((Js).prop σ o (.str s)).isSome = true := by
    rw [(Js).laws.prop_isSome]
    exact List.any_eq_true.2 ⟨.str s, (congrArg (Key.str s ∈ ·) (propKeys_of h)).mpr (List.mem_map_of_mem mem), keyIs_self (M := Js) _⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 there
  have plain_ : isEnumerable q = true := by
    rw [h.prop s] at hq
    cases hv : valueIn s ps with
    | none => rw [hv] at hq; cases hq
    | some v => rw [hv] at hq; cases hq; rfl
  show ((Val.str s : Val sorts), isShown (M := Js) σ o (.str s)) = _
  rw [show isShown (M := Js) σ o (.str s) = true from (names_shown hq).trans plain_]; rfl

/-- Whether a loop sees nothing of an object, by its cell. So it can be computed for the `Object.prototype` of a page. -/
def hidesAll (c : Cell) : Bool :=
  ([n%"ShowsMore", n%"ErrorData", n%"TypedArrayName", n%"OwnPropertyKeys", n%"GetOwnProperty", n%"GetPrototypeOf"].all fun f => (find? f c.fields).isNone) &&
  c.props.toList.all fun q => match q.1 with
    | .str _ => !isEnumerable (M := model .v8) q.2
    | .sym _ => true

theorem hidden_of {o : Ref} {c : Cell} (hc : Store.cell? σ o = some c) (h : hidesAll c = true) : IsHidden (M := Js) σ o := by
  unfold hidesAll at h
  rw [Bool.and_eq_true] at h
  have absent (f : Name) (hf : f ∈ [n%"ShowsMore", n%"ErrorData", n%"TypedArrayName", n%"OwnPropertyKeys", n%"GetOwnProperty", n%"GetPrototypeOf"]) : (Js).field σ o f = .absent := by
    rw [(Js).laws.fields_eq]
    show (find? f (Store.fields σ o)).getD .absent = _
    unfold Store.fields
    rw [hc]
    have := List.all_eq_true.1 h.1 f hf
    show (find? f c.fields).getD .absent = _
    rw [Option.isNone_iff_eq_none.1 this]; rfl
  have ordinary (f : Name) (hf : f ∈ [n%"ShowsMore", n%"ErrorData", n%"TypedArrayName", n%"OwnPropertyKeys", n%"GetOwnProperty", n%"GetPrototypeOf"]) : hasOrdinary (M := Js) σ o f = true := by
    unfold hasOrdinary; rw [absent f hf]
  refine ⟨⟨?_, absent _ (by decide), absent _ (by decide), absent _ (by decide), ordinary _ (by decide), ordinary _ (by decide), ordinary _ (by decide)⟩, fun s q hq => ?_⟩
  · show Store.kind σ o ≠ none
    unfold Store.kind; rw [hc]; exact nofun
  · have at_ : c.props.get? (Key.str s) = some q := by
      have : (Store.props σ o).get? (Key.str s) = some q := hq
      unfold Store.props at this; rw [hc] at this; exact this
    have mem := Facts.Exact.lookup_mem ((Pairs.get?_eq _ _).symm.trans at_)
    have := List.all_eq_true.1 h.2 _ mem
    have flag : isEnumerable (M := model .v8) q = false := by simpa using this
    exact (show isEnumerable (M := Js) q = isEnumerable (M := model .v8) q by cases q <;> rfl).trans flag

/-- The names that a loop over `o` gives: those of `o`, in order. -/
def looped (ps : List (Text × Lang)) : List (Val sorts) := (inOrder (namesOf ps)).map .str

/-- An object with these names, and `above` the objects above it, of which a loop sees nothing. -/
structure Loops (σ : (withAnswers p answers).Store) (o : Ref) (above : List Ref) (ps : List (Text × Lang)) : Prop where
  plain : ∃ proto, IsPlainAt σ o proto ps
  names : (namesOf ps).Nodup
  linked : Linked (M := Js) σ (o :: above)
  hidden : ∀ a ∈ above, IsHidden (M := Js) σ a

theorem Loops.coming {o : Ref} {above : List Ref} {ps : List (Text × Lang)} (h : Loops σ o above ps) : Walking.coming (M := Js) [] ((o :: above).flatMap (keysOf σ)) = looped ps := by
  obtain ⟨proto, plain⟩ := h.plain
  rw [List.flatMap_cons, keysOf_plain plain]
  refine coming_all (M := Js) (fun k hk => ?_) ?_ (fun _ _ => nofun) fun q hq => ?_
  · obtain ⟨s, _, rfl⟩ := List.mem_map.1 hk; rfl
  · exact List.pairwise_map.2 (((inOrder_perm _).nodup_iff.2 h.names).imp fun ne e => ne (by cases e; rfl))
  · obtain ⟨a, ha, hq⟩ := List.mem_flatMap.1 hq
    exact (h.hidden a ha).keys q hq

theorem Loops.all {o : Ref} {above : List Ref} {ps : List (Text × Lang)} (h : Loops σ o above ps) : ∀ x ∈ o :: above, IsLoopable (M := Js) σ x := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · obtain ⟨_, plain⟩ := h.plain; exact isLoopable plain
  · exact (h.hidden x hx).is

/-! ## The loop -/

/-- The names "value" and "done". -/
def valueText : Text := .ofLiteral u%"value"
def doneText : Text := .ofLiteral u%"done"

/-- **The iterator `w` gives the names `ss` in this order, and then it's at the end.** -/
abbrev Gives (σ : (withAnswers p answers).Store) (w : Walk (withAnswers p answers)) (ss : List Text) : Prop := ToCome (M := Js) σ w (ss.map .str)

theorem lookup_cons {κ α : Type} [Hashed κ] (k j : κ) (a : α) (ps : List (κ × α)) : lookup Hashed.same k ((j, a) :: ps) = (match Hashed.same k j with | true => some a | false => lookup Hashed.same k ps) := rfl

theorem propertyIn_lookup : ∀ (ps : Props) (k : Key sorts), propertyIn (M := Js) ps k = lookup Hashed.same k ps
  | [], _ => rfl
  | (j, a) :: ps, k => by
    have ih := propertyIn_lookup ps k
    rw [lookup_cons, ← ih]
    show Option.map (fun q : Key sorts × Property sorts => q.2) (((j, a) :: ps).find? fun q => (Js).keyIs k q.1) = _
    rw [List.find?_cons]
    have same : (Js).keyIs k j = Hashed.same k j := Bool.eq_iff_iff.2 ((keyIs_eq_iff (M := Js) k j).trans (Hashed.same_iff k j).symm)
    have same : (Js).keyIs k (j, a).1 = Hashed.same k j := same
    rw [same]
    cases Hashed.same k j <;> rfl

theorem lookup_out {κ α : Type} [Hashed κ] {k : κ} : ∀ {ps : List (κ × α)}, k ∉ ps.map (·.1) → lookup Hashed.same k ps = none
  | [], _ => rfl
  | (j, a) :: ps, h => by
    rw [lookup_cons]
    cases e : Hashed.same k j with
    | true => exact absurd (((Hashed.same_iff _ _).1 e) ▸ .head _) h
    | false => exact lookup_out fun m => h (.tail _ m)

/-- Pairs with the same keys, each once, and with the same value for each key. -/
theorem pairs_eq {κ α : Type} [Hashed κ] : ∀ {ps qs : List (κ × α)}, ps.map (·.1) = qs.map (·.1) → (qs.map (·.1)).Nodup → (∀ k, lookup Hashed.same k ps = lookup Hashed.same k qs) → ps = qs
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | (k, a) :: ps, (j, b) :: qs, h, nodup, same => by
    obtain ⟨e, rest⟩ := List.cons.inj h
    obtain rfl : k = j := e
    obtain ⟨n₁, n₂⟩ := List.nodup_cons.1 nodup
    have self : Hashed.same k k = true := (Hashed.same_iff _ _).2 rfl
    have first := same k
    rw [lookup_cons, lookup_cons, self] at first
    obtain rfl : a = b := Option.some.inj first
    have n₁ : k ∉ qs.map (·.1) := n₁
    refine congrArg _ (pairs_eq rest n₂ fun i => ?_)
    have at_ := same i
    rw [lookup_cons, lookup_cons] at at_
    cases e : Hashed.same i k with
    | true => cases (Hashed.same_iff _ _).1 e; rw [lookup_out n₁, lookup_out (rest ▸ n₁)]
    | false => rw [e] at at_; exact at_

/-- Pairs of which none is found are none. -/
theorem pairs_none {κ α : Type} [Hashed κ] : ∀ {ps : List (κ × α)}, (∀ k, lookup Hashed.same k ps = none) → ps = []
  | [], _ => rfl
  | (k, a) :: ps, h => by
    have := h k
    rw [lookup_cons, (Hashed.same_iff _ _).2 rfl] at this; cases this

/-- What an object that an algorithm made is, by its cell. -/
theorem plain_of {o el proto : Ref} {ps : List (Text × Lang)} (nodup : (namesOf ps).Nodup) (h : Object (M := Js) σ τ o (objectFields proto el) (named ps)) : IsPlainAt τ o proto ps := by
  have has : contentsOf (Store.cell? τ o) = objectOf (M := Js) (objectFields proto el) (named ps) := (contents_eq p τ o).symm.trans h.has
  cases hc : Store.cell? τ o with
  | none => rw [hc] at has; cases congrArg Contents.kind has
  | some c =>
    rw [hc] at has
    refine ⟨c, el, hc, Option.some.inj (congrArg Contents.kind has), congrArg Contents.fields has, congrArg Contents.elems has, ?_, ?_, congrArg Contents.suspended has⟩
    · have keys : c.props.toList.map (·.1) = (named ps).map (·.1) := congrArg Contents.propKeys has
      refine pairs_eq keys ?_ fun k => ?_
      · rw [named_keys]; exact List.pairwise_map.2 (nodup.imp fun ne e => ne (by cases e; rfl))
      · rw [← Pairs.get?_eq]
        refine (congrFun (congrArg Contents.prop has) k).trans ?_
        show propertyIn (M := Js) (named ps) k = _
        exact propertyIn_lookup (named ps) k
    · exact pairs_none fun k => (Pairs.get?_eq _ _).symm.trans (congrFun (congrArg Contents.binding has) k)

theorem names_apart {v d : Lang} : (namesOf [(valueText, v), (doneText, d)]).Nodup := show [valueText, doneText].Nodup by decide

/-- spec 025 FR5 (§14.7.5.9): **`for (k in o)` gets an iterator that gives the names of `o` in order,** for an object with any names and values. Everything that was there is as it was. What the iterator knows are new
cells, and the objects of the chain: as long as these are as they are, it gives these names (`ToCome.same`). -/
theorem enumerates {o : Ref} {above : List Ref} {ps : List (Text × Lang)} {proto : Value Js} (has : HasWalking P) (h : Loops σ o above ps) (intrinsic : IsIntrinsic (M := Js) σ cx n%"ForInIteratorPrototype" proto) :
    EndsIn P H cx ag σ n%"EnumerateObjectProperties" [.obj o] fun v τ => ∃ w : Walk Js, v = .obj w.it ∧ Begins (M := Js) σ τ w o above proto ((inOrder (namesOf ps)).map .str) :=
  (enumerated (M := Js) has h.all h.linked intrinsic).imp fun v τ ⟨w, e, begins⟩ => ⟨w, e, by rw [h.coming] at begins; exact begins⟩

/-- spec 025 FR5 (§14.7.5.10.2.1): **each call of `next` gives the next name, `{value: s, done: false}`, and after the last one `{value: undefined, done: true}`.** Only the iterator's own cells have changed. -/
theorem nexts {w : Walk Js} {ss : List Text} {object : Ref} {target : Value Js} (has : HasWalking P) (h : Gives σ w ss) (returns : Returns (M := Js) σ cx w.own (.obj object)) :
    EndsIn P H cx ag σ n%"%ForInIteratorPrototype.next%" [.obj w.it, target] fun v τ => Touches (M := Js) w.own σ τ ∧ ∃ r : Ref, v = .normal (.obj r) ∧ (Js).contents σ r = .none sorts ∧ match ss with
      | [] => IsPlainAt τ r object [(valueText, ⟨.undefined, rfl⟩), (doneText, ⟨.bool true, rfl⟩)]
      | s :: rest => IsPlainAt τ r object [(valueText, ⟨.str s, rfl⟩), (doneText, ⟨.bool false, rfl⟩)] ∧ Gives τ w rest := by
  refine (next_gives (M := Js) (target := target) has h returns).imp fun v τ gives => ?_
  cases ss with
  | nil =>
    obtain ⟨touches, r, e, el, _, is⟩ := gives
    exact ⟨touches, r, e, is.new, plain_of names_apart (ps := [(valueText, ⟨.undefined, rfl⟩), (doneText, ⟨.bool true, rfl⟩)]) is⟩
  | cons s rest =>
    obtain ⟨touches, come, r, s', e', e, el, _, is⟩ := gives
    cases e'
    exact ⟨touches, r, e, is.new, plain_of names_apart (ps := [(valueText, ⟨.str s, rfl⟩), (doneText, ⟨.bool false, rfl⟩)]) is, come⟩

end Facts.ForIn
