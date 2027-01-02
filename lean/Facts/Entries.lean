import Ecma.Machine.ByKey
import EcmaEngine.PropertyCorrect
import Facts.Wrote

/-!
# Map and Set with any contents

A Map keeps its entries in [[MapData]], a List of Records with [[Key]] and [[Value]] (§24.1), and a Set its elements in [[SetData]] (§24.2). Here are `get`, `has`, `set`, `add` and `delete` for a Map or a Set with
any entries, and for any value of the language as the key, also one that nobody knows (spec 025 FR5). A theorem says what the call returns, and names each change; all else is as it was.

An entry that was deleted stays in the List with ~empty~ for its key, so nobody finds it again.
-/

namespace Facts.Entries

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_record evalAll_two evalAll_cons eval_var test_is test_not)

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ τ : M.Store} {K : List (Frame M.toSorts) → Prop}

/-! ## The search -/

/-- SameValue (§7.2.8) of two values of the language. -/
def same (v w : Value M) : Bool := sameKey M.strIs M.numIs M.bigIs v w

/-- Where the first element is whose key is the same as `k`, if there is one. -/
def place (key : Value M → Value M) (k : Value M) : List (Value M) → Option Nat
  | [] => none
  | v :: vs => match same (key v) k with
    | true => some 0
    | false => (place key k vs).map (· + 1)

theorem firstAt_place {field : Ref → Name → Value M} {f : Option Name} {key : Value M → Value M} {k : Value M} : ∀ (vs : List (Value M)) (i : Nat), (∀ v ∈ vs, keyIn field f v = some (key v)) →
    firstAt (keyIn field f) (sameKey M.strIs M.numIs M.bigIs · k) i vs = some ((place key k vs).map (i + ·))
  | [], _, _ => rfl
  | v :: vs, i, h => by
    unfold firstAt place
    rw [h v (.head _)]
    show (match sameKey M.strIs M.numIs M.bigIs (key v) k with | true => _ | false => _) = _
    unfold same
    cases sameKey M.strIs M.numIs M.bigIs (key v) k with
    | true => rfl
    | false =>
      show firstAt _ _ (i + 1) vs = _
      rw [firstAt_place vs (i + 1) fun w hw => h w (.tail _ hw)]
      cases place key k vs with
      | none => rfl
      | some j => show some (some (i + 1 + j)) = some (some (i + (j + 1))); rw [Nat.add_right_comm, Nat.add_assoc]

/-- What is at that place is the first such element. -/
theorem place_lt {key : Value M → Value M} {k : Value M} : ∀ {vs : List (Value M)} {i : Nat}, place key k vs = some i → i < vs.length
  | v :: vs, i, h => by
    unfold place at h
    split at h
    · cases h; exact Nat.succ_pos _
    · cases hp : place key k vs with
      | none => rw [hp] at h; cases h
      | some j => rw [hp] at h; cases h; exact Nat.succ_lt_succ (place_lt hp)

end Facts.Entries

namespace EcmaEngine.ShortcutCorrect

open Ecma Ecma.Machine Facts.Entries

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref} {K : List (Frame M.toSorts) → Prop} {a : AlgId} {pc : Nat} {p : Notation.StepPath} {L : Locals M}
  {Q : Value M → M.Store → Prop}

/-- "For each … such that": the steps for the first element whose key is the same as the one that is looked for, or the steps after that when there is none. `key` says what the key of an element is. -/
theorem Ends.search {x rest skip : Nat} {xs : Exp} {t : Test} {q : ByKey} {key : Value M → Value M} {k : Value M} {r : Ref} (hf : fetch P a pc = some ⟨p, .first x rest xs t skip⟩) (ht : t.byKey? x = some q)
    (hx : x < L.size) (hl : ∀ E, In P cx ag K E → Machine.eval E L xs σ = .ok (.list r) σ) (hb : ∀ E, In P cx ag K E → Machine.eval E L q.key σ = .ok k σ) (hk : q.fits k = true)
    (hkeys : ∀ v ∈ M.elems σ r, keyIn (M.field σ) q.field v = some (key v))
    (found : ∀ i v, place key k (M.elems σ r) = some i → (M.elems σ r)[i]? = some v → Ends P H cx ag K σ a (pc + 1) (setLocal (setLocal L x v) rest (.rest [])) Q)
    (nothing : place key k (M.elems σ r) = none → ∀ L' : Locals M, L'.size = L.size → (∀ y, y ≠ x → y ≠ rest → local? L' y = local? L y) → Ends P H cx ag K σ a (pc + 1 + skip) L' Q) :
    Ends P H cx ag K σ a pc L Q := by
  have run (E : Env M) (hE : In P cx ag K E) : ∃ b L', lookForFirst E L x rest xs t σ = .ok (b, L') σ ∧ match place key k (M.elems σ r) with
      | some i => b = true ∧ ∃ v, (M.elems σ r)[i]? = some v ∧ L' = setLocal (setLocal L x v) rest (.rest [])
      | none => b = false ∧ L' = setLocal (match M.elems σ r with | [] => L | _ :: _ => setFound L x (M.elems σ r).getLast?) rest (.rest []) := by
    have sought := (seekFirst_firstAt (E := E) ht (hb E hE) hk hx (M.elems σ r) 0 _ L (.inl rfl) (firstAt_place (M.elems σ r) 0 hkeys)).1
    have start : lookForFirst E L x rest xs t σ = withLeft rest (.rest []) (seekFirst E t x (M.elems σ r) L σ) := by
      show goToFirst E L t x rest (elementsOf (Machine.eval E L xs σ)) = _
      rw [hl E hE]; rfl
    rw [start, sought]
    cases hp : place key k (M.elems σ r) with
    | none => exact ⟨false, _, rfl, rfl, rfl⟩
    | some i =>
      obtain ⟨v, hv⟩ : ∃ v, (M.elems σ r)[i]? = some v := ⟨_, List.getElem?_eq_getElem (place_lt hp)⟩
      refine ⟨true, _, rfl, rfl, v, hv, ?_⟩
      show setLocal (setFound L x (M.elems σ r)[0 + i - 0]?) rest _ = _
      rw [Nat.zero_add, Nat.sub_zero, hv]; rfl
  intro dst a' pc' L' dst' below hK
  obtain ⟨b, L₁, hs, hr⟩ := run ⟨P, .alg a' pc' L' dst' :: below, cx, ag⟩ ⟨rfl, rfl, rfl, hK⟩
  have step := goes_first (H := H) (dst := dst) hf hs
  cases hp : place key k (M.elems σ r) with
  | none =>
    rw [hp] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have next := nothing hp (setLocal (match M.elems σ r with | [] => L | _ :: _ => setFound L x (M.elems σ r).getLast?) rest (.rest [])) (by
      rw [size_setLocal]; cases M.elems σ r with
      | nil => rfl
      | cons v vs => show (setFound L x _).size = _; cases (v :: vs).getLast? <;> first | rfl | exact size_setLocal ..) (fun y ne ne' => by
        rw [local?_apart _ fun e => ne' e.symm]
        cases M.elems σ r with
        | nil => rfl
        | cons v vs => show local? (setFound L x _) y = _; cases (v :: vs).getLast? <;> first | rfl | exact local?_apart _ fun e => ne e.symm) dst a' pc' L' dst' below hK
    obtain ⟨j, w, σ', hj, hq⟩ := next
    exact ⟨1 + j, w, σ', step.trans hj, hq⟩
  | some i =>
    rw [hp] at hr
    obtain ⟨rfl, v, hv, rfl⟩ := hr
    obtain ⟨j, w, σ', hj, hq⟩ := found i v hp hv dst a' pc' L' dst' below hK
    exact ⟨1 + j, w, σ', step.trans hj, hq⟩

end EcmaEngine.ShortcutCorrect

namespace Facts.Entries

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect EcmaEngine.ShortcutCorrect.Properties
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_record evalAll_two evalAll_cons eval_var test_is test_not)

variable {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ σ₁ τ : M.Store} {K : List (Frame M.toSorts) → Prop}

/-- The algorithms of a Map. -/
def mapping : List AlgId := [n%"%Map.prototype.get%", n%"%Map.prototype.has%", n%"%Map.prototype.set%", n%"%Map.prototype.delete%", n%"RequireInternalSlot", n%"CanonicalizeKeyedCollectionKey"]

/-- A program has them as ES2026 has them. -/
def HasMapping (P : Machine.Program) : Prop := ∀ a ∈ mapping, P.def? a = (Es2026.def? a).map Def.plain

theorem HasMapping.fetch (has : HasMapping P) {a : AlgId} (ha : a ∈ mapping) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has a ha) pc

/-- The key that a Map looks for (§24.5.1): +0 for -0, and every other value as it is. -/
def canonical (k : LanguageValue M.toSorts) : LanguageValue M.toSorts := match isSame k.val (.num M.numNegZero) with
  | true => .num (M.numOf (.int 0))
  | false => k

theorem canonical_str (s : M.Str) : canonical (M := M) (.str s) = .str s := rfl

/-- ~empty~, the key and the value of an entry that was deleted. -/
def empty : Value M := .enum n%"empty"

/-- An entry of a Map: where its Record is, and its key and its value, or none after it was deleted. -/
structure Entry (M : Model) where
  at_ : Ref
  pair : Option (LanguageValue M.toSorts × LanguageValue M.toSorts)

def Entry.key (e : Entry M) : Value M := match e.pair with
  | some (k, _) => k.val
  | none => empty

def Entry.value (e : Entry M) : Value M := match e.pair with
  | some (_, v) => v.val
  | none => empty

/-- A Map with these entries, in the order in which they were made. `data` is its [[MapData]]. -/
structure IsMap (σ : M.Store) (m data : Ref) (es : List (Entry M)) : Prop where
  slot : M.field σ m n%"MapData" = .list data
  elems : M.elems σ data = es.map fun e => .record e.at_
  key : ∀ e ∈ es, M.field σ e.at_ n%"Key" = e.key
  value : ∀ e ∈ es, M.field σ e.at_ n%"Value" = e.value
  /-- Each entry has a Record of its own. -/
  apart : (es.map (·.at_)).Nodup

variable {m data : Ref} {es : List (Entry M)}

/-- The position of the entry with a key. -/
def find (k : LanguageValue M.toSorts) : List (Entry M) → Option Nat
  | [] => none
  | e :: es => match same e.key k.val with
    | true => some 0
    | false => (find k es).map (· + 1)

theorem same_empty (k : Value M) : same empty k = false := rfl

/-- What is at that position is an entry that wasn't deleted, and its key is the same one. -/
theorem find_spec {k : LanguageValue M.toSorts} : ∀ {es : List (Entry M)} {i : Nat}, find k es = some i → ∃ e k' v, es[i]? = some e ∧ e.pair = some (k', v) ∧ same k'.val k.val = true
  | e :: es, i, h => by
    unfold find at h
    split at h
    · next hs =>
      cases h
      unfold Entry.key at hs
      split at hs
      · next k' v hp => exact ⟨e, k', v, rfl, hp, hs⟩
      · cases hs
    · cases hf : find k es with
      | none => rw [hf] at h; cases h
      | some j => rw [hf] at h; cases h; exact find_spec (es := es) hf

theorem place_entries {σ : M.Store} {k : LanguageValue M.toSorts} : ∀ {es : List (Entry M)}, (∀ e ∈ es, M.field σ e.at_ n%"Key" = e.key) →
    place (fun v => match v with | .record r => M.field σ r n%"Key" | v => v) k.val (es.map fun e => .record e.at_) = find k es
  | [], _ => rfl
  | e :: es, h => by
    show (match same (M.field σ e.at_ n%"Key") k.val with | true => _ | false => _) = _
    rw [h e (.head _), place_entries fun e he => h e (.tail _ he)]; rfl

theorem value_key (v : LanguageValue M.toSorts) : v.val.isKey = true := by
  have := v.isLanguageValue
  cases hv : v.val <;> first | rfl | (rw [hv] at this; cases this)

theorem value_fits (v : LanguageValue M.toSorts) {f : Option Name} {e : Exp} {b : Bool} : ByKey.fits ⟨f, e, b⟩ v.val = true := by
  have := v.isLanguageValue
  unfold ByKey.fits
  cases hv : v.val <;> first | (cases b <;> rfl) | (rw [hv] at this; cases this)

theorem Entry.key_there (e : Entry M) : e.key ≠ .absent := by
  unfold Entry.key
  split
  · exact value_there _
  · exact nofun

/-- Where a field is, something is. -/
theorem kind_of_field {r : Ref} {f : Name} (h : M.field σ r f ≠ .absent) : M.kind σ r ≠ none := fun e => there_of_field h (M.laws.contents_none σ r e)

theorem IsMap.keyed (h : IsMap σ m data es) : ∀ v ∈ M.elems σ data, keyIn (M.field σ) (some n%"Key") v = some (match v with | .record r => M.field σ r n%"Key" | v => v) := by
  rw [h.elems]
  intro v hv
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
  show there (M.field σ e.at_ n%"Key") = some (M.field σ e.at_ n%"Key")
  exact there_iff.2 ⟨rfl, by rw [h.key e he]; exact e.key_there⟩

/-- A value of the language as a normal completion. -/
theorem completion_value {E : Env M} {L : Locals M} {e : Exp} (v : LanguageValue M.toSorts) (h : eval E L e σ = .ok v.val σ) : eval E L (.asCompletion e) σ = .ok (.normal v.val) σ := by
  show toCompletion (eval E L e σ) = _
  rw [h]
  have := v.isLanguageValue
  cases hv : v.val <;> first | rfl | (rw [hv] at this; cases this)

section
variable (has : HasMapping P)
include has

/-- §10.1.14 -/
theorem requires {o : Ref} {f : Name} (h : M.field σ o f ≠ .absent) : EndsIn P H cx ag σ n%"RequireInternalSlot" [.obj o, .enum f] fun v σ' => v = .normal (.enum n%"unused") ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"RequireInternalSlot") (by decide)
  refine ⟨_, has n%"RequireInternalSlot" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => rfl) (.no (at_ 2) (fun E _ => test_not (b := true) (test_pred (vs := [.obj o, .enum f]) rfl ?_)) (.ret (at_ 4) (fun E _ => rfl) ⟨rfl, rfl⟩))⟩
  show Except.ok (isThere (M.field σ o f)) = _
  cases hf : M.field σ o f <;> first | rfl | exact absurd hf h

/-- §24.5.1 -/
theorem canonicalizes (k : LanguageValue M.toSorts) : EndsIn P H cx ag σ n%"CanonicalizeKeyedCollectionKey" [k.val] fun v σ' => v = (canonical k).val ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"CanonicalizeKeyedCollectionKey") (by decide)
  refine ⟨_, has n%"CanonicalizeKeyedCollectionKey" (by decide), rfl, rfl, .branch (at_ 0) (b := isSame k.val (.num M.numNegZero)) (fun E _ => test_is (eval_var rfl (value_there k)) rfl) (fun h => ?_) fun h => ?_⟩
  · exact .ret (at_ 1) (fun E _ => rfl) ⟨by unfold canonical; rw [h]; rfl, rfl⟩
  · exact .ret (at_ 2) (fun E _ => eval_var rfl (value_there k)) ⟨by unfold canonical; rw [h]; rfl, rfl⟩

/-- What `get` returns: the value of the entry with this key, or *undefined*. -/
def valueAt (k : LanguageValue M.toSorts) (es : List (Entry M)) : Value M := match (find k es).bind (es[·]?) with
  | some e => e.value
  | none => .undefined

/-- spec 025 FR5 (§24.1.3.6): **`map.get(k)` returns the value that the Map has for `k`, or *undefined***, for any entries and every value `k`. Nothing in the store changes. -/
theorem get_gives (is : IsMap σ m data es) {new : Value M} (k : LanguageValue M.toSorts) :
    EndsIn P H cx ag σ n%"%Map.prototype.get%" [.obj m, new, k.val] fun v σ' => v = .normal (valueAt (canonical k) es) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"%Map.prototype.get%") (by decide)
  refine ⟨_, has n%"%Map.prototype.get%" (by decide), rfl, rfl, .eval (at_ 0) (v := .obj m) (fun E _ => rfl) (.gives (at_ 1) (vs := [.obj m, .enum n%"MapData"]) (fun E _ => rfl)
    (requires has (by rw [is.slot]; exact nofun)) fun v σ₁ ⟨e, s⟩ => ?_)⟩
  subst e; replace s := s.symm; subst s
  refine .unwrap (at_ 2) rfl (.gives (at_ 3) (vs := [k.val]) (fun E _ => args_var rfl rfl) (canonicalizes has k) fun v σ₂ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  refine .search (key := fun v => match v with | .record r => M.field σ r n%"Key" | v => v) (r := data) (k := (canonical k).val) (at_ 4) rfl (by simp only [size_setLocal]; exact Nat.le_of_ble_eq_true rfl)
    (fun E _ => eval_slot rfl is.slot nofun) (fun E _ => eval_var rfl (value_there _)) (value_fits _) is.keyed (fun i v hp hv => ?_) fun hp L' hs hL => ?_
  · rw [is.elems] at hp hv
    rw [place_entries is.key] at hp
    obtain ⟨e, k', w, he, pair, _⟩ := find_spec hp
    obtain rfl : v = .record e.at_ := by rw [List.getElem?_map, he] at hv; exact (Option.some.inj hv).symm
    have mem := List.mem_of_getElem? he
    have hw : e.value = w.val := by unfold Entry.value; rw [pair]
    refine .ret (at_ 5) (fun E _ => completion_value w (eval_field (eval_var (v := .record e.at_) rfl nofun) ((is.value e mem).trans hw) (value_there w))) ⟨?_, rfl⟩
    unfold valueAt; rw [hp]; show _ = Ecma.Val.normal (match es[i]? with | some e => e.value | none => _); rw [he]; exact congrArg _ hw.symm
  · rw [is.elems, place_entries is.key] at hp
    exact .ret (at_ 6) (fun E _ => rfl) ⟨by unfold valueAt; rw [hp]; rfl, rfl⟩

/-- spec 025 FR5 (§24.1.3.7): **`map.has(k)` returns whether the Map has an entry for `k`.** -/
theorem has_gives (is : IsMap σ m data es) {new : Value M} (k : LanguageValue M.toSorts) :
    EndsIn P H cx ag σ n%"%Map.prototype.has%" [.obj m, new, k.val] fun v σ' => v = .normal (.bool (find (canonical k) es).isSome) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"%Map.prototype.has%") (by decide)
  refine ⟨_, has n%"%Map.prototype.has%" (by decide), rfl, rfl, .eval (at_ 0) (v := .obj m) (fun E _ => rfl) (.gives (at_ 1) (vs := [.obj m, .enum n%"MapData"]) (fun E _ => rfl)
    (requires has (by rw [is.slot]; exact nofun)) fun v σ₁ ⟨e, s⟩ => ?_)⟩
  subst e; replace s := s.symm; subst s
  refine .unwrap (at_ 2) rfl (.gives (at_ 3) (vs := [k.val]) (fun E _ => args_var rfl rfl) (canonicalizes has k) fun v σ₂ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  refine .search (key := fun v => match v with | .record r => M.field σ r n%"Key" | v => v) (r := data) (k := (canonical k).val) (at_ 4) rfl (by simp only [size_setLocal]; exact Nat.le_of_ble_eq_true rfl)
    (fun E _ => eval_slot rfl is.slot nofun) (fun E _ => eval_var rfl (value_there _)) (value_fits _) is.keyed (fun i v hp hv => ?_) fun hp L' hs hL => ?_
  · rw [is.elems, place_entries is.key] at hp
    exact .ret (at_ 5) (fun E _ => rfl) ⟨by rw [hp]; rfl, rfl⟩
  · rw [is.elems, place_entries is.key] at hp
    exact .ret (at_ 6) (fun E _ => rfl) ⟨by rw [hp]; rfl, rfl⟩

/-- What `map.set(k, v)` leaves: the entry with this key has the value, or there is a new one behind the others, whose Record `r` is new. -/
def Put (σ : M.Store) (data : Ref) (es : List (Entry M)) (k v : LanguageValue M.toSorts) (σ' : M.Store) : Prop := match (find k es).bind (es[·]?) with
  | some e => Wrote [.field e.at_ n%"Value" v.val] σ σ'
  | none => ∃ r, M.contents σ r = .none M.toSorts ∧ M.contents σ' r = { Contents.none M.toSorts with kind := some n%"Record", fields := [(n%"Key", k.val), (n%"Value", v.val)] } ∧ Wrote [.push data (.record r)] σ σ'

/-- spec 025 FR5 (§24.1.3.9): **`map.set(k, v)` changes the value of the entry for `k`, or adds one at the end**, for any entries and every two values, and returns the Map. Everything else is as it was. -/
theorem set_gives (is : IsMap σ m data es) (there : M.kind σ data ≠ none) {new : Value M} (k v : LanguageValue M.toSorts) :
    EndsIn P H cx ag σ n%"%Map.prototype.set%" [.obj m, new, k.val, v.val] fun x σ' => x = .normal (.obj m) ∧ Put σ data es (canonical k) v σ' := by
  have at_ := has.fetch (a := n%"%Map.prototype.set%") (by decide)
  refine ⟨_, has n%"%Map.prototype.set%" (by decide), rfl, rfl, .eval (at_ 0) (v := .obj m) (fun E _ => rfl) (.gives (at_ 1) (vs := [.obj m, .enum n%"MapData"]) (fun E _ => rfl)
    (requires has (by rw [is.slot]; exact nofun)) fun v σ₁ ⟨e, s⟩ => ?_)⟩
  subst e; replace s := s.symm; subst s
  refine .unwrap (at_ 2) rfl (.gives (at_ 3) (vs := [k.val]) (fun E _ => args_var rfl rfl) (canonicalizes has k) fun v σ₂ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  refine .search (key := fun v => match v with | .record r => M.field σ r n%"Key" | v => v) (r := data) (k := (canonical k).val) (at_ 4) rfl (by simp only [size_setLocal]; exact Nat.le_of_ble_eq_true rfl)
    (fun E _ => eval_slot rfl is.slot nofun) (fun E _ => eval_var rfl (value_there _)) (value_fits _) is.keyed (fun i w hp hv => ?_) fun hp L' hs hL => ?_
  · rw [is.elems] at hp hv
    rw [place_entries is.key] at hp
    obtain ⟨e, k', w', he, pair, _⟩ := find_spec hp
    obtain rfl : w = .record e.at_ := by rw [List.getElem?_map, he] at hv; exact (Option.some.inj hv).symm
    refine .put (at_ 5) (r := e.at_) (v := v.val) (fun E _ => evalAll_two (eval_var rfl nofun) (eval_var rfl (value_there v))) (.ret (at_ 6) (fun E _ => rfl) ⟨rfl, ?_⟩)
    unfold Put; rw [hp]; show match es[i]? with | some e => _ | none => _; rw [he]
    have mem := List.mem_of_getElem? he
    have here : M.kind σ e.at_ ≠ none := kind_of_field (f := n%"Key") (by rw [is.key e mem]; exact e.key_there)
    exact .one .none (.field ..) here
  · rw [is.elems, place_entries is.key] at hp
    have h2 : local? L' 2 = (canonical k).val := (hL 2 (by decide) (by decide)).trans rfl
    have h3 : local? L' 3 = v.val := (hL 3 (by decide) (by decide)).trans rfl
    have h4 : local? L' 4 = .obj m := (hL 4 (by decide) (by decide)).trans rfl
    have hs : L'.size = 7 := hs.trans (by simp only [size_setLocal]; rfl)
    refine .eval (at_ 7) (fun E _ => eval_record (vs := [(canonical k).val, v.val]) rfl (evalAll_two (eval_var h2 (value_there _)) (eval_var h3 (value_there v)))) ?_
    show Ends P H cx ag anywhere (M.alloc σ n%"Record" [(n%"Key", (canonical k).val), (n%"Value", v.val)]).2 n%"%Map.prototype.set%" 8
      (setLocal L' 5 (.record (M.alloc σ n%"Record" [(n%"Key", (canonical k).val), (n%"Value", v.val)]).1)) _
    have new := M.laws.alloc_new σ n%"Record" [(n%"Key", (canonical k).val), (n%"Value", v.val)]
    have made := (M.laws.alloc_contents σ n%"Record" [(n%"Key", (canonical k).val), (n%"Value", v.val)] _).trans (ite_eq_left rfl)
    have adds : Adds σ (M.alloc σ n%"Record" [(n%"Key", (canonical k).val), (n%"Value", v.val)]).2 := .record .none _ _
    have ne : data ≠ (M.alloc σ n%"Record" [(n%"Key", (canonical k).val), (n%"Value", v.val)]).1 := by
      intro e; rw [← e] at new; exact there (congrArg Contents.kind new)
    have here : There σ m := there_of_field (f := n%"MapData") (by rw [is.slot]; exact nofun)
    generalize (M.alloc σ n%"Record" [(n%"Key", (canonical k).val), (n%"Value", v.val)]).1 = r at new made ne ⊢
    generalize (M.alloc σ n%"Record" [(n%"Key", (canonical k).val), (n%"Value", v.val)]).2 = σ₃ at made adds ⊢
    have h5 : local? (setLocal L' 5 (.record r)) 5 = .record r := local?_same _ (by rw [hs]; decide)
    have h4' : local? (setLocal L' 5 (.record r)) 4 = .obj m := (local?_apart _ (by decide)).trans h4
    have list (E : Env M) : evalArgs E (setLocal L' 5 (.record r)) [.field (.var 4) n%"MapData"] σ₃ = .ok [.list data] σ₃ := by
      show andThen (fun σ => .ok [] σ) (eval E _ (.field (.var 4) n%"MapData") σ₃) = _
      rw [eval_slot (eval_var h4' nofun) ((kept_field adds.keeps here _).trans is.slot) nofun]; rfl
    refine .act (at_ 8) (vs := [.record r, .list data]) (fun E _ => args_var h5 (list E)) (fun E _ => rfl) (.ret (at_ 9) (σ' := Write.to σ₃ (.push data (.record r))) (v := .normal (.obj m)) (fun E _ => ?_) ⟨rfl, ?_⟩)
    · show toCompletion (readLocal (local? _ 4) _) = _
      rw [h4']; rfl
    · unfold Put; rw [hp]
      refine ⟨r, new, ?_, .one adds (.push ..) there⟩
      have grown : M.kind σ₃ data ≠ none := by rw [kept_kind adds.keeps (there_of_kind there)]; exact there
      rw [show M.contents (Write.to σ₃ (.push data (.record r))) r = _ from (Write.contents (.push data (.record r)) grown r).trans (ite_eq_right ne.symm), made, present_value, present_value]; rfl

/-- What `map.delete(k)` leaves: the entry with this key, if there is one, has ~empty~ for its key and its value. -/
def Deleted (σ : M.Store) (es : List (Entry M)) (k : LanguageValue M.toSorts) (σ' : M.Store) : Prop := match (find k es).bind (es[·]?) with
  | some e => Wrote [.field e.at_ n%"Key" empty, .field e.at_ n%"Value" empty] σ σ'
  | none => σ' = σ

/-- spec 025 FR5 (§24.1.3.3): **`map.delete(k)` takes the entry for `k` out**, and returns whether there was one. -/
theorem delete_gives (is : IsMap σ m data es) {new : Value M} (k : LanguageValue M.toSorts) :
    EndsIn P H cx ag σ n%"%Map.prototype.delete%" [.obj m, new, k.val] fun v σ' => v = .normal (.bool (find (canonical k) es).isSome) ∧ Deleted σ es (canonical k) σ' := by
  have at_ := has.fetch (a := n%"%Map.prototype.delete%") (by decide)
  refine ⟨_, has n%"%Map.prototype.delete%" (by decide), rfl, rfl, .eval (at_ 0) (v := .obj m) (fun E _ => rfl) (.gives (at_ 1) (vs := [.obj m, .enum n%"MapData"]) (fun E _ => rfl)
    (requires has (by rw [is.slot]; exact nofun)) fun v σ₁ ⟨e, s⟩ => ?_)⟩
  subst e; replace s := s.symm; subst s
  refine .unwrap (at_ 2) rfl (.gives (at_ 3) (vs := [k.val]) (fun E _ => args_var rfl rfl) (canonicalizes has k) fun v σ₂ ⟨e, s⟩ => ?_)
  subst e; replace s := s.symm; subst s
  refine .search (key := fun v => match v with | .record r => M.field σ r n%"Key" | v => v) (r := data) (k := (canonical k).val) (at_ 4) rfl (by simp only [size_setLocal]; exact Nat.le_of_ble_eq_true rfl)
    (fun E _ => eval_slot rfl is.slot nofun) (fun E _ => eval_var rfl (value_there _)) (value_fits _) is.keyed (fun i w hp hv => ?_) fun hp L' hs hL => ?_
  · rw [is.elems] at hp hv
    rw [place_entries is.key] at hp
    obtain ⟨e, k', w', he, pair, _⟩ := find_spec hp
    obtain rfl : w = .record e.at_ := by rw [List.getElem?_map, he] at hv; exact (Option.some.inj hv).symm
    refine .put (at_ 5) (r := e.at_) (v := empty) (fun E _ => rfl) (.put (at_ 6) (r := e.at_) (v := empty) (fun E _ => rfl) (.ret (at_ 7) (fun E _ => rfl) ⟨by rw [hp]; rfl, ?_⟩))
    unfold Deleted; rw [hp]; show match es[i]? with | some e => _ | none => _; rw [he]
    have mem := List.mem_of_getElem? he
    have here : M.kind σ e.at_ ≠ none := kind_of_field (f := n%"Key") (by rw [is.key e mem]; exact e.key_there)
    exact .more .none (.one .none (.field ..) (by rw [(Write.field e.at_ n%"Key" empty).kind here]; exact here)) here
  · rw [is.elems, place_entries is.key] at hp
    exact .ret (at_ 8) (fun E _ => rfl) ⟨by rw [hp]; rfl, by unfold Deleted; rw [hp]; rfl⟩

end

/-! ## One call after the other -/

/-- The cells of a Map that are in the store: itself, its List and its entries. -/
structure Lives (σ : M.Store) (m data : Ref) (es : List (Entry M)) : Prop extends IsMap σ m data es where
  /-- The Map itself is no Record of an entry, and no List. -/
  self : ∀ e ∈ es, e.at_ ≠ m
  other : m ≠ data
  /-- The List is a List, and the entries are Records. -/
  list : M.kind σ data = some n%"List"
  records : ∀ e ∈ es, M.kind σ e.at_ = some n%"Record"

theorem Lives.data_ne (h : Lives σ m data es) : ∀ e ∈ es, e.at_ ≠ data := fun e he hd => by
  have := h.records e he
  rw [hd, h.list] at this; cases this

theorem Lives.keeps (h : Lives σ m data es) (hk : Keeps σ τ) : Lives τ m data es := by
  have here : There σ m := there_of_field (f := n%"MapData") (by rw [h.slot]; exact nofun)
  have list : There σ data := there_of_kind (by rw [h.list]; exact nofun)
  have at_ (e : Entry M) (he : e ∈ es) : There σ e.at_ := there_of_kind (by rw [h.records e he]; exact nofun)
  exact { slot := (kept_field hk here _).trans h.slot, elems := (congrArg Contents.elems (hk data list)).trans h.elems, key := fun e he => (kept_field hk (at_ e he) _).trans (h.key e he),
          value := fun e he => (kept_field hk (at_ e he) _).trans (h.value e he), apart := h.apart, self := h.self, other := h.other, list := (kept_kind hk list).trans h.list,
          records := fun e he => (kept_kind hk (at_ e he)).trans (h.records e he) }

/-- The entries after `set`. `r` is where the new Record is, if there is one. -/
def putIn (k v : LanguageValue M.toSorts) (r : Ref) : List (Entry M) → List (Entry M)
  | [] => [⟨r, some (k, v)⟩]
  | e :: es => match same e.key k.val with
    | true => ⟨e.at_, e.pair.map fun p => (p.1, v)⟩ :: es
    | false => e :: putIn k v r es

/-- The entries after `delete`. -/
def takeOut (k : LanguageValue M.toSorts) : List (Entry M) → List (Entry M)
  | [] => []
  | e :: es => match same e.key k.val with
    | true => ⟨e.at_, none⟩ :: es
    | false => e :: takeOut k es

/-- A key is found where the entries have it, and the value that it has then is the one that was given. -/
theorem valueAt_cons (k : LanguageValue M.toSorts) (e : Entry M) (es : List (Entry M)) : valueAt k (e :: es) = match same e.key k.val with | true => e.value | false => valueAt k es := by
  unfold valueAt
  rw [show find k (e :: es) = (match same e.key k.val with | true => some 0 | false => (find k es).map (· + 1)) from rfl]
  cases same e.key k.val with
  | true => rfl
  | false => cases find k es with
    | none => rfl
    | some i => rfl

theorem same_refl (v : LanguageValue M.toSorts) : same v.val v.val = true := by
  have := v.isLanguageValue
  unfold same
  cases hv : v.val with
  | str s => exact (M.laws.strIs_iff s s).2 rfl
  | num x => exact (M.laws.numIs_iff x x).2 rfl
  | big x => exact (M.laws.bigIs_iff x x).2 rfl
  | bool b => cases b <;> rfl
  | sym r => exact Nat.beq_refl r
  | obj r => exact Nat.beq_refl r
  | undefined => rfl
  | null => rfl
  | _ => rw [hv] at this; cases this

/-- Two values that are the same as a third one are the same. -/
theorem same_trans {u v w : Value M} (h : same u v = true) (h' : same w v = true) : same u w = true := by
  unfold same at *
  cases u <;> cases v <;> first | (cases h; done) | skip
  all_goals cases w <;> first | (cases h'; done) | skip
  all_goals first
    | rfl
    | (rename_i a b c; cases a <;> cases b <;> cases c <;> first | rfl | (cases h; done) | (cases h'; done))
    | exact (M.laws.strIs_iff _ _).2 (((M.laws.strIs_iff _ _).1 h).trans ((M.laws.strIs_iff _ _).1 h').symm)
    | exact (M.laws.numIs_iff _ _).2 (((M.laws.numIs_iff _ _).1 h).trans ((M.laws.numIs_iff _ _).1 h').symm)
    | exact (M.laws.bigIs_iff _ _).2 (((M.laws.bigIs_iff _ _).1 h).trans ((M.laws.bigIs_iff _ _).1 h').symm)
    | (rw [Nat.eq_of_beq_eq_true h, Nat.eq_of_beq_eq_true h']; exact Nat.beq_refl _)

theorem same_symm {k v : LanguageValue M.toSorts} (h : same k.val v.val = true) : same v.val k.val = true := same_trans (same_refl v) h

/-- **After `set(k, v)`, `get(k)` gives `v`.** -/
theorem valueAt_putIn (k v : LanguageValue M.toSorts) (r : Ref) : ∀ es : List (Entry M), valueAt k (putIn k v r es) = v.val
  | [] => by
    show valueAt k [⟨r, some (k, v)⟩] = _
    rw [valueAt_cons, show Entry.key (M := M) ⟨r, some (k, v)⟩ = k.val from rfl, same_refl]; rfl
  | e :: es => by
    unfold putIn
    cases h : same e.key k.val with
    | true =>
      obtain ⟨at_, pair⟩ := e
      cases pair with
      | none => cases h
      | some p => rw [valueAt_cons]; show (match same p.1.val k.val with | true => _ | false => _) = _; rw [show same p.1.val k.val = true from h]; rfl
    | false => rw [valueAt_cons, h]; exact valueAt_putIn k v r es

/-- **After `set(k, v)`, `get` of another key gives what it gave before.** -/
theorem valueAt_putIn_apart {k k' : LanguageValue M.toSorts} (v : LanguageValue M.toSorts) (r : Ref) (ne : same k.val k'.val = false) : ∀ es : List (Entry M), valueAt k' (putIn k v r es) = valueAt k' es
  | [] => by
    show valueAt k' [⟨r, some (k, v)⟩] = _
    rw [valueAt_cons, show Entry.key (M := M) ⟨r, some (k, v)⟩ = k.val from rfl, ne]
  | e :: es => by
    unfold putIn
    cases h : same e.key k.val with
    | true =>
      obtain ⟨at_, pair⟩ := e
      cases pair with
      | none => cases h
      | some p =>
        have no : same p.1.val k'.val = false := by
          cases h' : same p.1.val k'.val with
          | false => rfl
          | true => rw [same_trans (same_symm h) (same_symm h')] at ne; cases ne
        rw [valueAt_cons, valueAt_cons]
        show (match same p.1.val k'.val with | true => _ | false => _) = (match same p.1.val k'.val with | true => _ | false => _)
        rw [no]
    | false => rw [valueAt_cons, valueAt_cons, valueAt_putIn_apart v r ne es]

theorem putIn_none {k : LanguageValue M.toSorts} (v : LanguageValue M.toSorts) (r : Ref) : ∀ {es : List (Entry M)}, find k es = none → putIn k v r es = es ++ [⟨r, some (k, v)⟩]
  | [], _ => rfl
  | e :: es, h => by
    unfold find at h
    unfold putIn
    cases hs : same e.key k.val with
    | true => rw [hs] at h; cases h
    | false =>
      rw [hs] at h
      cases hf : find k es with
      | none => show e :: putIn k v r es = _; rw [putIn_none v r hf]; rfl
      | some i => rw [hf] at h; cases h

/-- An entry with another value, and every other one as it is. -/
theorem putIn_some {k : LanguageValue M.toSorts} (v : LanguageValue M.toSorts) (r : Ref) : ∀ {es : List (Entry M)} {i : Nat}, find k es = some i →
    ∃ e k' w, es[i]? = some e ∧ e.pair = some (k', w) ∧ (∀ x ∈ putIn k v r es, x = ⟨e.at_, some (k', v)⟩ ∨ (x ∈ es ∧ ((es.map (·.at_)).Nodup → x.at_ ≠ e.at_))) ∧ (putIn k v r es).map (·.at_) = es.map (·.at_)
  | e :: es, i, h => by
    unfold find at h
    unfold putIn
    cases hs : same e.key k.val with
    | true =>
      rw [hs] at h; cases h
      obtain ⟨a, pair⟩ := e
      cases pair with
      | none => cases hs
      | some p =>
        refine ⟨_, p.1, p.2, rfl, rfl, fun x hx => ?_, rfl⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact .inl rfl
        · refine .inr ⟨.tail _ hx, fun nodup e => ?_⟩
          rw [List.map_cons, List.nodup_cons] at nodup
          exact nodup.1 (List.mem_map.2 ⟨x, hx, e⟩)
    | false =>
      rw [hs] at h
      cases hf : find k es with
      | none => rw [hf] at h; cases h
      | some j =>
        rw [hf] at h; cases h
        obtain ⟨e', k', w, he, pair, each, ats⟩ := putIn_some v r hf
        refine ⟨e', k', w, he, pair, fun x hx => ?_, by show e.at_ :: _ = _; rw [ats]; rfl⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · refine .inr ⟨.head _, fun nodup e => ?_⟩
          rw [List.map_cons, List.nodup_cons] at nodup
          exact nodup.1 (by rw [e]; exact List.mem_map.2 ⟨e', List.mem_of_getElem? he, rfl⟩)
        · rcases each x hx with h | ⟨h, apart⟩
          · exact .inl h
          · exact .inr ⟨.tail _ h, fun nodup => apart (List.nodup_cons.1 nodup).2⟩

theorem Lives.at_lives (h : Lives σ m data es) {e : Entry M} (he : e ∈ es) : There σ e.at_ := there_of_kind (by rw [h.records e he]; exact nofun)

/-- spec 025 FR5: **after `set(k, v)` the Map has the entries `putIn k v`**, so the next call is one on a Map with known entries again. -/
theorem Put.lives {k v : LanguageValue M.toSorts} (h : Lives σ m data es) (put : Put σ data es k v τ) : ∃ r, Lives τ m data (putIn k v r es) := by
  unfold Put at put
  have here : There σ m := there_of_field (f := n%"MapData") (by rw [h.slot]; exact nofun)
  have list : There σ data := there_of_kind (by rw [h.list]; exact nofun)
  cases hf : find k es with
  | none =>
    rw [hf] at put
    obtain ⟨r, new, made, wrote⟩ := put
    have ne {s : Ref} (hs : There σ s) : s ≠ r := fun e => by rw [e] at hs; exact hs new
    have some_ : M.kind σ data ≠ none := by rw [h.list]; exact nofun
    have after {s : Ref} (hs : There σ s) (ne : s ≠ data) : M.contents τ s = M.contents σ s := (wrote.contents some_ hs).trans (ite_eq_right ne)
    have grown : M.contents τ data = { M.contents σ data with elems := M.elems σ data ++ [.record r] } := (wrote.contents some_ list).trans (ite_eq_left rfl)
    have field {s : Ref} (hs : There σ s) (ne : s ≠ data) (f : Name) : M.field τ s f = M.field σ s f := by rw [M.laws.fields_eq, M.laws.fields_eq]; exact congrArg (fun c => (find? f (Contents.fields c)).getD .absent) (after hs ne)
    have made_field (f : Name) : M.field τ r f = (find? f [(n%"Key", k.val), (n%"Value", v.val)]).getD .absent := by rw [M.laws.fields_eq]; exact congrArg (fun c => (find? f (Contents.fields c)).getD .absent) made
    refine ⟨r, ?_⟩
    rw [putIn_none v r hf]
    have each {Q : Entry M → Prop} (old : ∀ e ∈ es, Q e) (last : Q ⟨r, some (k, v)⟩) : ∀ e ∈ es ++ [⟨r, some (k, v)⟩], Q e := fun e he => (List.mem_append.1 he).elim (old e) fun he => by cases List.mem_singleton.1 he; exact last
    exact {
      slot := (field here h.other _).trans h.slot
      elems := by rw [show M.elems τ data = _ from congrArg Contents.elems grown]; show M.elems σ data ++ _ = _; rw [h.elems, List.map_append]; rfl
      key := each (fun e he => (field (h.at_lives he) (h.data_ne e he) _).trans (h.key e he)) (made_field _)
      value := each (fun e he => (field (h.at_lives he) (h.data_ne e he) _).trans (h.value e he)) (made_field _)
      apart := by
        rw [List.map_append]
        refine List.nodup_append.2 ⟨h.apart, by simp, fun a ha b hb => ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
        cases List.mem_singleton.1 hb
        exact ne (h.at_lives he)
      self := each h.self (ne here).symm
      other := h.other
      list := (congrArg Contents.kind grown).trans h.list
      records := each (fun e he => (congrArg Contents.kind (after (h.at_lives he) (h.data_ne e he))).trans (h.records e he)) (congrArg Contents.kind made) }
  | some i =>
    obtain ⟨e, k', w, he, pair, each, ats⟩ := putIn_some v (0 : Ref) hf
    rw [hf] at put
    replace put : Wrote [.field e.at_ n%"Value" v.val] σ τ := by
      have : (match es[i]? with | some e => Wrote [.field e.at_ n%"Value" v.val] σ τ | none => _) := put
      rw [he] at this; exact this
    have mem := List.mem_of_getElem? he
    have some_ : M.kind σ e.at_ ≠ none := by rw [h.records e mem]; exact nofun
    have field {s : Ref} (hs : There σ s) (f : Name) := put.field_put some_ hs f
    have kind {s : Ref} (hs : There σ s) : M.kind τ s = M.kind σ s := by
      have := congrArg Contents.kind (put.contents some_ hs)
      exact this.trans (by split <;> rfl)
    refine ⟨0, ?_⟩
    have at_' {x : Entry M} (hx : x ∈ putIn k v 0 es) : x.at_ ∈ es.map (·.at_) := by rw [← ats]; exact List.mem_map.2 ⟨x, hx, rfl⟩
    have of_at {x : Entry M} {Q : Ref → Prop} (old : ∀ e ∈ es, Q e.at_) (hx : x ∈ putIn k v 0 es) : Q x.at_ := by
      obtain ⟨e', he', eq⟩ := List.mem_map.1 (at_' hx)
      rw [← eq]; exact old e' he'
    exact {
      slot := (field here _).trans ((ite_eq_right fun c => h.self e mem c.1.symm).trans h.slot)
      elems := by
        have at_ := put.contents some_ list
        rw [show M.elems τ data = M.elems σ data from congrArg Contents.elems (at_.trans (ite_eq_right (h.data_ne e mem).symm)), h.elems]
        have : ∀ xs : List (Entry M), xs.map (fun e => (Val.record e.at_ : Value M)) = (xs.map (·.at_)).map Val.record := fun xs => by rw [List.map_map]; rfl
        rw [this, this, ats]
      key := fun x hx => by
        rcases each x hx with rfl | ⟨hx, apart⟩
        · refine (field (h.at_lives mem) _).trans ((ite_eq_right fun c => absurd c.2 (by decide)).trans ((h.key e mem).trans ?_))
          unfold Entry.key; rw [pair]
        · exact (field (h.at_lives hx) _).trans ((ite_eq_right fun c => absurd c.2 (by decide)).trans (h.key x hx))
      value := fun x hx => by
        rcases each x hx with rfl | ⟨hx, apart⟩
        · exact (field (h.at_lives mem) _).trans (ite_eq_left ⟨rfl, rfl⟩)
        · exact (field (h.at_lives hx) _).trans ((ite_eq_right fun c => apart h.apart c.1).trans (h.value x hx))
      apart := by rw [ats]; exact h.apart
      self := fun x hx => of_at (Q := (· ≠ m)) h.self hx
      other := h.other
      list := (kind list).trans h.list
      records := fun x hx => of_at (Q := fun r => M.kind τ r = some n%"Record") (fun e' he' => (kind (h.at_lives he')).trans (h.records e' he')) hx }

end Facts.Entries
