import Facts.Lists

/-!
# More primitives on objects, with unknowns

Those that make an object with the intrinsic objects of a realm or the slots that the specification names, those that give the keys of its properties, and those that look
something up in a table (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine
open Ecma.Notation (Lit PropKey PropValue PropertyDef)

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- What is there, as a result: an unknown is something, too. -/
theorem there_or_fail (hR : R σ τ) (why : Fault) (v : Value M) :
    Alike F R F.val (match v with | .absent => .fail why σ | v => .ok v σ) (match F.val v with | .absent => .fail why τ | v => .ok v τ) := by
  cases v with
  | sym r =>
    have := Alike.ok (F := F) (to := F.val) (a := (.sym r : Value M)) hR
    obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
    rw [e] at this ⊢
    cases w <;> first
      | (cases hw; done)
      | exact this
  | real x =>
    have := Alike.ok (F := F) (to := F.val) (a := (.real x : Value M)) hR
    obtain ⟨⟨w, hw⟩, e⟩ := F.val_real_thing x
    rw [e] at this ⊢
    cases w <;> first
      | (cases hw; done)
      | exact this
  | absent => exact .fail
  | _ => exact .ok hR

/-! ## New objects -/

theorem fields_append (fs gs : List (Name × Value M)) : F.fields (fs ++ gs) = F.fields fs ++ F.fields gs := List.map_append

/-- A new object with internal slots and internal methods, as a result. -/
def created (fs : List (Name × Value M)) (σ : M.Store) : Res M (Value M) :=
  match Prim.createObject fs σ with
  | (o, σ) => .ok (.obj o) σ

theorem created_alike (h : Fills M F R) (hR : R σ τ) (fs : List (Name × Value M)) : Alike F R F.val (created fs σ) (created (F.fields fs) τ) := by
  have := alloc_alike h (h.alloc n%"List" [] hR) n%"Object" (fs ++ [(n%"PrivateElements", .list (M.alloc σ n%"List" []).1)]) .obj fun _ => rfl
  rw [fields_append] at this
  show Alike F R F.val (.ok (.obj (M.alloc (M.alloc σ n%"List" []).2 n%"Object" _).1) _) (.ok (.obj (M.alloc (M.alloc τ n%"List" []).2 n%"Object" _).1) _)
  rw [show (M.alloc τ n%"List" []).1 = F.addr (M.alloc σ n%"List" []).1 from h.alloc_ref n%"List" [] hR]
  exact this

theorem isConstructorSteps_eq (E : Env M) {v : Value M} (hv : F.hides v = false) : Prim.isConstructorSteps (F.env E) (F.val v) = Prim.isConstructorSteps E v := by by_kind v hv

/-- Whether the address of a new Symbol is that of no unknown. -/
def makesSymbol : Check M := fun K _ args σ => match args with
  | [description] => K.clear (.sym (M.alloc σ n%"Symbol" [(n%"Description", description)]).1)
  | _ => true

/-! ## Keys -/

/-- Whether the store says of every name if an object has a property with it. -/
def saysKeys : Check M := fun K _ args _ => match args with
  | [.obj o] => K.saysAll o
  | _ => true

/-- The same, and whether no key of an object is an unknown. -/
def hasClearKeys : Check M := fun K _ args σ => match args with
  | [.obj o] => K.saysAll o && K.clears (Prim.symbolKeys (M.propKeys σ o))
  | _ => true

/-- A key beside its index. -/
def Filling.indexed (F : Filling M.toSorts) (p : Nat × Value M) : Nat × Value M := (p.1, F.val p.2)

theorem insertIndex_map (n : Nat) (k : Value M) : ∀ ks : List (Nat × Value M), Prim.insertIndex n (F.val k) (ks.map F.indexed) = (Prim.insertIndex n k ks).map F.indexed
  | [] => rfl
  | (m, j) :: ks => by
    simp only [List.map_cons, Filling.indexed, Prim.insertIndex]
    split
    · rfl
    · show _ = _ :: _; rw [← insertIndex_map n k ks]; rfl

theorem indexKeys_map : ∀ (ks : List (Key M.toSorts)) (acc : List (Nat × Value M)), Prim.indexKeys (ks.map F.key) (acc.map F.indexed) = (Prim.indexKeys ks acc).map F.indexed
  | [], _ => rfl
  | .sym _ :: ks, acc => indexKeys_map ks acc
  | .str s :: ks, acc => by
    simp only [List.map_cons, Filling.key, Prim.indexKeys]
    split
    · next n _ => rw [← indexKeys_map ks, ← insertIndex_map]; rfl
    · exact indexKeys_map ks acc

theorem reverseKeys_map : ∀ (ks : List (Nat × Value M)) (acc : List (Value M)), Prim.reverseKeys (ks.map F.indexed) (acc.map F.val) = (Prim.reverseKeys ks acc).map F.val
  | [], _ => rfl
  | (_, k) :: ks, acc => reverseKeys_map ks (k :: acc)

theorem stringKeys_map : ∀ ks : List (Key M.toSorts), Prim.stringKeys (ks.map F.key) = (Prim.stringKeys ks).map F.val
  | [] => rfl
  | .sym _ :: ks => stringKeys_map ks
  | .str s :: ks => by
    simp only [List.map_cons, Filling.key, Prim.stringKeys]
    split
    · exact stringKeys_map ks
    · rw [stringKeys_map ks]; rfl

theorem symbolKeys_map (hF : F.Knows K) : ∀ {ks : List (Key M.toSorts)}, K.clears (Prim.symbolKeys ks) = true →
    Prim.symbolKeys (ks.map F.key) = (Prim.symbolKeys ks).map F.val
  | [], _ => rfl
  | .str _ :: ks, h => symbolKeys_map hF (ks := ks) h
  | .sym r :: ks, h => by
    have h := K.clears_cons h
    show Val.sym (F.addr r) :: Prim.symbolKeys (ks.map F.key) = F.val (.sym r) :: _
    rw [hF.sym (hF.clear_sym h.1), symbolKeys_map hF h.2]

/-! ## The text of a function -/

/-- Whether the name of a function is no unknown, and what it does isn't hidden: a function with a name that is no String has a text without one. -/
def hasClearName : Check M := fun K _ args σ => match args with
  | [.obj f] => K.clear (M.field σ f n%"InitialName") && !K.isHidden (M.field σ f n%"Behaviour")
  | _ => true

/-! ## Tables -/

/-- Whether it says which object has the name that a String spells. -/
def tellsIntrinsic : Check M := fun K _ args _ => match args with
  | [.record _, .str s] => K.tellsEach (Prim.nameOfUnits 0 (M.strUnits s))
  | _ => true

/-- Whether it says what the key of a property of the global object is. -/
def tellsPropertyName : Check M := fun K E args _ => match args with
  | [.math (.int (.ofNat i))] => match (E.prog.globals[i]?).map Prim.tableKey with
    | some (.symbol x) => K.tellsEach x
    | _ => true
  | _ => true

/-- Whether it says what its value is. -/
def tellsGlobal : Check M := fun K E args _ => match args with
  | .math (.int (.ofNat i)) :: _ => match (E.prog.globals[i]?).bind (·.under M.has) with
    | some (.data _ (.lit (.intrinsic x)) ..) => K.tellsEach x
    | _ => true
  | _ => true

/-- Whether it is known of each key in a table if it is the one that is looked for, up to that one. -/
def tellsKeys : Check M := fun K E args σ => match args with
  | .enum table :: key :: more => match E.prog.tables.find? table with
    | some rows => K.knowsRows E σ (!more.isEmpty) key rows && rows.all fun row => K.saysLiteral row.2
    | none => true
  | _ => true

theorem lookUp_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {byValue : Bool} {key : Value M} : ∀ {rows : List (Lit × Lit)}, K.knowsRows E σ byValue key rows = true →
    (rows.all fun row => K.saysLiteral row.2) = true → Alike F R F.val (Prim.lookUp E (sameIn byValue key) σ rows) (Prim.lookUp (F.env E) (sameIn byValue (F.val key)) τ rows)
  | [], _, _ => .fail
  | (l, m) :: rows, hk, hv => by
    obtain ⟨saidm, hv⟩ := Bool.and_eq_true_iff.1 hv
    have samem : K.literal E σ m = Prim.literal E σ m := by unfold Knowledge.literal; rw [show K.saysLiteral m = true from saidm]
    unfold Knowledge.knowsRows at hk
    obtain ⟨said, hk⟩ := Bool.and_eq_true_iff.1 hk
    have same : K.literal E σ l = Prim.literal E σ l := by unfold Knowledge.literal; rw [said]
    simp only [Prim.lookUp]
    cases hl : Prim.literal E σ l with
    | error why => rw [← same] at hl; exact .fail fun fails => by rw [literal_fails h hF hR hl fails]; failed
    | ok k =>
      rw [hl] at hk
      rw [literal_ok h hF hR (same.trans hl)]
      cases hs : K.sameIn byValue key k with
      | none => simp only [hs] at hk; cases hk
      | some b =>
        simp only [Knowledge.sameIn_sound hF hs, Knowledge.sameIn_here hs]
        cases b with
        | true =>
          cases hm : Prim.literal E σ m with
          | error why => rw [← samem] at hm; exact .fail fun fails => by rw [literal_fails h hF hR hm fails]; failed
          | ok v => rw [literal_ok h hF hR (samem.trans hm)]; exact .ok hR
        | false => simp only [hs] at hk; exact lookUp_alike h hF hR hk hv

/-! ## The global object -/

theorem numbersInTable_map : ∀ (ps : List PropertyDef) (i : Nat), (Prim.numbersInTable (M := M) i ps).map F.val = Prim.numbersInTable i ps
  | [], _ => rfl
  | p :: ps, i => by
    unfold Prim.numbersInTable
    split
    · rw [List.map_cons, numbersInTable_map ps]; rfl
    · exact numbersInTable_map ps (i + 1)

theorem keyOf_eq (h : Fills M F R) (hR : R σ τ) (k : PropKey) (hn : ∀ x, k = .symbol x → ∀ r, F.hidden r x = false) : Prim.keyOf (F.env E) τ k = F.val (Prim.keyOf E σ k) := by
  cases k with
  | string s => rfl
  | symbol x => exact h.field _ x hR (hn x rfl _)

/-- What is there, as an option. -/
theorem some_there (v : Value M) : (match F.val v with | .absent => none | v => some v) = (match v with | .absent => none | v => some v).map F.val := by
  cases v with
  | sym r => show _ = some (F.val (.sym r)); by_unknown
  | real x => show _ = some (F.val (.real x)); by_thing
  | _ => rfl

/-- What is found in a Record that is in a field of another one. -/
theorem fieldOfField_some (h : Fills M F R) (hR : R σ τ) {r : Ref} {f g : Name} {v : Value M} (hf : isSecret f = false) (hg : ∀ r, F.hidden r g = false)
    (hv : (match M.field σ r f with | .record s => (match M.field σ s g with | .absent => none | v => some v) | _ => none : Option (Value M)) = some v) :
    (match M.field τ (F.addr r) f with | .record s => (match M.field τ s g with | .absent => none | v => some v) | _ => none) = some (F.val v) := by
  rw [h.plain r f hR hf]
  revert hv
  cases M.field σ r f with
  | record s => intro hv; simp only [Filling.val, h.field s g hR (hg s)]; rw [some_there]; exact congrArg (Option.map F.val) hv
  | _ => exact nofun

theorem globalValue_some (h : Fills M F R) (hR : R σ τ) {realm : Ref} {v : PropValue} {w : Value M} (hn : ∀ x, v = .lit (.intrinsic x) → ∀ r, F.hidden r x = false)
    (hw : Prim.globalValue realm σ v = some w) :
    Prim.globalValue (F.addr realm) τ v = some (F.val w) := by
  cases v with
  | lit l => cases l with
    | intrinsic x => exact fieldOfField_some h hR (f := n%"Intrinsics") (g := x) rfl (hn x rfl) hw
    | number n => cases n with
      | infinity b => cases b <;> cases hw <;> rfl
      | _ => cases hw <;> rfl
    | _ => cases hw <;> rfl
  | globalThis => exact fieldOfField_some h hR (f := n%"GlobalEnv") (g := n%"GlobalThisValue") rfl (F.hidden_plain rfl) hw
  | _ => cases hw <;> rfl

namespace Prims

theorem newError : Carries (M := M) Prim.newError := by
  intro F K R h hF E σ τ hR args hc
  unfold Prim.newError
  split
  · next ctor =>
    simp only [List.map_cons, List.map_nil, Filling.val]
    cases hp : Prim.intrinsic E (ctor * 2 ^ 80 + n%".prototype") σ with
    | none => exact .fail
    | some proto => rw [intrinsic_some h hR (F.hidden_plain (prototype_said ctor)) hp]; exact created_alike h hR [(n%"Prototype", proto), (n%"Extensible", .bool true), (n%"ErrorData", .undefined)]
  · exact .fail

/-- The value of a Number object can be unknown: it is only kept in the object. -/
theorem newWrapper : StandsFor (M := M) (fun _ => Prim.newWrapper) Prim.newWrapper := by
  intro F K R h hF E σ τ hR args
  show Alike F R F.val (Prim.newWrapper E args σ) _
  unfold Prim.newWrapper
  split
  · next ctor slot v =>
    simp only [List.map_cons, List.map_nil, Filling.val]
    cases hp : Prim.intrinsic E (ctor * 2 ^ 80 + n%".prototype") σ with
    | none => exact .fail
    | some proto => rw [intrinsic_some h hR (F.hidden_plain (prototype_said ctor)) hp]; exact created_alike h hR [(n%"Prototype", proto), (n%"Extensible", .bool true), (slot, v)]
  · exact .fail

theorem newBuiltinFunction : Follows (M := M) Prim.newBuiltinFunction := by
  intro F R h E σ τ hR args hk
  unfold Prim.newBuiltinFunction
  split
  · next behaviour r =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR, isConstructorSteps_eq E (F.hides_known hk.head)]
    rcases slots_or (F := F) (M.elems σ r) with e | ⟨nb, e⟩
    case inr => rw [e]; exact .fail
    rw [e]
    cases Prim.slots (M.elems σ r) with
    | none => exact .fail
    | some fs =>
      simp only [Option.map_some]
      have hm := methodOf_val (F := F) E n%"built-in function object"
      cases Prim.isConstructorSteps E behaviour with
      | true =>
        have := created_alike h hR (fs ++ (n%"Behaviour", behaviour) :: [(n%"Call", Prim.methodOf E n%"built-in function object" n%"Call"),
          (n%"Construct", Prim.methodOf E n%"built-in function object" n%"Construct")])
        rw [fields_append] at this
        simp only [Filling.fields, List.map_cons, List.map_nil, hm] at this
        exact this
      | false =>
        have := created_alike h hR (fs ++ (n%"Behaviour", behaviour) :: [(n%"Call", Prim.methodOf E n%"built-in function object" n%"Call")])
        rw [fields_append] at this
        simp only [Filling.fields, List.map_cons, List.map_nil, hm] at this
        exact this
  · exact .fail

theorem newSymbol : CarriesIf (M := M) makesSymbol Prim.newSymbol := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.newSymbol
  split
  · next description =>
    have hr := h.alloc_ref n%"Symbol" [(n%"Description", description)] hR
    have hn : F.val (.sym (M.alloc σ n%"Symbol" [(n%"Description", description)]).1) = .sym (F.addr (M.alloc σ n%"Symbol" [(n%"Description", description)]).1) :=
      hF.sym (hF.clear_sym hs)
    rw [← hr] at hn
    show Alike F R F.val (.ok (.sym (M.alloc σ n%"Symbol" _).1) _) (.ok (.sym (M.alloc τ n%"Symbol" (F.fields [(n%"Description", description)])).1) _)
    rw [← hn]
    exact .ok (h.alloc n%"Symbol" _ hR)
  · exact .fail

theorem ownArrayIndexKeys : CarriesIf (M := M) saysKeys Prim.ownArrayIndexKeys := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.ownArrayIndexKeys
  split
  · next o =>
    have hi := indexKeys_map (F := F) (M.propKeys σ o) []
    have hr := reverseKeys_map (F := F) (Prim.indexKeys (M.propKeys σ o) []) []
    simp only [List.map_nil] at hi hr
    simp only [List.map_cons, List.map_nil, Filling.val, h.propKeys o hR (hF.saysAll hs), hi, hr]
    exact newList_alike h hR _
  · exact .fail

theorem ownStringKeys : CarriesIf (M := M) saysKeys Prim.ownStringKeys := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.ownStringKeys
  split
  · next o =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.propKeys o hR (hF.saysAll hs), stringKeys_map]
    exact newList_alike h hR _
  · exact .fail

theorem ownSymbolKeys : CarriesIf (M := M) hasClearKeys Prim.ownSymbolKeys := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.ownSymbolKeys
  split
  · next o =>
    obtain ⟨hs, hk⟩ := Bool.and_eq_true_iff.1 hs
    simp only [List.map_cons, List.map_nil, Filling.val, h.propKeys o hR (hF.saysAll hs), symbolKeys_map hF hk]
    exact newList_alike h hR _
  · exact .fail

theorem intrinsicNamed : CarriesIf (M := M) tellsIntrinsic Prim.intrinsicNamed := by
  intro F K R h hF E σ τ hR args hc hn
  unfold Prim.intrinsicNamed
  split
  · next realm s =>
    simp only [notSecret, List.map_cons, List.map_nil, Filling.val, h.said realm _ hR]
    generalize M.field σ realm n%"Intrinsics" = v
    cases v with
    | record is => simp only [Filling.val, h.field is _ hR (hF.tellsEach hn is)]; exact there_or_fail hR _ _
    | _ => exact .fail
  · exact .fail

theorem slotsOf : Follows (M := M) Prim.slotsOf := by
  intro F R h E σ τ hR args hk
  unfold Prim.slotsOf
  split
  · simp only [List.map_cons, List.map_nil, Filling.val, Filling.env_prog]
    split
    · exact newList_alike' h hR (by rw [List.map_map]; rfl)
    · exact .fail
  · exact .fail

theorem globalProperties : Follows (M := M) Prim.globalProperties := by
  intro F R h E σ τ hR args hk
  unfold Prim.globalProperties
  split
  · exact newList_alike' h hR (numbersInTable_map ..)
  · exact .fail

theorem propertyName : CarriesIf (M := M) tellsPropertyName Prim.propertyName := by
  intro F K R h hF E σ τ hR args hc hn
  unfold Prim.propertyName
  split
  · next i =>
    have hn : (match (E.prog.globals[i]?).map Prim.tableKey with | some (.symbol x) => K.tellsEach x | _ => true) = true := hn
    simp only [List.map_cons, List.map_nil, Filling.val, Filling.env_prog]
    split
    · next p hp =>
      rw [hp] at hn
      rw [keyOf_eq h hR _ fun x hx => hF.tellsEach (by rw [Option.map_some, hx] at hn; exact hn)]
      exact .ok hR
    · exact .fail
  · exact .fail

theorem propertyDescriptor : CarriesIf (M := M) tellsGlobal Prim.propertyDescriptor := by
  intro F K R h hF E σ τ hR args hc hn
  unfold Prim.propertyDescriptor
  split
  · next i realm =>
    have hn : (match (E.prog.globals[i]?).bind (·.under M.has) with | some (.data _ (.lit (.intrinsic x)) ..) => K.tellsEach x | _ => true) = true := hn
    simp only [List.map_cons, List.map_nil, Filling.val, Filling.env_prog]
    split
    · next k v w e c hd =>
      rw [hd] at hn
      cases hg : Prim.globalValue realm σ v with
      | none => exact .fail
      | some v => rw [globalValue_some h hR (fun x hx => hF.tellsEach (by rw [hx] at hn; exact hn)) hg]; exact alloc_alike h hR _ [(n%"Value", v), (n%"Writable", .bool w), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)] .record fun _ => rfl
    · exact .fail
  · exact .fail

theorem nativeFunctionSource : CarriesIf (M := M) hasClearName Prim.nativeFunctionSource := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.nativeFunctionSource
  split
  · next f =>
    obtain ⟨hs, hb⟩ := Bool.and_eq_true_iff.1 (show (K.clear (M.field σ f n%"InitialName") && !K.isHidden (M.field σ f n%"Behaviour")) = true from hs)
    simp only [notSecret, List.map_cons, List.map_nil, Filling.val, h.said f n%"InitialName" hR]
    revert hs
    generalize M.field σ f n%"InitialName" = v
    intro hs
    cases ha : Prim.algorithmOf σ f with
    | none => exact .fail
    | some a =>
      rw [algorithmOf_some h hF hR (Bool.not_eq_true' _ |>.mp hb) ha]
      cases v with
      | str s =>
        cases M.hasNativeSyntax with
        | false => exact newString_alike hR _
        | true =>
          simp only [Filling.val, show Prim.isNativeName (F.env E) (M.strUnits s) = Prim.isNativeName E (M.strUnits s) from rfl]
          split
          · exact newString_alike hR _
          · exact newString_alike hR _
          · exact .fail
      | sym r => rw [hF.sym (hF.clear_sym hs)]; exact newString_alike hR _
      | real x => rw [hF.real (hF.clear_real hs)]; exact newString_alike hR _
      | _ => exact newString_alike hR _
  · exact .fail

theorem tableValue : CarriesIf (M := M) tellsKeys Prim.tableValue := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.tableValue
  split
  · next table key more =>
    simp only [List.map_cons, Filling.val, List.isEmpty_map, Filling.env_prog]
    split
    · next rows ht =>
      simp only [tellsKeys, ht] at hs
      exact lookUp_alike h hF hR (Bool.and_eq_true_iff.1 hs).1 (Bool.and_eq_true_iff.1 hs).2
    · exact .fail
  · exact .fail

end Prims

end Facts
