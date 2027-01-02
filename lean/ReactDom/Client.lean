import ReactDom.Right
import ReactDom.Update

/-!
# React DOM's own functions in a browser

`Page.Root.render` is what a person means. Here is what React does for it: one function for each function of `react-dom-client.production.js` of version 19.3.1, with the same way through it, and with its
line beside it. What it asks of the DOM is a list of operations. What one of them reads and writes of React's own state is an argument and a part of its result. Where React does something that isn't
written down here, or where it throws an error, the function gives nothing. Two things are left out: the listeners that a `video` gets for itself (line 14970), and `onclick`, which React sets for an
element with `onClick` (line 14508).

These functions stand between two theorems, as those of `Server.lean` do (spec 031 DEC-3): that they ask for what `Page.Root.render` says is proved here, without any JavaScript. That React's code does
what they say is a theorem about its text, for each function one.
-/

namespace ReactDom.Client

open EcmaEngine
open Server (isNullish isNoCode isBoolean isTruthy isEmptyText stringOf isAttributeNameSafe)
open Page (Op Change)

/-- What React has looked at: of some names whether they are safe for an attribute, line 1108. -/
abbrev Names := List (Units × Bool)

/-! ## Properties -/

/-- `setValueForKnownAttribute`, line 1145 -/
def setValueForKnownAttribute (node : Nat) (name : Units) (value : Node) : Option (List Op) :=
  if isNullish value || !isNoCode value || isBoolean value then some [.change node (.remove name)]
  else (stringOf value).map fun s => [.change node (.set name s)]

/-- `setValueForNamespacedAttribute`, line 1159 -/
def setValueForNamespacedAttribute (node : Nat) (space : String) (name : Units) (value : Node) : Option (List Op) :=
  if isNullish value || !isNoCode value || isBoolean value then some [.change node (.remove name)]
  else (stringOf value).map fun s => [.change node (.setNS space name s)]

/-- `setValueForAttribute`, line 1125 -/
def setValueForAttribute (names : Names) (node : Nat) (name : Units) (value : Node) : Option (List Op × Names) :=
  let (safe, names) := isAttributeNameSafe names name
  if !safe then some ([], names)
  else if isNullish value || !isNoCode value || isBoolean value && !isOneOf ((name.map small).take 5) dataOrAria then some ([.change node (.remove name)], names)
  else (stringOf value).map fun s => ([.change node (.set name s)], names)

/-- An address, line 14438 and 14456 -/
def setUrl (node : Nat) (name : Units) (value : Node) : Option (List Op) :=
  if isNullish value || !isNoCode value || isBoolean value then some [.change node (.remove name)]
  else (stringOf value).map fun s => [.change node (.set name (safeUrl s))]

/-- `value && "function" !== typeof value && "symbol" !== typeof value ? setAttribute(key, "") : removeAttribute(key)`, line 14574 -/
def setFlag (node : Nat) (name : Units) (value : Node) : List Op := if isTruthy value && isNoCode value then [.change node (.set name [])] else [.change node (.remove name)]

/-- `setProp`, line 14406. Nothing is said of `style`, `dangerouslySetInnerHTML`, `popover`, `is`, of a function that a form calls, and of a text where React wants a Number. -/
def setProp (names : Names) (node : Nat) (tag name : Units) (value : Node) : Option (List Op × Names) :=
  let same (ops : Option (List Op)) := ops.map (·, names)
  if name == ("className" : Units) then same (setValueForKnownAttribute node "class" value)
  else if name == ("tabIndex" : Units) then same (setValueForKnownAttribute node "tabindex" value)
  else if isOneOf name plainNames || name == ("data" : Units) then same (setValueForKnownAttribute node name value)
  else if isOneOf name sources then
    if isEmptyText value && !(tag == ("a" : Units) && name == ("href" : Units)) then same (some [.change node (.remove name)]) else same (setUrl node name value)
  else if isOneOf name urls then if value matches .code then none else same (setUrl node name value)
  else if isOneOf name ["multiple", "muted", "autoFocus", "innerText", "textContent"] || isOneOf name unwritten then same (some [])
  else if name == ("xlinkHref" : Units) then
    if isNullish value || !isNoCode value || isBoolean value then same (some [.change node (.remove "xlink:href")])
    else same ((stringOf value).map fun s => [.change node (.setNS Page.xlink "xlink:href" (safeUrl s))])
  else if isOneOf name withBooleans then
    if isNullish value || !isNoCode value then same (some [.change node (.remove name)]) else same ((stringOf value).map fun s => [.change node (.set name s)])
  else if isOneOf name flags then same (some (setFlag node name value))
  else if isOneOf name flagsOrTexts then
    if isBoolean value then same (some (setFlag node name value))
    else if isNullish value || !isNoCode value then same (some [.change node (.remove name)])
    else same ((stringOf value).map fun s => [.change node (.set name s)])
  else if isOneOf name positives then match value with
    | .number x => same (some [.change node (if x == .nan || Binary64.lt x (.ofRat 1) then .remove name else .set name (numberText x))])
    | .undefined | .null | .code => same (some [.change node (.remove name)])
    | _ => none
  else if isOneOf name numbers then match value with
    | .number x => same (some [.change node (if x == .nan then .remove name else .set name (numberText x))])
    | .undefined | .null | .code => same (some [.change node (.remove name)])
    | _ => none
  else match Page.withSpace.find? fun (n, _) => name == (n : Units) with
    | some (_, space, name) => same (setValueForNamespacedAttribute node space name value)
    | none => if isOfHandler name then same (some []) else setValueForAttribute names node (aliasOf name) value

/-- What a change of an attribute is as an operation, when there is one. -/
def opsOf (node : Nat) (c : Option Change) : List Op := (c.map (.change node)).toList

/-! ### They ask for what `Page.setProp` says -/

open Server (Of NamesRight of_value isAttributeNameSafe_is)

/-- What React gives for a property is right: these operations, and what it knows of names is right again. -/
def Asks (ops : List Op) (r : Option (List Op × Names)) : Prop := ∃ names', r = some (ops, names') ∧ NamesRight names'

theorem Asks.same {names : Names} (right : NamesRight names) {ops : List Op} {r : Option (List Op)} (h : r = some ops) : Asks ops (r.map (·, names)) := ⟨names, by rw [h]; rfl, right⟩

theorem known_is {node : Nat} {name : Units} {n : Node} {v : Value} (h : Of n v) :
    setValueForKnownAttribute node name n = some [.change node (match v.text? with | some s => .set name s | none => .remove name)] := by
  cases h <;> rfl

theorem namespaced_is {node : Nat} {space : String} {name : Units} {n : Node} {v : Value} (h : Of n v) :
    setValueForNamespacedAttribute node space name n = some [.change node (match v.text? with | some s => .setNS space name s | none => .remove name)] := by
  cases h <;> rfl

theorem url_is {node : Nat} {name : Units} {n : Node} {v : Value} (h : Of n v) :
    setUrl node name n = some [.change node (match v.text?.map safeUrl with | some s => .set name s | none => .remove name)] := by
  cases h <;> rfl

theorem flag_is {node : Nat} {name : Units} {n : Node} {v : Value} (h : Of n v) :
    setFlag node name n = [.change node (match Page.flagIf v with | some s => .set name s | none => .remove name)] := by
  unfold setFlag Page.flagIf
  cases h with
  | bool b => cases b <;> rfl
  | number x => simp only [isTruthy, isNoCode, Value.isTrue, Value.isCode, Bool.and_true, Bool.not_false]; split <;> rfl
  | text s => simp only [isTruthy, isNoCode, Value.isTrue, Value.isCode, Bool.and_true, Bool.not_false]; split <;> rfl
  | _ => rfl

theorem attribute_is {names : Names} (right : NamesRight names) {node : Nat} {name : Units} {n : Node} {v : Value} (h : Of n v) :
    Asks (if isSafeName name then [.change node (match (if isOneOf ((name.map small).take 5) dataOrAria then v.anyText? else v.text?) with | some s => .set name s | none => .remove name)] else [])
      (setValueForAttribute names node name n) := by
  obtain ⟨safe, right'⟩ := isAttributeNameSafe_is right name
  unfold setValueForAttribute
  generalize isAttributeNameSafe names name = r at safe right'
  obtain ⟨b, names'⟩ := r
  simp only at safe right' ⊢
  subst safe
  cases hs : isSafeName name with
  | false => exact ⟨names', by simp, right'⟩
  | true =>
    refine ⟨names', ?_, right'⟩
    cases hd : isOneOf ((name.map small).take 5) dataOrAria <;> cases h <;> simp [isNullish, isNoCode, isBoolean, stringOf, Value.text?, Value.anyText?]

/-- The change for a way and a text, as `Page.setProp` has it. -/
def changeOf (w : Page.Way) (tag : Units) (v : Value) : Change := match w.text tag v, w.space with
  | some s, none => .set w.name s
  | some s, some space => .setNS space w.name s
  | none, _ => .remove w.name

theorem page_setProp (tag name : Units) (v : Value) : Page.setProp tag name v = (Page.wayOf name).map (changeOf · tag v) := rfl

/-- Which values of which properties are described: no function that a form calls, and a Number where React wants one. -/
def Described (name : Units) (v : Value) : Prop :=
  (v.isCode = true → name ≠ ("action" : Units) ∧ name ≠ ("formAction" : Units)) ∧ (v.isNumeric = false → isOneOf name positives = false ∧ isOneOf name numbers = false)

/-- spec 031 FR9: `setProp` asks for the change that `Page.setProp` says, whatever it has looked at before. -/
theorem setProp_is {names : Names} (right : NamesRight names) {node : Nat} {tag name : Units} {n : Node} {v : Value} (h : Of n v) (ok : Described name v) :
    Asks (opsOf node (Page.setProp tag name v)) (setProp names node tag name n) := by
  have one {c : Change} {r : Option (List Op)} (e : r = some [.change node c]) : Asks [.change node c] (r.map (·, names)) := .same right e
  rw [page_setProp]
  unfold setProp Page.wayOf
  simp only
  by_cases h₁ : (name == ("className" : Units)) = true
  · rw [ite_eq_left h₁, ite_eq_left h₁]; exact one ((known_is h).trans (by cases hv : v.text? <;> simp [changeOf, hv]))
  rw [ite_eq_right h₁, ite_eq_right h₁]
  by_cases h₂ : (name == ("tabIndex" : Units)) = true
  · rw [ite_eq_left h₂, ite_eq_left h₂]; exact one ((known_is h).trans (by cases hv : v.text? <;> simp [changeOf, hv]))
  rw [ite_eq_right h₂, ite_eq_right h₂]
  by_cases h₃ : (isOneOf name plainNames || name == ("data" : Units)) = true
  · rw [ite_eq_left h₃, ite_eq_left h₃]; exact one ((known_is h).trans (by cases hv : v.text? <;> simp [changeOf, hv]))
  rw [ite_eq_right h₃, ite_eq_right h₃]
  by_cases h₄ : isOneOf name sources = true
  · rw [ite_eq_left h₄, ite_eq_left h₄, h.empty]
    by_cases e : (v.isEmpty && !(tag == ("a" : Units) && name == ("href" : Units))) = true
    · rw [ite_eq_left e]; exact one (by simp only [changeOf, Page.addressText, e, ite_true])
    · rw [ite_eq_right e]; exact one ((url_is h).trans (by simp only [changeOf, Page.addressText, e]; cases hv : v.text? <;> simp))
  rw [ite_eq_right h₄, ite_eq_right h₄]
  by_cases h₅ : isOneOf name urls = true
  · rw [ite_eq_left h₅, ite_eq_left h₅]
    have : v.isCode = false := by
      cases e : v.isCode with
      | false => rfl
      | true =>
        obtain ⟨a, b⟩ := ok.1 e
        simp only [isOneOf, sources, urls, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq, not_or] at h₄ h₅
        rcases h₅ with h | h | h | h
        · exact absurd h h₄.1
        · exact absurd h h₄.2
        · exact absurd h a
        · exact absurd h b
    cases h with
    | code => cases this
    | _ => exact .same right rfl
  rw [ite_eq_right h₅, ite_eq_right h₅]
  by_cases h₆ : (isOneOf name ["multiple", "muted", "autoFocus", "innerText", "textContent"] || isOneOf name unwritten) = true
  · rw [ite_eq_left h₆, ite_eq_left h₆]; exact .same right rfl
  rw [ite_eq_right h₆, ite_eq_right h₆]
  by_cases h₇ : (name == ("xlinkHref" : Units)) = true
  · rw [ite_eq_left h₇, ite_eq_left h₇]
    cases h <;> exact .same right rfl
  rw [ite_eq_right h₇, ite_eq_right h₇]
  by_cases h₈ : isOneOf name withBooleans = true
  · rw [ite_eq_left h₈, ite_eq_left h₈]
    cases h <;> exact .same right rfl
  rw [ite_eq_right h₈, ite_eq_right h₈]
  by_cases h₉ : isOneOf name flags = true
  · rw [ite_eq_left h₉, ite_eq_left h₉]; exact .same right (congrArg some ((flag_is h).trans (by cases hv : Page.flagIf v <;> simp [opsOf, changeOf, hv])))
  rw [ite_eq_right h₉, ite_eq_right h₉]
  by_cases h₁₀ : isOneOf name flagsOrTexts = true
  · rw [ite_eq_left h₁₀, ite_eq_left h₁₀]
    cases h with
    | bool b => cases b <;> exact .same right rfl
    | _ => exact .same right rfl
  rw [ite_eq_right h₁₀, ite_eq_right h₁₀]
  by_cases h₁₁ : isOneOf name positives = true
  · rw [ite_eq_left h₁₁, ite_eq_left h₁₁]
    have num : v.isNumeric = true := by
      cases e : v.isNumeric with
      | true => rfl
      | false => exact absurd h₁₁ (by rw [(ok.2 e).1]; exact Bool.false_ne_true)
    cases h with
    | bool | text => cases num
    | number x => exact .same right (by simp only [opsOf, Option.map_some, changeOf, Page.positiveText, Bool.or_comm]; split <;> rfl)
    | _ => exact .same right rfl
  rw [ite_eq_right h₁₁, ite_eq_right h₁₁]
  by_cases h₁₂ : isOneOf name numbers = true
  · rw [ite_eq_left h₁₂, ite_eq_left h₁₂]
    have num : v.isNumeric = true := by
      cases e : v.isNumeric with
      | true => rfl
      | false => exact absurd h₁₂ (by rw [(ok.2 e).2]; exact Bool.false_ne_true)
    cases h with
    | bool | text => cases num
    | number x => exact .same right (by simp only [opsOf, Option.map_some, changeOf, Page.numberOnly]; split <;> rfl)
    | _ => exact .same right rfl
  rw [ite_eq_right h₁₂, ite_eq_right h₁₂]
  cases Page.withSpace.find? fun (n, _) => name == (n : Units) with
  | some a => exact one ((namespaced_is h).trans (by cases hv : v.text? <;> simp [changeOf, hv]))
  | none =>
    simp only
    by_cases h₁₃ : isOfHandler name = true
    · rw [ite_eq_left h₁₃, ite_eq_left h₁₃]; exact .same right rfl
    rw [ite_eq_right h₁₃, ite_eq_right h₁₃]
    have := attribute_is right (node := node) (name := aliasOf name) h
    cases hs : isSafeName (aliasOf name) with
    | false => simpa [hs, opsOf] using this
    | true =>
      rw [hs] at this
      simp only [ite_true] at this
      refine (congrArg (Asks · _) ?_).mp this
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, opsOf, Option.map_some, Option.toList_some, changeOf]
      cases (if isOneOf ((List.map small (aliasOf name)).take 5) dataOrAria then v.anyText? else v.text?) <;> rfl

/-! ## All properties of an element

`children` stands among them. Where it's a text or a Number, it's all that the element has, and is set here. -/

def children : Units := "children"

/-- `setProp` for `children`, line 14408, with `setTextContent`, line 1420. Other content has fibers of its own. -/
def setChildren (node : Nat) : Node → List Op
  | .text s => [.content node s]
  | .number x => [.content node (numberText x)]
  | _ => []

/-- `setProp` for any property -/
def setAny (names : Names) (node : Nat) (tag name : Units) (value : Node) : Option (List Op × Names) :=
  if name = children then some (setChildren node value, names) else setProp names node tag name value

/-- `setInitialProperties`, line 14803, for an element with content: one property after the other, without those that are *null* or *undefined*. -/
def setInitialProperties (names : Names) (node : Nat) (tag : Units) : List (Units × Node) → Option (List Op × Names)
  | [] => some ([], names)
  | (name, value) :: ps =>
    if isNullish value then setInitialProperties names node tag ps
    else (setAny names node tag name value).bind fun (ops, names) => (setInitialProperties names node tag ps).map fun (rest, names) => (ops ++ rest, names)

/-- `===`. An object is only the same as itself, and here every object is another one. -/
def isSameNode : Node → Node → Bool
  | .undefined, .undefined | .null, .null => true
  | .bool a, .bool b => a == b
  | .text s, .text t => s == t
  | .number x, .number y => Page.isSame (.number x) (.number y)
  | _, _ => false

/-- `lastProps[name]`, where every object has some names already. -/
def before (last : List (Units × Node)) (name : Units) : Node := (last.lookup name).getD (if isOneOf name Page.inherited then .code else .undefined)

/-- The first loop of `updateProperties`, line 15362: what isn't there any more. -/
def removeProperties (names : Names) (node : Nat) (tag : Units) (next : List (Units × Node)) : List (Units × Node) → Option (List Op × Names)
  | [] => some ([], names)
  | (name, value) :: ps =>
    if isNullish value || next.any (·.1 == name) then removeProperties names node tag next ps
    else (setAny names node tag name .null).bind fun (ops, names) => (removeProperties names node tag next ps).map fun (rest, names) => (ops ++ rest, names)

/-- The second loop, line 15368: what has another value. -/
def changeProperties (names : Names) (node : Nat) (tag : Units) (last : List (Units × Node)) : List (Units × Node) → Option (List Op × Names)
  | [] => some ([], names)
  | (name, value) :: ps =>
    if isSameNode value (before last name) || isNullish value && isNullish (before last name) then changeProperties names node tag last ps
    else (setAny names node tag name value).bind fun (ops, names) => (changeProperties names node tag last ps).map fun (rest, names) => (ops ++ rest, names)

/-- Whether a form was calling a function. React then takes away other attributes, too (line 14465), and that isn't described. -/
def calledBefore (last : List (Units × Node)) : Bool := last.any fun p => isOneOf p.1 ["action", "formAction"] && !isNoCode p.2

/-- `updateProperties`, line 15035, for an element with content -/
def updateProperties (names : Names) (node : Nat) (tag : Units) (last next : List (Units × Node)) : Option (List Op × Names) :=
  if calledBefore last then none else
  (removeProperties names node tag next last).bind fun (ops, names) => (changeProperties names node tag last next).map fun (rest, names) => (ops ++ rest, names)

/-! ### They ask for what `Page` says -/

/-- Properties with the same names as some attributes, and with values that stand for theirs. -/
inductive Alike : List (Units × Node) → List (Units × Value) → Prop where
  | nil : Alike [] []
  | cons {name : Units} {n : Node} {v : Value} {ps : List (Units × Node)} {as : List (Units × Value)} (no : name ≠ children) (one : Of n v) (ok : Described name v) (all : Alike ps as) :
    Alike ((name, n) :: ps) ((name, v) :: as)

/-- The content, when it's one text or Number. -/
def onlyOf : Node → Option Value
  | .text s => some (.text s)
  | .number x => some (.number x)
  | _ => none

theorem children_ops (node : Nat) (n : Node) (as : List (Units × Value)) : setChildren node n = Page.contentOps node { attributes := as, only := onlyOf n } := by cases n <;> rfl

theorem Of.nullish {n : Node} {v : Value} (h : Of n v) : isNullish n = Page.isNothing v := by cases h <;> rfl

theorem Asks.nil {names : Names} (right : NamesRight names) : Asks [] (some ([], names)) := ⟨names, rfl, right⟩

/-- One after the other. -/
theorem Asks.then {a b : List Op} {r : Option (List Op × Names)} {k : Names → Option (List Op × Names)} (h : Asks a r) (h' : ∀ names, NamesRight names → Asks b (k names)) :
    Asks (a ++ b) (r.bind fun (ops, names) => (k names).map fun (rest, names) => (ops ++ rest, names)) := by
  obtain ⟨names, rfl, right⟩ := h
  obtain ⟨names', e, right'⟩ := h' names right
  exact ⟨names', by simp [e], right'⟩

theorem setAny_is {names : Names} (right : NamesRight names) {node : Nat} {tag name : Units} {n : Node} {v : Value} (no : name ≠ children) (h : Of n v) (ok : Described name v) :
    Asks (opsOf node (Page.setProp tag name v)) (setAny names node tag name n) := by
  unfold setAny; rw [ite_eq_right no]; exact setProp_is right h ok

/-- `setInitialProperties` asks for what `Page.newElement` says: the attributes in their order, and then the text. -/
theorem setInitialProperties_is {node : Nat} {tag : Units} {content : Node} : ∀ {ps : List (Units × Node)} {as : List (Units × Value)}, Alike ps as → ∀ {names : Names}, NamesRight names →
    Asks ((Page.initialChanges tag as).map (.change node) ++ setChildren node content) (setInitialProperties names node tag (ps ++ [(children, content)]))
  | _, _, .nil, names, right => by
    show Asks (setChildren node content) (setInitialProperties names node tag [(children, content)])
    unfold setInitialProperties
    cases h : isNullish content with
    | true => cases content <;> cases h <;> exact .nil right
    | false =>
      have : setAny names node tag children content = some (setChildren node content, names) := by unfold setAny; rw [ite_eq_left rfl]
      simp only [Bool.false_eq_true, ite_false, this, Option.bind_some]
      exact ⟨names, by simp [setInitialProperties], right⟩
  | _, _, .cons (name := name) (n := n) (v := v) (as := as) no one ok all, names, right => by
    rw [List.cons_append]
    unfold setInitialProperties
    rw [Of.nullish one]
    cases h : Page.isNothing v with
    | true =>
      have : Page.initialChanges tag ((name, v) :: as) = Page.initialChanges tag as := by simp [Page.initialChanges, h]
      rw [this]; exact setInitialProperties_is all right
    | false =>
      have : (Page.initialChanges tag ((name, v) :: as)).map (.change node) = opsOf node (Page.setProp tag name v) ++ (Page.initialChanges tag as).map (.change node) := by
        unfold Page.initialChanges opsOf
        rw [List.filterMap_cons]
        simp only [h, Bool.false_eq_true, ite_false]
        cases Page.setProp tag name v <;> rfl
      rw [this, List.append_assoc]
      exact (setAny_is right no one ok).then fun names right => setInitialProperties_is all right

theorem Alike.any {ps : List (Units × Node)} {as : List (Units × Value)} (h : Alike ps as) (name : Units) : ps.any (·.1 == name) = as.any (·.1 == name) := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp only [List.any_cons, ih]

theorem Alike.lookup {ps : List (Units × Node)} {as : List (Units × Value)} (h : Alike ps as) (name : Units) :
    ps.lookup name = none ∧ as.lookup name = none ∨ ∃ n v, ps.lookup name = some n ∧ as.lookup name = some v ∧ Of n v := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons other n v ps as _ one _ _ ih =>
    rw [List.lookup_cons, List.lookup_cons]
    cases name == other with
    | true => exact .inr ⟨n, v, rfl, rfl, one⟩
    | false => exact ih

theorem lookup_front {ps : List (Units × Node)} {name : Units} {c : Node} (no : name ≠ children) : (ps ++ [(children, c)]).lookup name = ps.lookup name := by
  rw [List.lookup_append, List.lookup_cons, show (name == children) = false by simpa using no]
  cases ps.lookup name <;> rfl

theorem before_is {ps : List (Units × Node)} {as : List (Units × Value)} (h : Alike ps as) {name : Units} {c : Node} (no : name ≠ children) :
    Of (before (ps ++ [(children, c)]) name) (Page.valueBefore as name) := by
  unfold before Page.valueBefore
  rw [lookup_front no]
  rcases h.lookup name with ⟨a, b⟩ | ⟨n, v, a, b, one⟩
  · rw [a, b]; cases isOneOf name Page.inherited <;> constructor
  · rw [a, b]; exact one

theorem same_is {n m : Node} {v w : Value} (h : Of n v) (h' : Of m w) : (isSameNode n m || isNullish n && isNullish m) = Page.isSame v w := by
  cases h <;> cases h' <;> first | rfl | (simp only [isSameNode, isNullish, Bool.and_false, Bool.or_false]; done) | simp [isSameNode, isNullish, Page.isSame]

/-- The content of an element at an update: nothing is asked when it's the same text or Number. -/
def contentChange (node : Nat) (last next : Node) : List Op := if isSameNode next last || isNullish next && isNullish last then [] else setChildren node next

theorem removeProperties_is {node : Nat} {tag : Units} {c c' : Node} {next : List (Units × Node)} {nas : List (Units × Value)} (hn : Alike next nas) : ∀ {ps : List (Units × Node)} {as : List (Units × Value)},
    Alike ps as → ∀ {names : Names}, NamesRight names →
    Asks ((as.filterMap fun p => if Page.isNothing p.2 || nas.any (·.1 == p.1) then none else Page.setProp tag p.1 .nothing).map (.change node))
      (removeProperties names node tag (next ++ [(children, c')]) (ps ++ [(children, c)]))
  | _, _, .nil, names, right => by
    show Asks [] (removeProperties names node tag (next ++ [(children, c')]) [(children, c)])
    unfold removeProperties
    have : (next ++ [(children, c')]).any (·.1 == children) = true := by simp
    rw [this, Bool.or_true, ite_eq_left rfl]
    unfold removeProperties; exact .nil right
  | _, _, .cons (name := name) (n := n) (v := v) (as := as) no one _ all, names, right => by
    rw [List.cons_append]
    unfold removeProperties
    have any_ : (next ++ [(children, c')]).any (·.1 == name) = nas.any (·.1 == name) := by
      have : (children == name) = false := by simpa using fun e : children = name => no e.symm
      rw [List.any_append, hn.any]; simp [this]
    rw [Of.nullish one, any_, List.filterMap_cons]
    simp only
    cases h : Page.isNothing v || nas.any (·.1 == name) with
    | true => exact removeProperties_is hn all right
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have := (setAny_is right (node := node) (tag := tag) no Of.null ⟨fun h => (nomatch h), fun h => (nomatch h)⟩).then
        (k := fun names => removeProperties names node tag (next ++ [(children, c')]) _) fun names right => removeProperties_is (c := c) hn all right
      cases hc : Page.setProp tag name .nothing with
      | none => rw [hc] at this; exact this
      | some _ => rw [hc] at this; exact this

theorem changeProperties_is {node : Nat} {tag : Units} {c c' : Node} {last : List (Units × Node)} {las : List (Units × Value)} (hl : Alike last las) : ∀ {ps : List (Units × Node)} {as : List (Units × Value)},
    Alike ps as → ∀ {names : Names}, NamesRight names →
    Asks ((as.filterMap fun p => if Page.isSame p.2 (Page.valueBefore las p.1) then none else Page.setProp tag p.1 p.2).map (.change node) ++ contentChange node c c')
      (changeProperties names node tag (last ++ [(children, c)]) (ps ++ [(children, c')]))
  | _, _, .nil, names, right => by
    show Asks (contentChange node c c') (changeProperties names node tag (last ++ [(children, c)]) [(children, c')])
    unfold changeProperties contentChange
    have none_ : ∀ ps as, Alike ps as → ps.lookup children = none := fun ps as h => by
      induction h with
      | nil => rfl
      | cons no _ _ _ ih => rw [List.lookup_cons, show (children == _) = false by simpa using fun e => no e.symm]; exact ih
    have was : before (last ++ [(children, c)]) children = c := by
      unfold before
      rw [List.lookup_append, none_ _ _ hl, List.lookup_cons]; simp
    rw [was]
    split
    · unfold changeProperties; exact .nil right
    · have : setAny names node tag children c' = some (setChildren node c', names) := by unfold setAny; rw [ite_eq_left rfl]
      rw [this]; exact ⟨names, by simp [changeProperties], right⟩
  | _, _, .cons (name := name) (n := n) (v := v) (as := as) no one ok all, names, right => by
    rw [List.cons_append]
    unfold changeProperties
    rw [same_is one (before_is hl no), List.filterMap_cons]
    simp only
    cases h : Page.isSame v (Page.valueBefore las name) with
    | true => exact changeProperties_is hl all right
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have := (setAny_is right (node := node) (tag := tag) no one ok).then (k := fun names => changeProperties names node tag (last ++ [(children, c)]) _) fun names right => changeProperties_is (c := c) (c' := c') hl all right
      cases hc : Page.setProp tag name v with
      | none => rw [hc] at this; exact this
      | some _ => rw [hc] at this; simpa [opsOf] using this

theorem content_is (node : Nat) (c c' : Node) : contentChange node c c' = Page.contentChange node (onlyOf c) (onlyOf c') := by
  unfold contentChange Page.contentChange
  cases c' with
  | text s => cases c <;> simp [isSameNode, isNullish, onlyOf, setChildren, Page.isSame, Value.text?]
  | number x => cases c with
    | number y =>
      show (if (Page.isSame (.number x) (.number y) || false && false) = true then _ else _) = if Page.isSame (.number x) (.number y) = true then _ else _
      rw [Bool.and_false, Bool.or_false]; rfl
    | _ => simp [isSameNode, isNullish, onlyOf, setChildren, Value.text?, Page.isSame]
  | _ => cases c <;> simp [isSameNode, isNullish, onlyOf, setChildren]

theorem called_not {ps : List (Units × Node)} {as : List (Units × Value)} (h : Alike ps as) (c : Node) : calledBefore (ps ++ [(children, c)]) = false := by
  have last : isOneOf children ["action", "formAction"] = false := by decide
  unfold calledBefore
  rw [List.any_append, List.any_cons, last]
  simp only [Bool.false_and, List.any_nil, Bool.or_false]
  induction h with
  | nil => rfl
  | @cons name n v _ _ _ one ok _ ih =>
    rw [List.any_cons, ih, Bool.or_false]
    cases one with
    | code =>
      obtain ⟨a, b⟩ := ok.1 rfl
      simp [isOneOf, a, b]
    | _ => simp [isNoCode]

/-- spec 031 FR9: `updateProperties` asks for what `Page.updates` says. -/
theorem updateProperties_is {names : Names} (right : NamesRight names) {node : Nat} {tag : Units} {last next : List (Units × Node)} {las nas : List (Units × Value)} (hl : Alike last las) (hn : Alike next nas)
    (c c' : Node) : Asks (Page.updates node tag { attributes := las, only := onlyOf c } { attributes := nas, only := onlyOf c' })
      (updateProperties names node tag (last ++ [(children, c)]) (next ++ [(children, c')])) := by
  have := (removeProperties_is (node := node) (tag := tag) (c := c) (c' := c') hn hl right).then (k := fun names => changeProperties names node tag (last ++ [(children, c)]) (next ++ [(children, c')]))
    fun names right => changeProperties_is hl hn right
  unfold updateProperties Page.updates Page.changes
  rw [called_not hl, ite_eq_right Bool.false_ne_true, List.map_append, List.append_assoc, ← content_is]
  exact this

end ReactDom.Client
