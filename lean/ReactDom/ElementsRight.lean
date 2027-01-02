import ReactDom.Children

/-!
# Which element `jsx`, `createElement` and `cloneElement` return

`jsx_right`, `createElement_right` and `cloneElement_right` say of the functions in `Elements.lean` and `Children.lean` that they give an element, and which one, for every type, all properties and
every key that is neither an object nor a Symbol (issue #38). `isValidElement_iff` says what an element is. All of this is about the description, and has no JavaScript in it.

An object has each name once. Nothing is said of one with the name `__proto__` (`IsPlain`), since to copy it makes no property.

Data don't say which object something is (spec 031 DEC-5). That `props` is `config` means here that it has the same properties with the same values, in the same order. Whether it's the very object or
a new one stands beside the functions, and `react-dom-check elements` compares that with React.

There is only one element of which one of these theorems is true (`theorem Has.one`). So they refuse every function that gives another one, and `lean/Example/ReactElements.lean` has some of these.
-/

namespace ReactDom.Elements

open Ecma Ecma.Machine EcmaEngine Facts.Pieces

/-! ## What is said of an element -/

/-- `e` is an element, an object with five properties. Its `ref` is `props.ref`, or *null* when that is *undefined*. -/
def IsElement (L : Loaded) (type key : Data) (props : List (Text × Data)) (e : Data) : Prop :=
  e = .object [(named u%"$$typeof", .val (.sym L.element)), (named u%"type", type), (named u%"key", key),
    (named u%"ref", if isUndefined (get props (named u%"ref")) then .val .null else get props (named u%"ref")), (named u%"props", .object props)]

/-- The key that comes from some values: the text of the first one that isn't *undefined*. When all of them are, it's the one that is there otherwise. -/
inductive IsKey (otherwise : Data) : List Data → Data → Prop where
  | none : IsKey otherwise [] otherwise
  | skip {ds : List Data} {key : Data} (h : IsKey otherwise ds key) : IsKey otherwise (.val .undefined :: ds) key
  | text {d : Data} {ds : List Data} {s : Text} (is : isUndefined d = false) (h : textOf d = some s) : IsKey otherwise (d :: ds) (.val (.str s))

/-- The names of an object in the order in which a loop comes to them. -/
def namesOf (ps : List (Text × Data)) : List Text := (inOrder ps).map (·.1)

/-- An object was made with these names, one after the other, and under each name it has this value. -/
def Has (props : List (Text × Data)) (names : List Text) (value : Text → Data) : Prop := props.map (·.1) = names ∧ ∀ s, get props s = value s

/-- Each name is there once, and none is `__proto__`. -/
def IsPlain (ps : List (Text × Data)) : Prop := (ps.map (·.1)).Nodup ∧ named u%"__proto__" ∉ ps.map (·.1)

/-- The three names that are no properties. -/
def notProps : List Text := [named u%"key", named u%"__self", named u%"__source"]

/-- What the arguments behind `config` are as `children`: one as it is, and more of them as an Array. -/
def contentOf : List Data → Option Data
  | [] => none
  | [d] => some d
  | ds => some (.list ds)

/-- The value of a property, when these arguments stand behind `config`. -/
def orContent (children : List Data) (value : Text → Data) (s : Text) : Data := if s = named u%"children" then (contentOf children).getD (value s) else value s

/-- `children` is at the end when it's a new name. -/
def withContent (children : List Data) (names : List Text) : List Text := if children = [] ∨ named u%"children" ∈ names then names else names ++ [named u%"children"]

/-- Whether `cloneElement` takes a property from `config`. -/
def takes (config : List (Text × Data)) (s : Text) : Bool := s ∈ config.map (·.1) && !notProps.contains s && !(s = named u%"ref" && isUndefined (get config s))

/-! ## Objects -/

theorem isUndefined_iff {d : Data} : isUndefined d = true ↔ d = .val .undefined := by
  constructor
  · intro h
    cases d with
    | val v => cases v <;> first | rfl | cases h
    | _ => cases h
  · rintro rfl; rfl

theorem get_cons (t : Text) (v : Data) (ps : List (Text × Data)) (s : Text) : get ((t, v) :: ps) s = if t = s then v else get ps s := by
  unfold get
  rw [List.find?_cons]
  by_cases h : t = s
  · rw [ite_eq_left h]; simp only [h, decide_true]
  · rw [ite_eq_right h]; simp only [h, decide_false]

theorem get_mem {ps : List (Text × Data)} (once : (ps.map (·.1)).Nodup) {p : Text × Data} (h : p ∈ ps) : get ps p.1 = p.2 := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
    obtain ⟨t, v⟩ := q
    obtain ⟨apart, rest⟩ := List.nodup_cons.1 once
    rw [get_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact ite_eq_left rfl
    · rw [ite_eq_right fun e => apart (by show t ∈ _; rw [e]; exact List.mem_map_of_mem h), ih rest h]

/-- There is only one such object. -/
theorem Has.one {props : List (Text × Data)} {names : List Text} {value : Text → Data} (once : names.Nodup) (h : Has props names value) : props = names.map fun s => (s, value s) := by
  obtain ⟨rfl, h⟩ := h
  rw [List.map_map]
  exact (List.map_id props).symm.trans (List.map_congr_left fun p hp => by show p = (p.1, value p.1); rw [← h, get_mem once hp])

theorem has_iff {ps : List (Text × Data)} {s : Text} : has ps s = true ↔ s ∈ ps.map (·.1) := by
  unfold has
  rw [List.any_eq_true, List.mem_map]
  exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, of_decide_eq_true h⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, decide_eq_true h⟩⟩

theorem get_none {ps : List (Text × Data)} {s : Text} (h : s ∉ ps.map (·.1)) : get ps s = .val .undefined := by
  have : ps.find? (fun p => decide (p.1 = s)) = none := List.find?_eq_none.2 fun p hp e => h (of_decide_eq_true e ▸ List.mem_map_of_mem hp)
  unfold get
  rw [this]

theorem get_filter (f : Text → Bool) (s : Text) : ∀ ps : List (Text × Data), get (ps.filter fun p => f p.1) s = if f s then get ps s else .val .undefined
  | [] => by split <;> rfl
  | (t, v) :: ps => by
    rw [List.filter_cons, get_cons]
    by_cases h : t = s
    · subst h
      cases hf : f t with
      | true => rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, get_cons, ite_eq_left rfl]
      | false => rw [ite_eq_right Bool.false_ne_true, get_filter f t ps, hf, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    · rw [ite_eq_right h]
      split
      · rw [get_cons, ite_eq_right h, get_filter f s ps]
      · exact get_filter f s ps

/-- What an object has under a name doesn't depend on the order, when each name is there once. -/
theorem get_perm {ps qs : List (Text × Data)} (h : ps.Perm qs) (once : (ps.map (·.1)).Nodup) (s : Text) : get ps s = get qs s := by
  induction h with
  | nil => rfl
  | cons p _ ih =>
    obtain ⟨t, v⟩ := p
    rw [get_cons, get_cons, ih (List.nodup_cons.1 once).2]
  | swap p q l =>
    obtain ⟨t, v⟩ := p
    obtain ⟨u, w⟩ := q
    rw [get_cons, get_cons, get_cons, get_cons]
    have ne : u ≠ t := fun e => (List.nodup_cons.1 once).1 (e ▸ List.mem_cons_self)
    by_cases h : u = s
    · rw [ite_eq_left h, ite_eq_right (fun e => ne (h.trans e.symm)), ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  | trans h _ ih ih' => rw [ih once, ih' ((h.map _).nodup once)]

/-- A loop finds each property once. -/
theorem inOrder_perm {α : Type} (ps : List (Text × α)) : (inOrder ps).Perm ps := by
  have indices : ∀ ps : List (Text × α), (ps.filterMap fun p => (indexOf p.1).map fun i => (i, p)).map (·.2) = ps.filter fun p => !(indexOf p.1).isNone := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => cases h : indexOf p.1 <;> simp [h, ih]
  unfold inOrder
  refine (((List.mergeSort_perm _ _).map _).append_right _).trans ?_
  rw [indices]
  exact List.perm_append_comm.trans (List.filter_append_perm _ ps)

theorem get_append (ps qs : List (Text × Data)) (s : Text) : get (ps ++ qs) s = if s ∈ ps.map (·.1) then get ps s else get qs s := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨t, v⟩ := p
    simp only [List.cons_append, get_cons, ih, List.map_cons, List.mem_cons]
    by_cases h : s = t
    · simp only [h, ite_true, true_or]
    · simp only [h, Ne.symm h, ite_false, false_or]

theorem has_eq (ps : List (Text × Data)) (s : Text) : has ps s = decide (s ∈ ps.map (·.1)) := by
  cases h : has ps s with
  | true => exact (decide_eq_true (has_iff.1 h)).symm
  | false => exact (decide_eq_false fun m => by rw [has_iff.2 m] at h; cases h).symm

theorem get_put (ps : List (Text × Data)) (s : Text) (v : Data) (t : Text) : get (put ps s v) t = if t = s then v else get ps t := by
  unfold put
  rw [has_eq]
  by_cases hs : s ∈ ps.map (·.1)
  · rw [ite_eq_left (decide_eq_true hs)]
    induction ps with
    | nil => cases hs
    | cons p ps ih =>
      obtain ⟨u, w⟩ := p
      have rest : get (ps.map fun p => if p.1 = s then (s, v) else p) t = if t = s ∧ s ∈ ps.map (·.1) then v else get ps t := by
        by_cases m : s ∈ ps.map (·.1)
        · rw [ih m]; simp only [m, and_true]
        · rw [List.map_congr_left (g := id) fun p hp => ite_eq_right fun (e : p.1 = s) => m (e ▸ List.mem_map_of_mem hp), List.map_id]; simp only [m, and_false, ite_false]
      rw [List.map_cons]
      by_cases h : u = s
      · subst h
        rw [ite_eq_left rfl, get_cons, get_cons, rest]
        by_cases e : t = u
        · simp [e]
        · simp [e, Ne.symm e]
      · rw [ite_eq_right h, get_cons, get_cons, rest]
        have m : s ∈ ps.map (·.1) := (List.mem_cons.1 hs).resolve_left (Ne.symm h)
        by_cases e : t = s
        · simp only [e, m, h, and_self, ite_true, ite_false]
        · simp only [e, false_and, ite_false]
  · rw [ite_eq_right (by simpa using hs), get_append, get_cons]
    by_cases e : t = s
    · subst e; simp [hs]
    · by_cases m : t ∈ ps.map (·.1)
      · simp only [m, e, ite_true, ite_false]
      · rw [ite_eq_right m, ite_eq_right (Ne.symm e), ite_eq_right e, get_none m]; rfl

theorem names_put (ps : List (Text × Data)) (s : Text) (v : Data) : (put ps s v).map (·.1) = if s ∈ ps.map (·.1) then ps.map (·.1) else ps.map (·.1) ++ [s] := by
  unfold put
  rw [has_eq]
  by_cases hs : s ∈ ps.map (·.1)
  · rw [ite_eq_left (decide_eq_true hs), ite_eq_left hs, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    show (if p.1 = s then (s, v) else p).1 = p.1
    split
    · next h => exact h.symm
    · rfl
  · rw [ite_eq_right (by simpa using hs), ite_eq_right hs, List.map_append]; rfl

/-- One property after the other. -/
theorem puts {new : List (Text × Data)} (once : (new.map (·.1)).Nodup) : ∀ old : List (Text × Data),
    Has (new.foldl (fun props p => put props p.1 p.2) old) (old.map (·.1) ++ (new.map (·.1)).filter (· ∉ old.map (·.1))) fun s => if s ∈ new.map (·.1) then get new s else get old s := by
  induction new with
  | nil => exact fun old => ⟨(List.append_nil _).symm, fun s => (ite_eq_right List.not_mem_nil).symm⟩
  | cons p new ih =>
    intro old
    obtain ⟨t, v⟩ := p
    obtain ⟨apart, once⟩ := List.nodup_cons.1 once
    obtain ⟨names, values⟩ := ih once (put old t v)
    refine ⟨names.trans ?_, fun s => (values s).trans ?_⟩
    · rw [names_put, List.map_cons, List.filter_cons]
      by_cases h : t ∈ old.map (·.1)
      · rw [ite_eq_left h, ite_eq_right (by simpa using h)]
      · rw [ite_eq_right h, ite_eq_left (by simpa using h), List.append_assoc]
        refine congrArg _ (congrArg (t :: ·) (List.filter_congr fun s hs => ?_))
        have ne : s ≠ t := fun e => apart (e ▸ hs)
        simp [ne]
    · simp only [get_put, get_cons, List.map_cons, List.mem_cons]
      by_cases e : s = t
      · subst e; simp only [apart, ite_false, ite_true, true_or]
      · simp only [e, Ne.symm e, ite_false, false_or]

theorem copies {ps : List (Text × Data)} (plain : IsPlain ps) (without : List Text) :
    ∃ out, copy ps without = some out ∧ Has out ((namesOf ps).filter (· ∉ without)) fun s => if s ∈ without then .val .undefined else get ps s := by
  refine ⟨_, ite_eq_right (by rw [has_eq]; simpa using plain.2), ?_, fun s => ?_⟩
  · unfold namesOf
    rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun p _ => ?_)
    simp
  · rw [get_filter fun t => !without.contains t, get_perm (inOrder_perm ps) (((inOrder_perm ps).map _).nodup_iff.2 plain.1)]
    by_cases h : s ∈ without <;> simp [h]

theorem keyOf_right {config : List (Text × Data)} {other : Data} (own : (textOf (get config (named u%"key"))).isSome = true) (given : (textOf other).isSome = true) :
    ∃ k, keyOf config other = some k ∧ IsKey (.val .null) [get config (named u%"key"), other] k := by
  unfold keyOf
  generalize get config (named u%"key") = first at own
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 own
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 given
  simp only
  cases h₁ : isUndefined first with
  | true =>
    have h₁ := isUndefined_iff.1 h₁
    subst h₁
    cases h₂ : isUndefined other with
    | true => have h₂ := isUndefined_iff.1 h₂; subst h₂; exact ⟨_, rfl, .skip (.skip .none)⟩
    | false => exact ⟨_, by simp only [ht]; rfl, .skip (.text h₂ ht)⟩
  | false => cases h₂ : isUndefined other with
    | true => exact ⟨_, by simp only [hs]; rfl, .text h₁ hs⟩
    | false => exact ⟨_, by simp only [hs, ht]; rfl, .text h₁ hs⟩

/-- *undefined* at the end makes no difference. -/
theorem IsKey.without {otherwise d key : Data} (h : IsKey otherwise [d, .val .undefined] key) : IsKey otherwise [d] key := by
  cases h with
  | skip h => cases h with
    | skip h => cases h; exact .skip .none
    | text is => cases is
  | text is h => exact .text is h

theorem isElement (L : Loaded) (type key : Data) (props : List (Text × Data)) : IsElement L type key props (elementOf L type key props) := rfl

section
variable (L : Loaded)

/-! ## The theorems -/

/-- spec 031 FR7: **what `jsx(type, config, key)` gives**, for every type, all properties and every key that is no object and no Symbol. It's an element with this type. Its key is the text of
`config.key`, or that of `key` when this is *undefined*, or *null* when both are. Its `props` has the same in it as `config` when there is no `key` there, and else the other properties, in the order
of a loop. In the first case it's the very object, which data don't say, but `keepsProps` does. -/
theorem jsx_right (type : Data) {key : Data} {config : List (Text × Data)} (plain : IsPlain config) (own : (textOf (get config (named u%"key"))).isSome = true) (given : (textOf key).isSome = true) :
    ∃ e k props, jsx L [type, .object config, key] = some e ∧ IsElement L type k props e ∧ IsKey (.val .null) [get config (named u%"key"), key] k ∧
      (named u%"key" ∉ config.map (·.1) → props = config) ∧
      (named u%"key" ∈ config.map (·.1) → Has props ((namesOf config).filter (· ≠ named u%"key")) fun s => if s = named u%"key" then .val .undefined else get config s) := by
  obtain ⟨k, hk, from_⟩ := keyOf_right own given
  obtain ⟨out, copied, has⟩ := copies plain [named u%"key"]
  have keeps : keepsProps config = !decide (named u%"key" ∈ config.map (·.1)) := congrArg (!·) (has_eq ..)
  by_cases h : named u%"key" ∈ config.map (·.1)
  · rw [decide_eq_true h] at keeps
    have steps : jsx L [type, .object config, key] = some (elementOf L type k out) := by simp only [jsx, List.head?_cons, Option.getD_some, hk, keeps, copied]; rfl
    refine ⟨_, k, out, steps, isElement .., from_, fun no => absurd h no, fun _ => ?_⟩
    simpa only [List.mem_singleton] using has
  · rw [decide_eq_false h] at keeps
    have steps : jsx L [type, .object config, key] = some (elementOf L type k config) := by simp only [jsx, List.head?_cons, Option.getD_some, hk, keeps]; rfl
    exact ⟨_, k, config, steps, isElement .., from_, fun _ => rfl, fun yes => absurd yes h⟩

theorem withChildren_right {props : List (Text × Data)} {names : List Text} {value : Text → Data} (h : Has props names value) (children : List Data) :
    Has (withChildren props children) (withContent children names) (orContent children value) := by
  obtain ⟨rfl, h⟩ := h
  have one {children : List Data} (d : Data) (hd : contentOf children = some d) (ne : children ≠ []) (is : withChildren props children = put props (named u%"children") d) :
      Has (withChildren props children) (withContent children (props.map (·.1))) (orContent children value) := by
    rw [is]
    refine ⟨?_, fun s => ?_⟩
    · rw [names_put]; unfold withContent; simp only [ne, false_or]
    · rw [get_put, h]; unfold orContent; rw [hd]; rfl
  match children with
  | [] => exact ⟨(ite_eq_left (.inl rfl)).symm, fun s => (h s).trans (by unfold orContent; split <;> rfl)⟩
  | [d] => exact one d rfl nofun rfl
  | d :: d' :: ds => exact one _ rfl nofun rfl

/-- spec 031 FR7: **what `createElement(type, config, ...children)` gives**, for every type without `defaultProps`, all properties and every key that is no object and no Symbol. `config` can be
*null*, too. The key is the text of `config.key`, or *null* when that is *undefined*. `props` has the properties of `config` in the order of a loop, but for `key`, `__self` and `__source`. What stands
behind `config` is `children`, at its place when `config` has one, and else at the end. -/
theorem createElement_right {type c : Data} {config : List (Text × Data)} (children : List Data) (hc : propertiesOf c = some config) (plain : IsPlain config)
    (own : (textOf (get config (named u%"key"))).isSome = true) (noDefaults : hasNoDefaults L type = true) :
    ∃ e k props, createElement L (type :: c :: children) = some e ∧ IsElement L type k props e ∧ IsKey (.val .null) [get config (named u%"key")] k ∧
      Has props (withContent children ((namesOf config).filter (· ∉ notProps))) (orContent children fun s => if s ∈ notProps then .val .undefined else get config s) := by
  obtain ⟨k, hk, from_⟩ := keyOf_right (other := .val .undefined) own rfl
  obtain ⟨out, copied, has⟩ := copies plain notProps
  have steps : createElement L (type :: c :: children) = some (elementOf L type k (withChildren out children)) := by
    unfold notProps at copied
    simp only [createElement, noDefaults, guard, ite_true, List.head?_cons, Option.getD_some, hc, hk, copied, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl
  exact ⟨_, k, _, steps, isElement .., from_.without, withChildren_right has children⟩

/-- spec 031 FR7: **what `cloneElement(element, config, ...children)` gives**, for all properties and every `config`. The type is that of `element`. The key is the text of `config.key`, or the key of
`element` when that is *undefined*. `props` has the properties of `element`, each at its place, and behind them the new ones of `config`. What both have is as in `config`. But `key`, `__self`,
`__source` and a `ref` that is *undefined* aren't taken from there. The children are as in `createElement`. -/
theorem cloneElement_right {element config old : List (Text × Data)} {c : Data} (children : List Data) (ho : propertiesOf (get element (named u%"props")) = some old)
    (hc : propertiesOf c = some config) (plainOld : IsPlain old) (plain : IsPlain config) (own : (textOf (get config (named u%"key"))).isSome = true) :
    ∃ e k props, cloneElement L (.object element :: c :: children) = some e ∧ IsElement L (get element (named u%"type")) k props e ∧
      IsKey (get element (named u%"key")) [get config (named u%"key")] k ∧ Has props (withContent children (namesOf old ++ (namesOf config).filter fun s => takes config s && s ∉ namesOf old))
        (orContent children fun s => if takes config s then get config s else get old s) := by
  obtain ⟨before, copiedOld, names, values⟩ := copies plainOld []
  obtain ⟨new, copied, newNames, newValues⟩ := copies plain (notProps ++ if isUndefined (get config (named u%"ref")) then [named u%"ref"] else [])
  obtain ⟨k, steps, from_⟩ : ∃ k, cloneElement L (.object element :: c :: children) =
      some (elementOf L (get element (named u%"type")) k (withChildren (new.foldl (fun props p => put props p.1 p.2) before) children)) ∧
        IsKey (get element (named u%"key")) [get config (named u%"key")] k := by
    unfold notProps at copied
    cases h : isUndefined (get config (named u%"key")) with
    | true =>
      refine ⟨get element (named u%"key"), ?_, by rw [isUndefined_iff.1 h]; exact .skip .none⟩
      simp only [cloneElement, ho, List.head?_cons, Option.getD_some, hc, copied, h, ite_true, copiedOld, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl
    | false =>
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 own
      have hk : keyOf config (.val .undefined) = some (.val (.str s)) := by simp only [keyOf, h, show isUndefined (.val .undefined) = true from rfl, hs]; rfl
      refine ⟨_, ?_, .text h hs⟩
      simp only [cloneElement, ho, List.head?_cons, Option.getD_some, hc, copied, h, Bool.false_eq_true, ite_false, hk, copiedOld, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl
  refine ⟨_, k, _, steps, isElement .., from_, withChildren_right ?_ children⟩
  have isName (s : Text) : s ∈ namesOf config ↔ s ∈ config.map (·.1) := ((inOrder_perm config).map _).mem_iff
  have taken (s : Text) (hs : s ∈ config.map (·.1)) : (decide (s ∉ notProps ++ if isUndefined (get config (named u%"ref")) then [named u%"ref"] else [])) = takes config s := by
    unfold takes
    by_cases r : s = named u%"ref"
    · subst r
      cases isUndefined (get config (named u%"ref")) <;> simp [hs]
    · cases isUndefined (get config (named u%"ref")) <;> simp [hs, r]
  have isNew (s : Text) : s ∈ new.map (·.1) ↔ takes config s = true := by
    rw [newNames, List.mem_filter, isName]
    constructor
    · exact fun ⟨hs, h⟩ => (taken s hs).symm.trans h
    · intro h
      have hs : s ∈ config.map (·.1) := by unfold takes at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
      exact ⟨hs, (taken s hs).trans h⟩
  have once : (new.map (·.1)).Nodup := by rw [newNames]; exact (((inOrder_perm config).map _).nodup_iff.2 plain.1).filter _
  have same : before.map (·.1) = namesOf old := by rw [names]; exact List.filter_eq_self.2 fun _ _ => by simp
  obtain ⟨n, v⟩ := puts once before
  refine ⟨n.trans ?_, fun s => (v s).trans ?_⟩
  · rw [same, newNames, List.filter_filter]
    refine congrArg _ (List.filter_congr fun s hs => ?_)
    rw [taken s ((isName s).1 hs), Bool.and_comm]
  · simp only [isNew, newValues, values, List.not_mem_nil, ite_false]
    by_cases h : takes config s = true
    · simp only [h, ite_true]
      have := (isNew s).2 h
      rw [newNames, List.mem_filter] at this
      exact ite_eq_right (of_decide_eq_true this.2)
    · simp only [h, Bool.false_eq_true, ite_false]

/-- spec 031 FR7: when `config` has no key, everything that `cloneElement` gives has the type and the key of `element`, whatever properties the two have. -/
theorem cloneElement_keeps {x c e : Data} {children : List Data} (h : cloneElement L (x :: c :: children) = some e)
    (noKey : ∀ config, propertiesOf c = some config → isUndefined (get config (named u%"key")) = true) :
    ∃ element props, x = .object element ∧ IsElement L (get element (named u%"type")) (get element (named u%"key")) props e := by
  cases x with
  | object element =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨config, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    rw [ite_eq_left (noKey config hc)] at h
    obtain ⟨_, hk, h⟩ := Option.bind_eq_some_iff.1 h
    cases hk
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨element, _, rfl, isElement ..⟩
  | _ => cases h

/-- spec 031 FR7: an argument that isn't there is *undefined*. So these theorems speak of calls with fewer arguments, too, such as `jsx(type, config)`. -/
theorem missing_undefined (type config element : Data) : jsx L [type, config] = jsx L [type, config, .val .undefined] ∧ createElement L [type] = createElement L [type, .val .undefined] ∧
    createElement L [] = createElement L [.val .undefined] ∧ cloneElement L [element] = cloneElement L [element, .val .undefined] :=
  ⟨by cases config <;> rfl, rfl, by simp [createElement, hasNoDefaults, guard, propertiesOf, keyOf, isUndefined, get, copy, has, inOrder, withChildren], by cases element <;> rfl⟩

/-- spec 031 FR7: `isValidElement` is true of exactly those objects that have the mark. -/
theorem isValidElement_iff {d : Data} : isValidElement L d = some true ↔ ∃ ps, d = .object ps ∧ get ps (named u%"$$typeof") = .val (.sym L.element) := by
  cases d with
  | object ps =>
    have marked : isMarked L.element ps = true ↔ get ps (named u%"$$typeof") = .val (.sym L.element) := by
      unfold isMarked
      split
      · next r h => rw [h]; exact ⟨fun e => by rw [LawfulBEq.eq_of_beq e], fun e => by cases e; exact BEq.rfl⟩
      · next no => exact ⟨nofun, fun e => absurd e (no _)⟩
    show some (isMarked L.element ps) = some true ↔ _
    rw [Option.some.injEq, marked]
    exact ⟨fun h => ⟨ps, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
  | val v =>
    refine ⟨fun h => ?_, fun ⟨_, e, _⟩ => by cases e⟩
    cases v with
    | obj r =>
      have h : (if L.isFunction r then some false else none) = some true := h
      split at h <;> cases h
    | _ => cases h
  | list ds => exact ⟨nofun, fun ⟨_, e, _⟩ => by cases e⟩
  | content ds => exact ⟨nofun, fun ⟨_, e, _⟩ => by cases e⟩

/-- spec 031 FR7: and it's false of everything else, but that nothing is said of an object that isn't data and no function. -/
theorem isValidElement_else {d : Data} (h : isValidElement L d = none) : (∃ r, d = .val (.obj r) ∧ L.isFunction r = false) ∨ ∃ ds, d = .content ds := by
  cases d with
  | content ds => exact .inr ⟨ds, rfl⟩
  | val v => cases v with
    | obj r =>
      refine .inl ⟨r, rfl, ?_⟩
      cases f : L.isFunction r with
      | false => rfl
      | true => rw [show isValidElement L (.val (.obj r)) = if L.isFunction r then some false else none from rfl, f] at h; cases h
    | _ => cases h
  | _ => cases h

/-- It's true of everything that `jsx`, `createElement` and `cloneElement` give. -/
theorem IsElement.isValid {type key e : Data} {props : List (Text × Data)} (h : IsElement L type key props e) : isValidElement L e = some true := (isValidElement_iff L).2 ⟨_, h, rfl⟩

end

end ReactDom.Elements
