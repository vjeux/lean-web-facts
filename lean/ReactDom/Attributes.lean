import ReactDom.Update

/-!
# The attributes of an element after an update are those of its last properties

React compares the properties of an element with those of the last render, and asks the DOM only for what is different (`changes`). Here is the proof that the element has the same attributes then as one
that was made with the new properties, but for their order (`theorem changes_right`). That is so when no two properties are for the same attribute.
-/

namespace ReactDom.Page

open EcmaEngine

/-! ## Each change is about one attribute -/

/-- The name of the attribute that a change is about, as the DOM has it. -/
def Change.target : Change → Units
  | .set name _ | .remove name => name.map small
  | .setNS _ name _ => name

/-- The attributes with a name. -/
def at_ (as : List Attribute) (t : Units) : List Attribute := as.filter (·.name == t)

theorem at_same {a : Attribute} {t : Units} (h : a.name = t) (as : List Attribute) : at_ (a :: as) t = a :: at_ as t := by simp [at_, h]
theorem at_other {a : Attribute} {t : Units} (h : a.name ≠ t) (as : List Attribute) : at_ (a :: as) t = at_ as t := by simp [at_, h]

theorem at_setFirst_other {p : Attribute → Bool} {new : Attribute} {t : Units} (hp : ∀ a, p a = true → a.name = new.name) (ht : new.name ≠ t) :
    ∀ as, at_ (setFirst p new as) t = at_ as t
  | [] => at_other ht []
  | a :: as => by
    unfold setFirst
    split
    · next h => rw [at_other (by rw [← hp a h] at ht; exact ht), at_other (by rw [← hp a h] at ht; exact ht)]
    · by_cases h : a.name = t
      · rw [at_same h, at_same h, at_setFirst_other hp ht as]
      · rw [at_other h, at_other h, at_setFirst_other hp ht as]

theorem at_setFirst_same {p : Attribute → Bool} {new : Attribute} (hp : ∀ a, p a = true → a.name = new.name) :
    ∀ as, at_ (setFirst p new as) new.name = setFirst p new (at_ as new.name)
  | [] => at_same rfl []
  | a :: as => by
    by_cases h : p a = true
    · rw [setFirst, ite_eq_left h, at_same (by exact hp a h), at_same (hp a h), setFirst, ite_eq_left h]
    · rw [setFirst, ite_eq_right h]
      by_cases e : a.name = new.name
      · rw [at_same e, at_same e, setFirst, ite_eq_right h, at_setFirst_same hp as]
      · rw [at_other e, at_other e, at_setFirst_same hp as]

theorem at_eraseP_other {n t : Units} (ht : n ≠ t) : ∀ as : List Attribute, at_ (as.eraseP (·.name == n)) t = at_ as t
  | [] => rfl
  | a :: as => by
    by_cases h : a.name = n
    · rw [List.eraseP_cons_of_pos (by simpa using h), at_other (h ▸ ht)]
    · rw [List.eraseP_cons_of_neg (by simpa using h)]
      by_cases e : a.name = t
      · rw [at_same e, at_same e, at_eraseP_other ht as]
      · rw [at_other e, at_other e, at_eraseP_other ht as]

theorem at_eraseP_same {n : Units} : ∀ as : List Attribute, at_ (as.eraseP (·.name == n)) n = (at_ as n).eraseP (·.name == n)
  | [] => rfl
  | a :: as => by
    by_cases h : a.name = n
    · rw [List.eraseP_cons_of_pos (by simpa using h), at_same h, List.eraseP_cons_of_pos (by simpa using h)]
    · rw [List.eraseP_cons_of_neg (by simpa using h), at_other h, at_other h, at_eraseP_same as]

/-- A change does to the attributes with its name what it does to all, and nothing to the others. -/
theorem at_on (c : Change) (as : List Attribute) (t : Units) : at_ (c.on as) t = if c.target = t then c.on (at_ as t) else at_ as t := by
  cases c with
  | set name value =>
    by_cases h : name.map small = t
    · subst h; simpa [Change.on, Change.target, setAttribute] using at_setFirst_same (new := { name := name.map small, value }) (fun a h => LawfulBEq.eq_of_beq h) as
    · simpa [Change.on, Change.target, setAttribute, h] using at_setFirst_other (new := { name := name.map small, value }) (fun a h => LawfulBEq.eq_of_beq h) h as
  | setNS space name value =>
    have hp : ∀ a : Attribute, (a.space == some space && a.name == name) = true → a.name = name := fun a h => LawfulBEq.eq_of_beq (Bool.and_eq_true_iff.1 h).2
    by_cases h : name = t
    · subst h; simpa [Change.on, Change.target, setAttributeNS] using at_setFirst_same (new := { space := some space, name, value }) hp as
    · simpa [Change.on, Change.target, setAttributeNS, h] using at_setFirst_other (new := { space := some space, name, value }) hp h as
  | remove name =>
    by_cases h : name.map small = t
    · subst h; simpa [Change.on, Change.target, removeAttribute] using at_eraseP_same as
    · simpa [Change.on, Change.target, removeAttribute, h] using at_eraseP_other h as

/-- All changes, one after the other. -/
def onAll (cs : List Change) (as : List Attribute) : List Attribute := cs.foldl (fun as c => c.on as) as

theorem onAll_append (cs ds : List Change) (as : List Attribute) : onAll (cs ++ ds) as = onAll ds (onAll cs as) := List.foldl_append

theorem at_onAll (t : Units) : ∀ (cs : List Change) (as : List Attribute), at_ (onAll cs as) t = onAll (cs.filter (·.target = t)) (at_ as t)
  | [], _ => rfl
  | c :: cs, as => by
    show at_ (onAll cs (c.on as)) t = _
    rw [at_onAll t cs, at_on]
    by_cases h : c.target = t <;> simp [h, onAll]

/-- Two lists are the same but for the order when they have the same attributes for each name. -/
theorem perm_of_at {as bs : List Attribute} (h : ∀ t, at_ as t = at_ bs t) : as.Perm bs := by
  rw [List.perm_iff_count]
  intro a
  have of (l : List Attribute) : l.count a = (at_ l a.name).count a := by
    unfold at_; rw [List.count_filter]; simp
  rw [of as, of bs, h]

theorem at_of_perm {as bs : List Attribute} (h : as.Perm bs) (t : Units) : (at_ as t).Perm (at_ bs t) := h.filter _

/-! ## Each property is for one attribute -/

/-- The name that the DOM has for the attribute of a property. -/
def Way.target (w : Way) : Units := if w.space.isNone then w.name.map small else w.name

def targetOf (name : Units) : Option Units := (wayOf name).map Way.target

/-- What an element has for one of its properties. -/
def attributeFor (tag name : Units) (value : Value) : List Attribute :=
  match wayOf name with
  | none => []
  | some w => match w.text tag value with
    | some s => [{ space := w.space, name := w.target, value := s }]
    | none => []

/-- What is so of each way: a name with a namespace has small letters only, *null* and *undefined* have no text, and values that are the same for `===` have the same one. -/
structure Way.Right (w : Way) : Prop where
  name_small : w.space.isSome → w.name.map small = w.name
  nothing : ∀ tag, w.text tag .nothing = none
  same : ∀ tag a b, isSame a b = true → w.text tag a = w.text tag b

set_option maxRecDepth 4000 in
theorem numberText_zero (a b : Bool) : numberText (.zero a) = numberText (.zero b) := by cases a <;> cases b <;> rfl

/-- Values that are the same for `===` are the same, or *+0* and *-0*. -/
theorem isSame_cases {a b : Value} (h : isSame a b = true) : a = b ∨ ∃ s t, a = .number (.zero s) ∧ b = .number (.zero t) := by
  unfold isSame at h
  split at h
  · exact .inl rfl
  · exact .inl (congrArg _ (by simpa using h))
  · exact .inl (congrArg _ (by simpa using h))
  · exact .inr ⟨_, _, rfl, rfl⟩
  · exact .inl (congrArg _ (by simpa using (Bool.and_eq_true_iff.1 h).2))
  · cases h

/-- A text that is the same for *+0* and *-0* is the same for values that are the same. -/
theorem same_of_zero {text : Units → Value → Option Units} (h : ∀ tag s t, text tag (.number (.zero s)) = text tag (.number (.zero t))) (tag : Units) (a b : Value) (e : isSame a b = true) :
    text tag a = text tag b := by
  rcases isSame_cases e with rfl | ⟨s, t, rfl, rfl⟩
  · rfl
  · exact h tag s t

/-- Each way in turn, as `wayOf` goes through them. -/
theorem right_if {c : Bool} {w : Way} {rest : Option Way} (one : w.Right) (others : ∀ v, rest = some v → v.Right) : ∀ v, (if c then some w else rest) = some v → v.Right := by
  intro v h
  cases c with
  | true => exact Option.some.inj h ▸ one
  | false => exact others v h

theorem right_unless {c : Bool} {rest : Option Way} (others : ∀ v, rest = some v → v.Right) : ∀ v, (if c then none else rest) = some v → v.Right := by
  intro v h
  cases c with
  | true => cases h
  | false => exact others v h

/-- Neither *+0* nor *-0* is smaller than one or *NaN*. -/
theorem positive_zero (s : Bool) : positiveText (.number (.zero s)) = none := by
  have : Binary64.lt (.zero s) (.ofRat 1) = true := by cases s <;> decide +kernel
  simp only [positiveText, this, Bool.true_or, ite_true]

theorem number_zero (s : Bool) : numberOnly (.number (.zero s)) = some (numberText (.zero s)) := by
  have : ((.zero s : Binary64) == .nan) = false := by cases s <;> rfl
  simp only [numberOnly, this, Bool.false_eq_true, ite_false]

theorem flag_zero (s : Bool) : flagIf (.number (.zero s)) = none := by
  have : Value.isTrue (.number (.zero s)) = false := by cases s <;> decide +kernel
  simp only [flagIf, this, Bool.false_and, Bool.false_eq_true, ite_false]

theorem textOf_zero (s t : Bool) : Value.text? (.number (.zero s)) = Value.text? (.number (.zero t)) := congrArg some (numberText_zero s t)

/-- A way without a namespace. -/
theorem right_plain {name : Units} {text : Units → Value → Option Units} (nothing : ∀ tag, text tag .nothing = none)
    (zero : ∀ tag s t, text tag (.number (.zero s)) = text tag (.number (.zero t))) : ({ name, text } : Way).Right :=
  { name_small := fun h => (nomatch h), nothing, same := same_of_zero zero }

theorem way_right (name : Units) : ∀ w, wayOf name = some w → w.Right := by
  have spaces : ∀ a ∈ withSpace, (a.2.2 : Units).map small = a.2.2 := by decide
  have href : ("xlink:href" : Units).map small = ("xlink:href" : Units) := by decide
  have text {name : Units} : ({ name, text := fun _ v => v.text? } : Way).Right := right_plain (fun _ => rfl) fun _ s t => textOf_zero s t
  have url (s t : Bool) : (Value.text? (.number (.zero s))).map safeUrl = (Value.text? (.number (.zero t))).map safeUrl := by rw [textOf_zero s t]
  unfold wayOf
  refine right_if text <| right_if text <| right_if text <| right_if (right_plain (fun _ => ?_) fun _ s t => url s t) <| right_if (right_plain (fun _ => rfl) fun _ s t => url s t) <|
    right_unless <| right_if ⟨fun _ => href, fun _ => rfl, same_of_zero fun _ s t => url s t⟩ <| right_if (right_plain (fun _ => rfl) fun _ s t => textOf_zero s t) <|
    right_if (right_plain (fun _ => rfl) fun _ s t => (flag_zero s).trans (flag_zero t).symm) <| right_if (right_plain (fun _ => rfl) fun _ s t => textOf_zero s t) <|
    right_if (right_plain (fun _ => rfl) fun _ s t => (positive_zero s).trans (positive_zero t).symm) <|
    right_if (right_plain (fun _ => rfl) fun _ s t => by rw [number_zero, number_zero, numberText_zero s t]) fun w h => ?_
  · simp [addressText, Value.isEmpty, Value.text?]
  · split at h
    · next hf =>
      cases h
      exact ⟨fun _ => spaces _ (List.mem_of_find?_eq_some hf), fun _ => rfl, same_of_zero fun _ s t => textOf_zero s t⟩
    · refine right_unless (right_unless fun w h => ?_) w h
      cases h
      exact right_plain (fun _ => by split <;> rfl) fun _ s t => by split <;> exact textOf_zero s t

/-! ## What an element has for a property -/

theorem target_setProp {tag name : Units} {v : Value} {c : Change} (h : setProp tag name v = some c) : targetOf name = some c.target := by
  unfold setProp at h
  unfold targetOf
  cases hw : wayOf name with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h
    have right := way_right name w hw
    simp only [Option.map_some, Option.some.injEq] at h ⊢
    subst h
    cases hs : w.space with
    | none => cases w.text tag v <;> simp [Way.target, Change.target, hs]
    | some space =>
      have small := right.name_small (by rw [hs]; rfl)
      cases w.text tag v <;> simp [Way.target, Change.target, hs, small]

theorem attributeFor_nothing (tag name : Units) : attributeFor tag name .nothing = [] := by
  unfold attributeFor
  cases hw : wayOf name with
  | none => rfl
  | some w => simp only [(way_right name w hw).nothing tag]

theorem attributeFor_same {tag name : Units} {a b : Value} (h : isSame a b = true) : attributeFor tag name a = attributeFor tag name b := by
  unfold attributeFor
  cases hw : wayOf name with
  | none => rfl
  | some w => simp only [(way_right name w hw).same tag a b h]

theorem attributeFor_none {tag name : Units} {v : Value} (h : setProp tag name v = none) (u : Value) : attributeFor tag name u = [] := by
  unfold setProp at h
  unfold attributeFor
  cases hw : wayOf name with
  | none => rfl
  | some w => rw [hw] at h; cases h

/-- What is asked for a value makes of the attribute for another value the one for this. -/
theorem setProp_on {tag name : Units} {v : Value} {c : Change} (h : setProp tag name v = some c) (u : Value) : c.on (attributeFor tag name u) = attributeFor tag name v := by
  unfold setProp at h
  unfold attributeFor
  cases hw : wayOf name with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h
    have right := way_right name w hw
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    cases hs : w.space with
    | none => cases hv : w.text tag v <;> cases hu : w.text tag u <;> simp [Way.target, Change.on, hs, hv, hu, setAttribute, removeAttribute, setFirst]
    | some space =>
      have small := right.name_small (by rw [hs]; rfl)
      cases hv : w.text tag v <;> cases hu : w.text tag u <;> simp [Way.target, Change.on, hs, hv, hu, setAttributeNS, removeAttribute, setFirst, small]

/-! ## All properties of an element -/

/-- No two of these properties are for the same attribute. -/
def Apart (ps : List (Units × Value)) : Prop := (ps.filterMap fun p => targetOf p.1).Nodup

def isFor (t : Units) (p : Units × Value) : Bool := targetOf p.1 == some t

/-- The attribute with a name that the properties say. -/
def givenFor (tag : Units) (ps : List (Units × Value)) (t : Units) : List Attribute :=
  match ps.find? (isFor t) with
  | some p => attributeFor tag p.1 p.2
  | none => []

theorem Apart.tail {p : Units × Value} {ps : List (Units × Value)} (h : Apart (p :: ps)) : Apart ps := by
  unfold Apart at h ⊢
  rw [List.filterMap_cons] at h
  split at h
  · exact h
  · exact (List.nodup_cons.1 h).2

theorem Apart.only {p : Units × Value} {ps : List (Units × Value)} {t : Units} (h : Apart (p :: ps)) (hp : isFor t p = true) : ∀ q ∈ ps, isFor t q = false := by
  intro q hq
  have hp : targetOf p.1 = some t := LawfulBEq.eq_of_beq hp
  unfold Apart at h
  rw [List.filterMap_cons, hp] at h
  cases e : isFor t q with
  | false => rfl
  | true => exact absurd (List.mem_filterMap.2 ⟨q, hq, LawfulBEq.eq_of_beq e⟩) (List.nodup_cons.1 h).1

theorem Apart.eq {t : Units} : ∀ {ps : List (Units × Value)}, Apart ps → ∀ {a b}, a ∈ ps → b ∈ ps → isFor t a = true → isFor t b = true → a = b
  | [], _, _, _, ha, _, _, _ => nomatch ha
  | p :: ps, h, a, b, ha, hb, ta, tb => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · rw [h.only ta b hb'] at tb; cases tb
    · rcases List.mem_cons.1 hb with rfl | hb'
      · rw [h.only tb a ha'] at ta; cases ta
      · exact Apart.eq h.tail ha' hb' ta tb

/-- Of the changes for some properties only one is about a name. -/
theorem filter_one {f : Units × Value → Option Change} (hf : ∀ p c, f p = some c → targetOf p.1 = some c.target) (t : Units) :
    ∀ ps, Apart ps → (ps.filterMap f).filter (fun c => decide (c.target = t)) = ((ps.find? (isFor t)).bind f).toList
  | [], _ => rfl
  | p :: ps, h => by
    have ih := filter_one hf t ps h.tail
    cases hp : isFor t p with
    | true =>
      have none_ : ps.find? (isFor t) = none := List.find?_eq_none.2 fun q hq => by rw [h.only hp q hq]; exact Bool.false_ne_true
      rw [none_] at ih
      rw [List.filterMap_cons, List.find?_cons_of_pos hp]
      cases hc : f p with
      | none => simpa [hc] using ih
      | some c =>
        have : c.target = t := Option.some.inj ((hf p c hc).symm.trans (LawfulBEq.eq_of_beq hp))
        simpa [hc, this] using ih
    | false =>
      rw [List.filterMap_cons, List.find?_cons_of_neg (by rw [hp]; exact Bool.false_ne_true)]
      cases hc : f p with
      | none => exact ih
      | some c =>
        have : c.target ≠ t := fun e => by
          unfold isFor at hp
          rw [hf p c hc, e] at hp
          simp at hp
        simpa [this] using ih

/-- An element that is made has for each name what its properties say. -/
theorem at_attributesOf {tag : Units} {ps : List (Units × Value)} (h : Apart ps) (t : Units) : at_ (attributesOf tag ps) t = givenFor tag ps t := by
  show at_ (onAll (initialChanges tag ps) []) t = _
  rw [at_onAll]
  unfold initialChanges givenFor
  rw [filter_one (fun p c hc => by
    split at hc
    · cases hc
    · exact target_setProp hc) t ps h]
  cases ps.find? (isFor t) with
  | none => rfl
  | some p =>
    obtain ⟨name, v⟩ := p
    show onAll (Option.toList (if isNothing v then none else setProp tag name v)) [] = attributeFor tag name v
    cases hv : isNothing v with
    | true => cases v <;> cases hv; exact (attributeFor_nothing tag name).symm
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hc : setProp tag name v with
      | none => exact (attributeFor_none hc v).symm
      | some c => exact (congrArg c.on (attributeFor_nothing tag name).symm).trans (setProp_on hc .nothing)

/-! ## An update -/

theorem target_of {t : Units} {p : Units × Value} (h : isFor t p = true) : targetOf p.1 = some t := LawfulBEq.eq_of_beq h

theorem isFor_of {t name : Units} (h : targetOf name = some t) (v : Value) : isFor t (name, v) = true := by simp [isFor, h]

theorem mem_of_lookup {ps : List (Units × Value)} {name : Units} {v : Value} (h : ps.lookup name = some v) : (name, v) ∈ ps := by
  obtain ⟨l, r, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp

/-- The value that was there under the name of a property: that of the property for this attribute when it has the same name, and none otherwise. -/
theorem lookup_is {t : Units} {last : List (Units × Value)} (h : Apart last) {name : Units} (hn : targetOf name = some t) :
    last.lookup name = (last.find? (isFor t)).bind fun p => if p.1 = name then some p.2 else none := by
  cases hp : last.find? (isFor t) with
  | none =>
    cases e : last.lookup name with
    | none => rfl
    | some v => exact absurd (isFor_of hn v) (List.find?_eq_none.1 hp _ (mem_of_lookup e))
  | some p =>
    have hm := List.mem_of_find?_eq_some hp
    have hf := List.find?_some hp
    show _ = if p.1 = name then some p.2 else none
    split
    · next e =>
      subst e
      cases e : last.lookup p.1 with
      | none =>
        have := List.lookup_eq_none_iff.1 e p hm
        simp at this
      | some v => exact congrArg some (congrArg Prod.snd (h.eq hm (mem_of_lookup e) hf (isFor_of hn v))).symm
    · next ne =>
      cases e : last.lookup name with
      | none => rfl
      | some v => exact absurd (congrArg Prod.fst (h.eq hm (mem_of_lookup e) hf (isFor_of hn v))) ne

/-- A property that isn't there any more takes its attribute away. -/
theorem removed {tag name : Units} {v : Value} : onAll (Option.toList (if isNothing v then none else setProp tag name .nothing)) (attributeFor tag name v) = [] := by
  cases hv : isNothing v with
  | true => cases v <;> cases hv; exact attributeFor_nothing tag name
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases hc : setProp tag name .nothing with
    | none => exact attributeFor_none hc v
    | some c => exact (setProp_on hc v).trans (attributeFor_nothing tag name)

/-- What is asked when a value has changed makes the attribute for the new one. -/
theorem updated {tag name : Units} {before v : Value} :
    onAll (Option.toList (if isSame v before then none else setProp tag name v)) (attributeFor tag name before) = attributeFor tag name v := by
  cases hs : isSame v before with
  | true => exact (attributeFor_same hs).symm
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases hc : setProp tag name v with
    | none => exact (attributeFor_none hc before).trans (attributeFor_none hc v).symm
    | some c => exact setProp_on hc before

/-- The same for a property that wasn't there. What every object has under its name is no value of an attribute. -/
theorem added {tag name : Units} {v : Value} : onAll (Option.toList (if isSame v (if isOneOf name inherited then .code else .nothing) then none else setProp tag name v)) [] = attributeFor tag name v := by
  cases isOneOf name inherited with
  | false => exact (congrArg _ (attributeFor_nothing tag name).symm).trans updated
  | true =>
    have : isSame v .code = false := by cases v <;> simp [isSame]
    simp only [ite_true, this, Bool.false_eq_true, ite_false]
    cases hc : setProp tag name v with
    | none => exact (attributeFor_none hc v).symm
    | some c => exact (congrArg c.on (attributeFor_nothing tag name).symm).trans (setProp_on hc .nothing)

theorem any_name {t : Units} {next : List (Units × Value)} (h : Apart next) {name : Units} (hn : targetOf name = some t) :
    (next.any (·.1 == name)) = (next.find? (isFor t)).any (·.1 == name) := by
  cases hq : next.find? (isFor t) with
  | none =>
    refine List.any_eq_false.2 fun p hp e => ?_
    exact absurd (by rw [← LawfulBEq.eq_of_beq e] at hn; exact isFor_of hn p.2) (List.find?_eq_none.1 hq p hp)
  | some q =>
    have hm := List.mem_of_find?_eq_some hq
    show _ = (q.1 == name)
    cases e : q.1 == name with
    | true => exact List.any_eq_true.2 ⟨q, hm, e⟩
    | false =>
      refine List.any_eq_false.2 fun p hp e' => ?_
      have := h.eq hp hm (by rw [← LawfulBEq.eq_of_beq e'] at hn; exact isFor_of hn p.2) (List.find?_some hq)
      rw [this, e] at e'
      cases e'

/-- For each attribute the changes make of the one that the last properties say the one that the next ones say. -/
theorem at_changes {tag : Units} {last next : List (Units × Value)} (hl : Apart last) (hn : Apart next) (t : Units) :
    onAll ((changes tag last next).filter (fun c => decide (c.target = t))) (givenFor tag last t) = givenFor tag next t := by
  unfold changes
  rw [List.filter_append, onAll_append,
    filter_one (f := fun p => if isNothing p.2 || next.any (·.1 == p.1) then none else setProp tag p.1 .nothing) (fun p c hc => by
      split at hc
      · cases hc
      · exact target_setProp hc) t last hl,
    filter_one (f := fun p => if isSame p.2 (valueBefore last p.1) then none else setProp tag p.1 p.2) (fun p c hc => by
      split at hc
      · cases hc
      · exact target_setProp hc) t next hn]
  unfold givenFor
  have before {q : Units × Value} (hq : next.find? (isFor t) = some q) := lookup_is hl (target_of (List.find?_some hq))
  have still {p : Units × Value} (hp : last.find? (isFor t) = some p) := any_name hn (target_of (List.find?_some hp))
  cases hp : last.find? (isFor t) with
  | none =>
    cases hq : next.find? (isFor t) with
    | none => rfl
    | some q =>
      have := before hq
      rw [hp] at this
      simp only [Option.bind_some, Option.bind_none, Option.toList_none, valueBefore, this, Option.getD_none]
      exact added
  | some p =>
    have any_ := still hp
    cases hq : next.find? (isFor t) with
    | none =>
      rw [hq] at any_
      simp only [Option.bind_some, Option.bind_none, Option.toList_none, any_, Option.any_none, Bool.or_false]
      exact removed
    | some q =>
      have was := before hq
      rw [hp] at was
      rw [hq] at any_
      simp only [Option.bind_some, any_, Option.any_some, valueBefore, was]
      by_cases e : p.1 = q.1
      · simp only [e, BEq.rfl, Bool.or_true, ite_true, Option.getD_some]
        exact updated
      · have e' : (q.1 == p.1) = false := by simpa using fun h => e h.symm
        simp only [e', e, Bool.or_false, ite_false, Option.getD_none]
        rw [removed]
        exact added

theorem onAll_perm_at {cs : List Change} {as bs : List Attribute} (t : Units) (h : at_ as t = at_ bs t) : at_ (onAll cs as) t = at_ (onAll cs bs) t := by rw [at_onAll, at_onAll, h]

/-- spec 031 FR9: an element that has the attributes of its last properties has those of the next ones after an update. Only their order can be another one than after a first render. -/
theorem changes_right {tag : Units} {last next : List (Units × Value)} (hl : Apart last) (hn : Apart next) {as : List Attribute} (h : ∀ t, at_ as t = at_ (attributesOf tag last) t) :
    ∀ t, at_ (onAll (changes tag last next) as) t = at_ (attributesOf tag next) t := by
  intro t
  rw [at_onAll, h, at_attributesOf hl, at_changes hl hn, at_attributesOf hn]

end ReactDom.Page
